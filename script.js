'use strict';

const MAX = 50 * 1024 * 1024;
const $ = id => document.getElementById(id);
const el = (t, c, x) => { const e = document.createElement(t); if (c) e.className = c; if (x != null) e.textContent = x; return e; };
const ascii = (u, s, e) => { let r = ''; e = Math.min(e, u.length); for (let i = s; i < e; i++) r += String.fromCharCode(u[i]); return r; };
const utf8 = (u, s, e) => new TextDecoder('utf-8').decode(u.subarray(s, e));
const latin1 = u => new TextDecoder('windows-1252').decode(u);
const u32 = (u, i) => ((u[i] << 24) | (u[i + 1] << 16) | (u[i + 2] << 8) | u[i + 3]) >>> 0;
function findBytes(u, pat, from = 0) {
  const p = typeof pat === 'string' ? [...pat].map(c => c.charCodeAt(0)) : pat;
  let i = from;
  while ((i = u.indexOf(p[0], i)) !== -1 && i <= u.length - p.length) {
    let ok = true;
    for (let j = 1; j < p.length; j++) if (u[i + j] !== p[j]) { ok = false; break; }
    if (ok) return i;
    i++;
  }
  return -1;
}
function concat(arrs) {
  let n = 0; arrs.forEach(a => n += a.length);
  const o = new Uint8Array(n); let p = 0;
  arrs.forEach(a => { o.set(a, p); p += a.length; });
  return o;
}
async function inflate(u, limit = 8e6) {
  const ds = new DecompressionStream('deflate');
  const w = ds.writable.getWriter();
  w.write(u).catch(() => {}); w.close().catch(() => {});
  const rd = ds.readable.getReader(); const parts = []; let tot = 0;
  while (true) {
    const { done, value } = await rd.read();
    if (done) break;
    tot += value.length; parts.push(value);
    if (tot > limit) { rd.cancel(); break; }
  }
  return concat(parts);
}

// ===== PART 2 START: EXIF(TIFF)解析 =====
const TAGS0 = {0x010E:'ImageDescription',0x010F:'Make',0x0110:'Model',0x0112:'Orientation',0x0131:'Software',0x0132:'DateTime',0x013B:'Artist',0x013C:'HostComputer',0x8298:'Copyright'};
const TAGSE = {0x829A:'ExposureTime',0x829D:'FNumber',0x8827:'ISO',0x9003:'DateTimeOriginal',0x9004:'DateTimeDigitized',0x9209:'Flash',0x920A:'FocalLength',0x927C:'MakerNote',0x9286:'UserComment',0xA001:'ColorSpace',0xA002:'PixelXDimension',0xA003:'PixelYDimension',0xA405:'FocalLengthIn35mm',0xA430:'CameraOwnerName',0xA431:'BodySerialNumber',0xA433:'LensMake',0xA434:'LensModel',0xA435:'LensSerialNumber'};
const TAGSG = {1:'GPSLatitudeRef',2:'GPSLatitude',3:'GPSLongitudeRef',4:'GPSLongitude',5:'GPSAltitudeRef',6:'GPSAltitude',0x1D:'GPSDateStamp'};
const TSIZE = {1:1,2:1,3:2,4:4,5:8,6:1,7:1,8:2,9:4,10:8,11:4,12:8};

function readVal(dv, u, le, tag, type, cnt, vp) {
  if (type === 2) return ascii(u, vp, vp + cnt).replace(/\0+$/, '');
  if (type === 7) {
    if (tag === 0x9286) return ascii(u, vp + 8, vp + cnt).replace(/\0/g, '').trim();
    if (tag === 0x927C) return '(MakerNote ' + cnt + ' bytes)';
    return cnt <= 16 ? [...u.subarray(vp, vp + cnt)].map(b => b.toString(16).padStart(2, '0')).join(' ') : '(' + cnt + ' bytes)';
  }
  const a = [], n = Math.min(cnt, 32);
  for (let i = 0; i < n; i++) {
    switch (type) {
      case 1: a.push(u[vp + i]); break;
      case 3: a.push(dv.getUint16(vp + 2 * i, le)); break;
      case 4: a.push(dv.getUint32(vp + 4 * i, le)); break;
      case 5: { const d = dv.getUint32(vp + 8 * i + 4, le); a.push(d ? dv.getUint32(vp + 8 * i, le) / d : 0); break; }
      case 6: a.push(dv.getInt8(vp + i)); break;
      case 8: a.push(dv.getInt16(vp + 2 * i, le)); break;
      case 9: a.push(dv.getInt32(vp + 4 * i, le)); break;
      case 10: { const d = dv.getInt32(vp + 8 * i + 4, le); a.push(d ? dv.getInt32(vp + 8 * i, le) / d : 0); break; }
      case 11: a.push(dv.getFloat32(vp + 4 * i, le)); break;
      case 12: a.push(dv.getFloat64(vp + 8 * i, le)); break;
      default: return '';
    }
  }
  return a.length === 1 ? a[0] : a;
}

// st = TIFFヘッダ('II'または'MM')の位置。失敗時は null
function parseTiff(u, st) {
  try {
    if (st < 0 || st + 8 > u.length) return null;
    const bo = ascii(u, st, st + 2), le = bo === 'II';
    if (!le && bo !== 'MM') return null;
    const dv = new DataView(u.buffer, u.byteOffset, u.byteLength);
    if (dv.getUint16(st + 2, le) !== 42) return null;
    const out = { ifd0: {}, exif: {}, gps: {} };
    const readIFD = (off, names, target, root) => {
      let p = st + off;
      if (p + 2 > u.length) return;
      const n = Math.min(dv.getUint16(p, le), 200);
      p += 2;
      for (let i = 0; i < n; i++, p += 12) {
        if (p + 12 > u.length) break;
        const tag = dv.getUint16(p, le), type = dv.getUint16(p + 2, le), cnt = dv.getUint32(p + 4, le);
        if (root && tag === 0x8769) { readIFD(dv.getUint32(p + 8, le), TAGSE, out.exif, false); continue; }
        if (root && tag === 0x8825) { readIFD(dv.getUint32(p + 8, le), TAGSG, out.gps, false); continue; }
        const name = names[tag];
        if (!name) continue;
        const sz = (TSIZE[type] || 1) * cnt;
        const vp = sz <= 4 ? p + 8 : st + dv.getUint32(p + 8, le);
        if (vp < 0 || vp + sz > u.length) continue;
        target[name] = readVal(dv, u, le, tag, type, cnt, vp);
      }
    };
    readIFD(dv.getUint32(st + 4, le), TAGS0, out.ifd0, true);
    return out;
  } catch (e) { return null; }
}

// ===== PART 3A START: JPEG / PNG 解析 =====
function newResult() {
  return { fmt: '', width: 0, height: 0, exif: null, xmp: [], pngText: [], comments: [], iptc: [], jumbf: [] };
}
const IPTC = {5:'Title',25:'Keywords',80:'Byline',90:'City',101:'Country',105:'Headline',110:'Credit',115:'Source',116:'Copyright',120:'Caption'};

function parseIPTC(u, s, e, r) {
  if (ascii(u, s, s + 14) !== 'Photoshop 3.0\0') return;
  let p = s + 14;
  while (p + 12 <= e && ascii(u, p, p + 4) === '8BIM') {
    const id = (u[p + 4] << 8) | u[p + 5];
    const total = 1 + u[p + 6];
    const np = p + 6 + total + (total % 2);
    const sz = u32(u, np), d = np + 4;
    if (id === 0x0404) {
      let q = d; const de = Math.min(d + sz, e);
      while (q + 5 <= de && u[q] === 0x1C) {
        const rec = u[q + 1], ds = u[q + 2], l = (u[q + 3] << 8) | u[q + 4];
        if (rec === 2 && IPTC[ds]) r.iptc.push([IPTC[ds], utf8(u, q + 5, q + 5 + l)]);
        q += 5 + l;
      }
    }
    p = d + sz + (sz % 2);
  }
}

function parseJPEG(u, r) {
  let p = 2;
  while (p + 4 <= u.length) {
    if (u[p] !== 0xFF) { p++; continue; }
    const m = u[p + 1];
    if (m === 0xFF) { p++; continue; }
    if (m === 0xD8 || m === 0x01 || (m >= 0xD0 && m <= 0xD7)) { p += 2; continue; }
    if (m === 0xD9 || m === 0xDA) break;
    const len = (u[p + 2] << 8) | u[p + 3];
    const s = p + 4, e = Math.min(p + 2 + len, u.length);
    if (m >= 0xC0 && m <= 0xCF && m !== 0xC4 && m !== 0xC8 && m !== 0xCC) {
      r.height = (u[s + 1] << 8) | u[s + 2];
      r.width = (u[s + 3] << 8) | u[s + 4];
    } else if (m === 0xE1) {
      if (ascii(u, s, s + 6) === 'Exif\0\0') { if (!r.exif) r.exif = parseTiff(u, s + 6); }
      else if (ascii(u, s, s + 28) === 'http://ns.adobe.com/xap/1.0/') r.xmp.push(utf8(u, s + 29, e));
    } else if (m === 0xEB) {
      if (ascii(u, s, s + 2) === 'JP') r.jumbf.push(u.subarray(s, e));
    } else if (m === 0xED) {
      parseIPTC(u, s, e, r);
    } else if (m === 0xFE) {
      r.comments.push(utf8(u, s, e));
    }
    p = e;
  }
}

async function parsePNG(u, r) {
  const dv = new DataView(u.buffer, u.byteOffset, u.byteLength);
  let p = 8;
  while (p + 12 <= u.length) {
    const len = dv.getUint32(p), type = ascii(u, p + 4, p + 8);
    const s = p + 8, e = s + len;
    if (e > u.length) break;
    try {
      if (type === 'IHDR') { r.width = dv.getUint32(s); r.height = dv.getUint32(s + 4); }
      else if (type === 'tEXt') {
        const z = u.indexOf(0, s);
        if (z >= s && z < e) r.pngText.push({ key: ascii(u, s, z), val: utf8(u, z + 1, e) });
      } else if (type === 'zTXt') {
        const z = u.indexOf(0, s);
        if (z >= s && z < e) r.pngText.push({ key: ascii(u, s, z), val: utf8(await inflate(u.subarray(z + 2, e)), 0, 8e6) });
      } else if (type === 'iTXt') {
        const z = u.indexOf(0, s);
        if (z >= s && z < e) {
          const key = ascii(u, s, z), flag = u[z + 1];
          const z2 = u.indexOf(0, z + 3), z3 = u.indexOf(0, z2 + 1);
          let data = u.subarray(z3 + 1, e);
          if (flag) data = await inflate(data);
          const val = new TextDecoder('utf-8').decode(data);
          if (key === 'XML:com.adobe.xmp') r.xmp.push(val);
          else r.pngText.push({ key, val });
        }
      } else if (type === 'eXIf') {
        const o = ascii(u, s, s + 6) === 'Exif\0\0' ? s + 6 : s;
        if (!r.exif) r.exif = parseTiff(u, o);
      } else if (type === 'caBX') {
        r.jumbf.push(u.subarray(s, e));
      }
    } catch (err) { /* 壊れたチャンクは無視 */ }
    p = e + 4;
  }
}

// ===== PART 3B START: WebP / GIF / HEIC・AVIF 解析、形式判定 =====
function parseWebP(u, r) {
  const dv = new DataView(u.buffer, u.byteOffset, u.byteLength);
  let p = 12;
  while (p + 8 <= u.length) {
    const t = ascii(u, p, p + 4), len = dv.getUint32(p + 4, true);
    const s = p + 8, e = Math.min(s + len, u.length);
    if (t === 'VP8X' && len >= 10) {
      r.width = 1 + (u[s + 4] | (u[s + 5] << 8) | (u[s + 6] << 16));
      r.height = 1 + (u[s + 7] | (u[s + 8] << 8) | (u[s + 9] << 16));
    } else if (t === 'EXIF') {
      const o = ascii(u, s, s + 6) === 'Exif\0\0' ? s + 6 : s;
      if (!r.exif) r.exif = parseTiff(u, o);
    } else if (t === 'XMP ') {
      r.xmp.push(utf8(u, s, e));
    } else if (t === 'C2PA') {
      r.jumbf.push(u.subarray(s, e));
    }
    p = s + len + (len & 1);
  }
}

// XMPパケットをファイル全体から探す(GIF、HEIC、AVIF用)
function findXmp(u, r) {
  if (r.xmp.length) return;
  const a = findBytes(u, '<x:xmpmeta');
  if (a === -1) return;
  const end = '</x:xmpmeta>';
  const b = findBytes(u, end, a);
  if (b !== -1) r.xmp.push(utf8(u, a, b + end.length));
}

function parseGIF(u, r) {
  r.width = u[6] | (u[7] << 8);
  r.height = u[8] | (u[9] << 8);
  let p = 13;
  if (u[10] & 0x80) p += 3 * (1 << ((u[10] & 7) + 1));
  const skipSub = () => {
    const parts = [];
    while (p < u.length && u[p] !== 0) {
      parts.push(u.subarray(p + 1, p + 1 + u[p]));
      p += u[p] + 1;
    }
    p++;
    return parts;
  };
  while (p < u.length) {
    const b = u[p];
    if (b === 0x3B) break;
    if (b === 0x21) {
      const lab = u[p + 1];
      p += 2;
      if (lab === 0xFF) p += 1 + u[p];       // アプリケーション識別子(11バイト)を読み飛ばす
      const parts = skipSub();
      if (lab === 0xFE) r.comments.push(utf8(concat(parts), 0, concat(parts).length));
    } else if (b === 0x2C) {
      p += 9;
      const f = u[p++];
      if (f & 0x80) p += 3 * (1 << ((f & 7) + 1));
      p++;                                   // LZW最小コードサイズ
      skipSub();
    } else p++;
  }
  findXmp(u, r);
}

function parseISO(u, r) {
  // 画像サイズ(ispeボックス。最大のものを採用)
  let i = 0, best = 0;
  while ((i = findBytes(u, 'ispe', i)) !== -1) {
    if (i + 16 <= u.length) {
      const w = u32(u, i + 8), h = u32(u, i + 12);
      if (w > 0 && h > 0 && w < 100000 && h < 100000 && w * h > best) { best = w * h; r.width = w; r.height = h; }
    }
    i += 4;
  }
  // EXIF('Exif\0\0'の直後にTIFFヘッダ)
  const pat = [0x45, 0x78, 0x69, 0x66, 0, 0];
  i = 0;
  while ((i = findBytes(u, pat, i)) !== -1) {
    const t = parseTiff(u, i + 6);
    if (t) { r.exif = t; break; }
    i += 6;
  }
  // C2PA(JUMBF)
  const j = findBytes(u, 'jumb');
  if (j !== -1) r.jumbf.push(u.subarray(Math.max(0, j - 4), Math.min(u.length, j + 2000000)));
  findXmp(u, r);
}

// ファイル先頭のバイト列から形式を判定
function detect(u) {
  if (u[0] === 0xFF && u[1] === 0xD8 && u[2] === 0xFF) return 'JPEG';
  if (u[0] === 0x89 && ascii(u, 1, 4) === 'PNG') return 'PNG';
  if (ascii(u, 0, 4) === 'GIF8') return 'GIF';
  if (ascii(u, 0, 4) === 'RIFF' && ascii(u, 8, 12) === 'WEBP') return 'WebP';
  if (ascii(u, 4, 8) === 'ftyp') {
    const b = ascii(u, 8, Math.min(u32(u, 0), 256));
    if (/avif|avis/.test(b)) return 'AVIF';
    if (/hei[cxms]|hev[cms]|mif1|msf1/.test(b)) return 'HEIC';
  }
  return null;
}

const EXTS = { JPEG: ['jpg', 'jpeg', 'jpe', 'jfif'], PNG: ['png'], GIF: ['gif'], WebP: ['webp'], HEIC: ['heic', 'heif', 'hif'], AVIF: ['avif'] };

async function parseFile(u) {
  const r = newResult();
  r.fmt = detect(u);
  if (!r.fmt) return r;
  try {
    if (r.fmt === 'JPEG') parseJPEG(u, r);
    else if (r.fmt === 'PNG') await parsePNG(u, r);
    else if (r.fmt === 'WebP') { parseWebP(u, r); findXmp(u, r); }
    else if (r.fmt === 'GIF') parseGIF(u, r);
    else parseISO(u, r);
  } catch (e) { r.parseError = e.message; }
  return r;
}

// ===== PART 4 START: 判定ロジック =====
const KW = [
  [/Midjourney/i, 'Midjourney'],
  [/DALL[\s·•\-_]?E/i, 'DALL·E'],
  [/Stable[\s_\-]?Diffusion|\bSDXL\b|stable-diffusion-webui/i, 'Stable Diffusion'],
  [/Adobe Firefly|\bFirefly\b/i, 'Adobe Firefly'],
  [/\bImagen\b/i, 'Google Imagen'],
  [/\bGemini\b|Nano ?Banana/i, 'Google Gemini'],
  [/SynthID/i, 'SynthID'],
  [/\bFLUX(\.\d)?\b/, 'FLUX'],
  [/Leonardo(\.Ai)?\b/i, 'Leonardo.Ai'],
  [/Ideogram/i, 'Ideogram'],
  [/NovelAI/i, 'NovelAI'],
  [/ComfyUI/i, 'ComfyUI'],
  [/AUTOMATIC1111/i, 'AUTOMATIC1111'],
  [/InvokeAI/i, 'InvokeAI'],
  [/\bSora\b/i, 'Sora'],
  [/OpenAI|ChatGPT/i, 'OpenAI'],
  [/Microsoft Designer|Bing Image Creator/i, 'Microsoft Designer / Bing Image Creator'],
  [/DreamStudio|Stability ?AI/i, 'Stability AI'],
  [/Civitai/i, 'Civitai'],
  [/Recraft/i, 'Recraft'],
  [/Negative prompt/i, 'プロンプト記述(Negative prompt)'],
  [/\bSteps: \d+/, '生成パラメータ(Steps:)']
];
const EDITORS = /Photoshop|Lightroom|GIMP|Affinity|Capture One|Paint\.NET|Snapseed|Canva|Illustrator/i;
const COMMON_SIZES = ['1024x1024','1536x1024','1024x1536','1792x1024','1024x1792','768x768','512x512','832x1216','1216x832','896x1152','1152x896','1344x768','768x1344'];

const gpsDec = (a, ref) => {
  if (!Array.isArray(a) || a.length < 3) return null;
  const v = a[0] + a[1] / 60 + a[2] / 3600;
  return (ref === 'S' || ref === 'W') ? -v : v;
};

function evaluate(r) {
  const ev = [];
  const add = (lv, t) => ev.push({ lv, t });
  const E = r.exif || { ifd0: {}, exif: {}, gps: {} };

  // 検索対象のテキスト一覧(出典付き)
  const srcs = [];
  for (const g of ['ifd0', 'exif'])
    for (const [k, v] of Object.entries(E[g])) if (typeof v === 'string' && v) srcs.push({ n: 'EXIF ' + k, t: v });
  r.xmp.forEach(x => srcs.push({ n: 'XMP', t: x }));
  r.pngText.forEach(t => srcs.push({ n: 'PNGテキスト「' + t.key + '」', t: t.key + '\n' + t.val }));
  r.comments.forEach(c => srcs.push({ n: 'コメント', t: c }));
  r.iptc.forEach(([k, v]) => srcs.push({ n: 'IPTC ' + k, t: v }));
  const jbStr = r.jumbf.length ? latin1(concat(r.jumbf)) : '';
  const c2pa = jbStr.includes('c2pa');
  if (jbStr) srcs.push({ n: 'C2PA(JUMBF)', t: jbStr });

  // C2PA の有無
  if (c2pa) add('info', 'C2PA(Content Credentials)のデータを検出しました(署名の検証は行っていません)');
  else if (jbStr) add('info', 'JUMBFデータを検出しましたが、C2PAとは確認できませんでした');

  // DigitalSourceType
  const codes = new Set();
  for (const s of srcs) {
    for (const m of s.t.matchAll(/digitalsourcetype\/([A-Za-z]+)/gi)) codes.add(m[1]);
    for (const m of s.t.matchAll(/DigitalSourceType["'>\s=:]+([A-Za-z]+)/g)) codes.add(m[1]);
  }
  for (const c of codes) {
    if (/algorithmicMedia/i.test(c)) add('strong', 'DigitalSourceType が生成AIを示しています:' + c);
    else if (/^(digitalCapture|computationalCapture|negativeFilm|positiveFilm)$/i.test(c)) add('counter', 'DigitalSourceType が撮影由来を示しています:' + c);
    else if (/composite|digitalCreation|virtual/i.test(c)) add('weak', 'DigitalSourceType に合成・デジタル制作の記載があります:' + c);
  }

  // 生成ツール名・パラメータのキーワード
  const hit = new Map();
  for (const s of srcs) for (const [re, label] of KW) if (!hit.has(label) && re.test(s.t)) hit.set(label, s.n);
  for (const [label, n] of hit) add('strong', label + ' の記載を検出(出典:' + n + ')');
  // ComfyUI のワークフロー(PNG)
  if (!hit.has('ComfyUI') && r.pngText.some(t => /^(prompt|workflow)$/i.test(t.key) && /class_type|"nodes"\s*:/.test(t.val)))
    add('strong', 'ComfyUI 形式のワークフロー(prompt / workflow)を検出');

  // カメラ情報
  const cam = [E.ifd0.Make, E.ifd0.Model, E.exif.ExposureTime, E.exif.FNumber, E.exif.ISO, E.exif.DateTimeOriginal]
    .filter(v => v !== undefined && v !== '').length;
  if (cam >= 5) {
    add('counter', 'カメラ由来のEXIFが揃っています(メーカー・機種・露出・ISO・撮影日時など)');
    if (E.exif.LensModel) add('counter', 'レンズ情報があります:' + E.exif.LensModel);
    if (E.exif.MakerNote) add('counter', 'MakerNote(メーカー独自情報)があります');
  } else if (cam === 0) add('weak', 'カメラ情報(メーカー・機種・露出など)がありません');
  else add('info', 'カメラ情報が一部のみあります(' + cam + '/6項目)');

  // 編集ソフト
  const sw = [E.ifd0.Software, ...r.xmp.map(x => (x.match(/CreatorTool\s*(?:=\s*"([^"]*)"|>([^<]*)<)/) || [])[1] || (x.match(/CreatorTool\s*>([^<]*)</) || [])[1])].filter(Boolean);
  sw.forEach(s => { if (EDITORS.test(s)) add('info', '画像編集ソフトの記載:' + s); });

  // サイズ
  const dim = r.width + 'x' + r.height;
  if (r.width && cam < 5) {
    if (COMMON_SIZES.includes(dim)) add('weak', 'サイズ ' + r.width + '×' + r.height + ' は生成AIで多く使われる値です');
    else if (r.width >= 512 && r.height >= 512 && r.width % 64 === 0 && r.height % 64 === 0)
      add('weak', 'サイズ ' + r.width + '×' + r.height + ' は64の倍数です(生成AIで多い傾向)');
  }

  // メタ情報の欠如
  if (!r.exif && !r.xmp.length && !r.pngText.length && !r.comments.length && !r.iptc.length && !jbStr)
    add('weak', 'メタ情報がほぼありません(削除または再エンコードされた可能性があります)');

  // GPS
  const lat = gpsDec(E.gps.GPSLatitude, E.gps.GPSLatitudeRef), lon = gpsDec(E.gps.GPSLongitude, E.gps.GPSLongitudeRef);
  const gps = (lat != null && lon != null) ? { lat, lon } : null;

  const strong = ev.filter(e => e.lv === 'strong').length;
  const weak = ev.filter(e => e.lv === 'weak').length;
  let verdict;
  if (strong > 0) verdict = {
    cls: 'ai', title: 'AI生成の痕跡あり',
    sub: '生成AIを示す記載が見つかりました(強い根拠 ' + strong + '件)。' + (cam >= 5 ? 'カメラEXIFも揃っているため、実写画像の加工・合成の可能性もあります。' : '')
  };
  else if (cam >= 5) verdict = {
    cls: 'real', title: '実写の可能性が高い',
    sub: '生成AIの痕跡は見つからず、カメラ由来のEXIFが揃っています。ただしEXIFは書き換え可能です。'
  };
  else verdict = {
    cls: 'unknown', title: '痕跡なし(判定不能)',
    sub: '生成AIを示す記載は見つかりませんでした(弱い根拠 ' + weak + '件)。AI生成でないことの証明ではありません。'
  };
  return { ev, verdict, cam, gps, c2pa, srcs };
}

// ===== PART 5 START: 結果表示・UI =====
let curUrl = null;

const fmtSize = n => n < 1024 ? n + ' B' : n < 1048576 ? (n / 1024).toFixed(1) + ' KB' : (n / 1048576).toFixed(2) + ' MB';
const rnd = x => typeof x === 'number' ? (Number.isInteger(x) ? String(x) : String(Math.round(x * 10000) / 10000)) : String(x);
function fmtVal(k, v) {
  if (Array.isArray(v)) return v.map(rnd).join(', ');
  if (k === 'ExposureTime' && typeof v === 'number') return (v > 0 && v < 1 ? '1/' + Math.round(1 / v) : rnd(v)) + ' 秒';
  if (k === 'FNumber' && typeof v === 'number') return 'f/' + rnd(v);
  if ((k === 'FocalLength' || k === 'FocalLengthIn35mm') && typeof v === 'number') return rnd(v) + ' mm';
  return rnd(v);
}
function xmpGet(x, name) {
  const m = x.match(new RegExp(name + '\\s*=\\s*"([^"]*)"')) || x.match(new RegExp('<' + name + '[^>]*>\\s*([^<]+?)\\s*<'));
  return m ? m[1] : null;
}

function section(parent, title, rows, open = true) {
  if (!rows.length) return;
  const d = el('details', 'sec'); d.open = open;
  d.appendChild(el('summary', '', title));
  const t = el('table');
  rows.forEach(([k, v]) => {
    const tr = el('tr');
    let s = String(v);
    if (s.length > 300) s = s.slice(0, 300) + '…(全文は下の生データ)';
    tr.appendChild(el('th', '', k)); tr.appendChild(el('td', '', s));
    t.appendChild(tr);
  });
  d.appendChild(t); parent.appendChild(d);
}
function showMsg(msg, cls = 'err') {
  const out = $('out'); out.textContent = '';
  const c = el('div', 'card'); c.appendChild(el('div', cls, msg)); out.appendChild(c);
}
function loadPreview(file) {
  return new Promise(res => {
    if (curUrl) URL.revokeObjectURL(curUrl);
    curUrl = URL.createObjectURL(file);
    const im = new Image();
    im.onload = () => res({ ok: true, w: im.naturalWidth, h: im.naturalHeight });
    im.onerror = () => res({ ok: false });
    im.src = curUrl;
  });
}

function render(file, r, res, pv) {
  const out = $('out'); out.textContent = '';
  const v = res.verdict;
  const vc = el('div', 'card verdict ' + v.cls);
  vc.appendChild(el('h2', '', v.title));
  vc.appendChild(el('div', '', v.sub));
  vc.appendChild(el('div', 'small', '※ メタ情報に基づく参考結果です。削除・改変されたメタ情報は検出できません。'));
  out.appendChild(vc);

  const top = el('div', 'card top');
  const pvd = el('div', 'pv');
  const img = el('img'); img.alt = 'プレビュー(端末内表示)';
  pvd.appendChild(img);
  if (pv.ok) { img.src = curUrl; img.style.display = 'block'; }
  else pvd.appendChild(el('div', 'small', 'プレビューを表示できません(この形式をブラウザが表示できない可能性があります。解析は実施済みです)'));
  top.appendChild(pvd);
  const evd = el('div'); evd.style.flex = '1'; evd.style.minWidth = '260px';
  evd.appendChild(el('h3', '', '判定の根拠'));
  const ul = el('ul', 'ev');
  const LB = { strong: '強い根拠', weak: '弱い根拠', counter: '実写寄り', info: '参考' };
  const order = ['strong', 'weak', 'counter', 'info'];
  const list = res.ev.slice().sort((a, b) => order.indexOf(a.lv) - order.indexOf(b.lv));
  if (!list.length) ul.appendChild(el('li', '', '根拠となる情報は見つかりませんでした'));
  list.forEach(e => {
    const li = el('li'); li.appendChild(el('span', 'tag t-' + e.lv, LB[e.lv])); li.appendChild(el('span', '', e.t)); ul.appendChild(li);
  });
  evd.appendChild(ul);
  if (res.gps) evd.appendChild(el('div', 'warn', '⚠ 位置情報(GPS)が含まれています:緯度 ' + res.gps.lat.toFixed(5) + ' / 経度 ' + res.gps.lon.toFixed(5) + '。共有前にご注意ください。'));
  top.appendChild(evd); out.appendChild(top);

  const card = el('div', 'card'); card.appendChild(el('h3', '', 'メタ情報'));
  const ext = (file.name.split('.').pop() || '').toLowerCase();
  const extOk = (EXTS[r.fmt] || []).includes(ext);
  section(card, 'ファイル情報', [
    ['ファイル名', file.name], ['サイズ', fmtSize(file.size)], ['MIME(ブラウザ申告)', file.type || '(不明)'],
    ['更新日時', new Date(file.lastModified).toLocaleString('ja-JP')],
    ['実際の形式(先頭バイトで判定)', r.fmt + (extOk ? '' : '  ⚠ 拡張子(.' + ext + ')と一致しません')],
    ['画像サイズ', r.width ? r.width + ' × ' + r.height + ' px' : '(取得できませんでした)']
  ]);
  const E = r.exif;
  if (E) {
    section(card, 'EXIF(基本)', Object.entries(E.ifd0).map(([k, x]) => [k, fmtVal(k, x)]));
    section(card, 'EXIF(撮影情報)', Object.entries(E.exif).map(([k, x]) => [k, fmtVal(k, x)]));
    section(card, 'EXIF(GPS)⚠個人情報', Object.entries(E.gps).map(([k, x]) => [k, fmtVal(k, x)]));
  } else section(card, 'EXIF', [['EXIF', '(なし)']]);

  const xr = [];
  r.xmp.forEach(x => {
    ['xmp:CreatorTool', 'xmp:CreateDate', 'xmp:ModifyDate', 'stEvt:softwareAgent', 'Iptc4xmpExt:DigitalSourceType']
      .forEach(k => { const g = xmpGet(x, k); if (g) xr.push([k, g]); });
  });
  section(card, 'XMP(主要項目)', xr);
  section(card, 'IPTC', r.iptc);
  section(card, 'PNGテキスト', r.pngText.map(t => [t.key, t.val]));
  section(card, 'コメント', r.comments.map((c, i) => ['コメント' + (i + 1), c]));
  section(card, 'C2PA', [['C2PA / JUMBF', res.c2pa ? 'あり(署名検証は未実施)' : (r.jumbf.length ? 'JUMBFあり(C2PA未確認)' : 'なし')]]);
  out.appendChild(card);

  const raw = el('details', 'card');
  raw.appendChild(el('summary', '', '生データ(XMP・PNGテキスト・コメント全文)'));
  r.xmp.forEach(x => raw.appendChild(el('pre', '', x)));
  r.pngText.forEach(t => raw.appendChild(el('pre', '', t.key + ':\n' + t.val)));
  r.comments.forEach(c => raw.appendChild(el('pre', '', c)));
  out.appendChild(raw);
}

async function handleFile(file) {
  if (!file) return;
  if (file.size > MAX) { showMsg('ファイルサイズが上限(50MB)を超えています:' + fmtSize(file.size)); return; }
  if (file.size === 0) { showMsg('空のファイルです'); return; }
  showMsg('解析中…', 'small');
  try {
    const u = new Uint8Array(await file.arrayBuffer());
    const r = await parseFile(u);
    if (!r.fmt) { showMsg('対応していない形式です(JPEG / PNG / WebP / HEIC / AVIF / GIF のみ)'); return; }
    const pv = await loadPreview(file);
    if (!r.width && pv.ok) { r.width = pv.w; r.height = pv.h; }
    render(file, r, evaluate(r), pv);
  } catch (e) {
    showMsg('解析中にエラーが発生しました:' + e.message);
  }
}

const drop = $('drop'), inp = $('file');
drop.addEventListener('click', () => inp.click());
drop.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); inp.click(); } });
inp.addEventListener('change', () => { handleFile(inp.files[0]); inp.value = ''; });
['dragenter', 'dragover'].forEach(t => drop.addEventListener(t, e => { e.preventDefault(); drop.classList.add('over'); }));
['dragleave', 'drop'].forEach(t => drop.addEventListener(t, e => { e.preventDefault(); drop.classList.remove('over'); }));
drop.addEventListener('drop', async e => {
  const fs = e.dataTransfer.files;
  if (!fs.length) return;
  await handleFile(fs[0]);
  if (fs.length > 1) {
    const n = el('div', 'card small', '複数のファイルが渡されたため、先頭の1枚のみ解析しました。');
    $('out').prepend(n);
  }
});
// ブラウザ既定の「ファイルを開く」動作を防止(画面遷移の防止)
['dragover', 'drop'].forEach(t => window.addEventListener(t, e => e.preventDefault()));
