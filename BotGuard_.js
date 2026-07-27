const crypto = require('crypto');

// ─── 32-bit integer helpers ───

function to32(val) {
  return val | 0;
}

function u32(val) {
  return val >>> 0;
}

function ushr(val, n) {
  return u32(val) >>> n;
}

// ─── VMState ───

class VMState {
  constructor() {
    this.getters = {};
    this.keyArr = [];
    this.seed = 0;
    this.pos = null;
    this.bytecode = [];
    this.bcLength = 0;
    this.loop = 0;
    this.decompiled = '';
    this.bytePos = 0;
    this.maxIter = 8001;
    this.strArr = [];
    for (let i = 0; i < 287; i++) {
      this.strArr.push(String.fromCharCode(i));
    }
    this.ops = {};
  }

  addGetter(value, N, T) {
    if (T === 87 || T === 160 || T === 21) {
      const container = { v: value };
      return {
        create: () => container.v,
        concat: (K) => { container.v = K; },
      };
    } else {
      const L = [38, -57, 93, 14, -47, -42, value, -10, -79, -72];
      return {
        create: (X) => null,
        concat: () => L[6],
      };
    }
  }

  setKey(idx, val) {
    if (idx === 87 || idx === 160 || idx === 21) {
      if (this.getters[idx]) {
        const g = this.getters[idx];
        if (g.concat) g.concat(val);
      } else {
        this.getters[idx] = this.addGetter(val, 0, idx);
      }
    } else {
      if ([444, 122, 364, 192, 239, 360, 136, 460, 7, 477].includes(idx)) {
        if (!this.getters[idx]) {
          this.getters[idx] = this.addGetter(val, 126, idx);
        }
      } else {
        this.getters[idx] = this.addGetter(val, 49, idx);
      }
    }
    if (idx === 21) {
      const [seedVal] = this.read(false, 32);
      this.seed = seedVal;
      this.pos = null;
    }
  }

  getKey(idx) {
    const L = this.getters[idx];
    if (L === undefined) {
      return [null, [{}, 30, idx]];
    }
    if (idx === 87 || idx === 160 || idx === 21) {
      return [L.create(), null];
    }
    L.create(idx * 4 * idx + idx * -57 + -22);
    return [L.concat(), null];
  }

  encr(keys, pos, seed) {
    let key = to32(keys[3]);
    let keys2 = to32(keys[2]);
    for (let idx = 0; idx < 14; idx++) {
      pos = to32(ushr(pos, 8) | u32(pos) << 24);
      pos = to32(pos + seed);
      key = to32(ushr(key, 8) | u32(key) << 24);
      key = to32(key + keys2);
      key ^= to32(idx + 930);
      pos ^= to32(keys2 + 930);
      keys2 = to32(u32(keys2) << 3 | ushr(keys2, 29));
      keys2 ^= key;
      seed = to32(u32(seed) << 3 | ushr(seed, 29));
      seed ^= pos;
    }
    return [
      (seed >> 24) & 255, (seed >> 16) & 255, (seed >> 8) & 255, seed & 255,
      (pos >> 24) & 255, (pos >> 16) & 255, (pos >> 8) & 255, pos & 255,
    ];
  }

  read(enc, bits) {
    const [bbpos, err] = this.getKey(87);
    if (err) return [0, err];
    let bpos = bbpos;
    if (bpos >= this.bcLength) return [0, [{}, 31]];
    let X = to32(bpos);
    let P = to32(bits);
    let K = 0;
    const origBpos = bpos;
    while (P > 0) {
      const c = X % 8;
      const uArr = X >> 3;
      if (uArr >= this.bytecode.length) {
        this.setKey(87, to32(origBpos + bits));
        return [0, [{}, 31]];
      }
      let bg = 8 - c;
      let p = this.bytecode[uArr];
      if (bg >= P) bg = P;
      if (enc) {
        const E = X;
        if (this.pos !== (E >> 6)) {
          this.pos = E >> 6;
          const [eVal, err2] = this.getKey(21);
          if (err2) {
            this.setKey(87, to32(origBpos + bits));
            return [0, err2];
          }
          this.keyArr = this.encr([0, 0, eVal[1], eVal[2]], this.pos, this.seed);
        }
        if (this.keyArr.length) {
          p ^= this.keyArr[uArr & 7];
        }
      }
      K |= ((p >> (8 - c - bg)) & ((1 << bg) - 1)) << (P - bg);
      P -= bg;
      X += bg;
    }
    this.setKey(87, to32(origBpos + bits));
    return [to32(K), null];
  }

  getByte() {
    const [b0, err] = this.read(true, 8);
    if (err) return [0, err];
    let b = to32(b0);
    if (b & 128) {
      b ^= 128;
      const [idx, err2] = this.read(true, 2);
      if (err2) return [0, err2];
      b = to32(b << 2) + to32(idx);
    }
    return [b, null];
  }

  getByte2() {
    const [b0, err] = this.read(true, 8);
    if (err) return [0, err];
    let b = b0;
    if (b & 128) {
      const [idx, err2] = this.read(true, 8);
      if (err2) return [0, err2];
      b = to32((b & 127) | (idx << 7));
    }
    return [to32(b), null];
  }

  initKey(idx, val) {
    this.setKey(idx, val);
  }

  makeNewOp(fnStr) {
    const fn = fnStr.substring(2);
    const pat1 = /^function\s*\(\w+\)\s*\{\s*\w+\s*\(\s*1\s*,\s*\w+\s*\)\s*\}$/;
    const pat2 = /^function\s*\(\w+\)\s*\{\s*\w+\s*\(\s*2\s*,\s*\w+\s*\)\s*\}$/;
    const pat3 = /^function\s*\(\w+,\s*\w+,\s*\w+\)\s*\{\s*\w+\s*\(\(\w+=\(\w+=\(\w+=\w+\(\w+\),\w+\(\w+\)\),\w+\)\.\w+\[\w+\]&&\w+\(\w+,\w+\),\w+\),\w+,\w+\)\s*\}$/;

    if (pat1.test(fn)) {
      return () => {
        const [dst, err] = this.getByte();
        if (err) return ['', err];
        let intVal = 0;
        for (let i = 0; i < 1; i++) {
          const [val, err2] = this.read(true, 8);
          if (err2) return ['', err2];
          intVal = to32((intVal << 8) | val);
        }
        this.setKey(dst, intVal);
        return [`r${dst} = ${intVal}`, null];
      };
    } else if (pat2.test(fn)) {
      return () => {
        const [dst, err] = this.getByte();
        if (err) return ['', err];
        let intVal = 0;
        for (let i = 0; i < 2; i++) {
          const [val, err2] = this.read(true, 8);
          if (err2) return ['', err2];
          intVal = to32((intVal << 8) | val);
        }
        this.setKey(dst, intVal);
        return [`r${dst} = ${intVal}`, null];
      };
    } else if (pat3.test(fn)) {
      return () => {
        const [src, err] = this.getByte();
        if (err) return ['', err];
        const [dst, err2] = this.getByte();
        if (err2) return ['', err2];
        if (this.getters[src] !== undefined) {
          const [srcKey] = this.getKey(src);
          this.setKey(dst, srcKey);
          return [`r${dst} = r${src}`, null];
        }
        return ['', null];
      };
    } else {
      return () => [`UNKNOWN: ${fn}`, null];
    }
  }

  setup() {
    const s = this;
    s.initKey(87, 0);
    s.initKey(57, 144);
    s.initKey(443, 0);
    s.initKey(195, []);
    s.initKey(7, 'rnd(4)');
    s.initKey(75, 0);
    s.initKey(338, {});
    s.initKey(364, []);
    s.initKey(15, 'window');
    s.initKey(6, 32);
    s.initKey(192, 'rnd(4)');
    s.initKey(136, []);
    s.initKey(444, [160, 0, 0]);
    s.initKey(21, [0, 0, 0]);
    s.initKey(477, [2048]);
    s.initKey(160, 0);
    s.initKey(360, []);
    s.initKey(239, []);
    s.initKey(122, 'rnd(4)');
    s.initKey(460, [0, 0, 0]);

    // USHR - 328
    s.ops[328] = () => {
      const [a, err] = s.getByte();
      if (err) return ['', err];
      const [c, err2] = s.read(true, 8);
      if (err2) return ['', err2];
      const [u, err3] = s.getByte();
      if (err3) return ['', err3];
      const [, err4] = s.getKey(a);
      if (err4) return ['', err4];
      const res = `r${a} >>> ${c}`;
      s.setKey(u, res);
      return [res, null];
    };

    // SETPROP - 65
    s.ops[65] = () => {
      const [p, err] = s.getByte();
      if (err) return ['', err];
      const [u, err2] = s.getByte();
      if (err2) return ['', err2];
      const [a, err3] = s.getByte();
      if (err3) return ['', err3];
      const [aa, err4] = s.getKey(a);
      if (err4) return ['', err4];
      const [cc, err5] = s.getKey(p);
      if (err5) return ['', err5];
      const [uu, err6] = s.getKey(u);
      if (err6) return ['', err6];
      let res = `r${p}[r${u}] = r${a}`;
      if (p === 21) {
        if (Array.isArray(cc) && typeof uu === 'number' && uu < cc.length) {
          cc[uu] = aa;
          res = `KEYS CHANGED -> ${JSON.stringify(cc)}`;
        }
        s.pos = null;
        if (uu === 2) {
          const [seedVal, err7] = s.read(false, 32);
          if (err7) return ['', err7];
          s.seed = seedVal;
          s.pos = null;
        }
      }
      return [res, null];
    };

    // NOP - 191
    s.ops[191] = () => ['', null];

    // JNZ - 487
    s.ops[487] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [a, err2] = s.getByte();
      if (err2) return ['', err2];
      const [, err3] = s.getKey(c);
      if (err3) return ['', err3];
      const [aVal, err4] = s.getKey(a);
      if (err4) return ['', err4];
      return [`if (r${c} != 0) goto ${aVal}`, null];
    };

    // IN - 220
    s.ops[220] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [a, err2] = s.getByte();
      if (err2) return ['', err2];
      const [u, err3] = s.getByte();
      if (err3) return ['', err3];
      const [, err4] = s.getKey(a);
      if (err4) return ['', err4];
      const [, err5] = s.getKey(c);
      if (err5) return ['', err5];
      const res = `r${c} in r${a} | 0`;
      s.setKey(u, res);
      return [res, null];
    };

    // LOADOP - 307
    s.ops[307] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [a, err2] = s.getByte();
      if (err2) return ['', err2];
      const [key, err3] = s.getKey(c);
      if (err3) return ['', err3];
      s.setKey(a, s.makeNewOp(key));
      return [`r${a} = eval(r${c})`, null];
    };

    // INITPROP - 45
    s.ops[45] = () => {
      const obj = { XT: 0, j: [] };
      const [v1, err] = s.getByte();
      if (err) return ['', err];
      const [xt, err2] = s.getByte();
      if (err2) return ['', err2];
      obj.XT = xt;
      const [lengthR, err3] = s.read(true, 8);
      if (err3) return ['', err3];
      const length = to32(lengthR) - 1;
      const [v0, err4] = s.getByte();
      if (err4) return ['', err4];
      for (let i = 0; i < length; i++) {
        const [b, err5] = s.getByte();
        if (err5) return ['', err5];
        obj.j.push(b);
      }
      const [lr, err6] = s.getKey(v0);
      if (err6) return ['', err6];
      const [wd, err7] = s.getKey(v1);
      if (err7) return ['', err7];
      for (let i = length - 1; i >= 0; i--) {
        const [kv, err8] = s.getKey(obj.j[i]);
        if (err8) return ['', err8];
        obj.j[i] = kv;
      }
      return ['', null];
    };

    // 393 - event handler
    s.ops[393] = () => {
      const [a, err] = s.getByte();
      if (err) return ['', err];
      const [u, err2] = s.getByte();
      if (err2) return ['', err2];
      const [p, err3] = s.getByte();
      if (err3) return ['', err3];
      const [c, err4] = s.getByte();
      if (err4) return ['', err4];
      for (const r of [c, u, p]) {
        const [, e] = s.getKey(r);
        if (e) return ['', e];
      }
      s.setKey(a, `function(${c}, ${u}, ${p})`);
      return [`r${a} = createEventHandler(${c}, context, ${u}, ${p})`, null];
    };

    // OR - 453
    s.ops[453] = () => {
      const [u, err] = s.getByte();
      if (err) return ['', err];
      const [c, err2] = s.getByte();
      if (err2) return ['', err2];
      const [a, err3] = s.getByte();
      if (err3) return ['', err3];
      const [, err4] = s.getKey(u);
      if (err4) return ['', err4];
      const [, err5] = s.getKey(c);
      if (err5) return ['', err5];
      const res = `r${a} = r${u} || r${c}`;
      s.setKey(a, res);
      return [res, null];
    };

    // LOADARRAY - 263
    s.ops[263] = () => {
      const [u, err] = s.getByte();
      if (err) return ['', err];
      const [p, err2] = s.getByte2();
      if (err2) return ['', err2];
      const c = [];
      for (let i = 0; i < p; i++) {
        const [val, err3] = s.read(true, 8);
        if (err3) return ['', err3];
        c.push(val);
      }
      s.setKey(u, c);
      return [`r${u} = [${c}]`, null];
    };

    // LOADSTRING - 362
    s.ops[362] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [u, err2] = s.getByte2();
      if (err2) return ['', err2];
      let a = '';
      const [V, err3] = s.getKey(274);
      if (err3) return ['', err3];
      const g = Array.isArray(V) ? V.length : 0;
      let p = 0;
      for (let i = 0; i < u; i++) {
        const [bIdx, err4] = s.getByte2();
        if (err4) return ['', err4];
        p = g ? to32(to32(p) + to32(bIdx)) % g : 0;
        if (Array.isArray(V) && p < V.length) {
          const idxVal = V[p];
          if (idxVal < s.strArr.length) {
            a += s.strArr[idxVal];
          }
        }
      }
      s.setKey(c, a);
      return [`r${c} = "${a}"`, null];
    };

    // ADD - 381
    s.ops[381] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [a, err2] = s.getByte();
      if (err2) return ['', err2];
      const [, err3] = s.getKey(c);
      if (err3) return ['', err3];
      const [, err4] = s.getKey(a);
      if (err4) return ['', err4];
      const res = `r${a} = r${a} + r${c}`;
      s.setKey(a, res);
      return [res, null];
    };

    // NEWARRAY - 326
    s.ops[326] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      s.setKey(c, []);
      return [`r${c} = []`, null];
    };

    // 281 - addEventListener
    s.ops[281] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [a, err2] = s.getByte();
      if (err2) return ['', err2];
      const [u, err3] = s.getByte();
      if (err3) return ['', err3];
      const [p, err4] = s.getByte();
      if (err4) return ['', err4];
      for (const r of [p, u, a, c]) {
        const [, e] = s.getKey(r);
        if (e) return ['', e];
      }
      if (c !== 0) {
        s.setKey(75, [c, u]);
      }
      return [`addEventListener(r${c}, r${a})`, null];
    };

    // 100 - removeEventListener
    s.ops[100] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [, err2] = s.getKey(c);
      if (err2) return ['', err2];
      return [`removeEventListener(r${c})`, null];
    };

    // TOSTRING - 283
    s.ops[283] = () => {
      const [c, err] = s.getByte();
      if (err) return ['', err];
      const [a, err2] = s.getByte();
      if (err2) return ['', err2];
      const [, err3] = s.getKey(c);
      if (err3) return ['', err3];
      const res = `r${a} = "" + r${c}`;
      s.setKey(a, res);
      return [res, null];
    };

    // GETPROP - 467
    s.ops[467] = () => {
      const [u, err] = s.getByte();
      if (err) return ['', err];
      const [c, err2] = s.getByte();
      if (err2) return ['', err2];
      const [a, err3] = s.getByte();
      if (err3) return ['', err3];
      const [, err4] = s.getKey(u);
      if (err4) return ['', err4];
      const [, err5] = s.getKey(c);
      if (err5) return ['', err5];
      return [`r${a} = r${u}[r${c}]`, null];
    };

    // HALT - 289
    s.ops[289] = () => {
      s.setKey(87, s.bcLength);
      return [`goto ${s.bcLength} // EOF`, null];
    };

    // LOADI32 - 89
    s.ops[89] = () => {
      const [dst, err] = s.getByte();
      if (err) return ['', err];
      let res = 0;
      for (let i = 0; i < 4; i++) {
        const [val, err2] = s.read(true, 8);
        if (err2) return ['', err2];
        res = to32(to32(res) << 8 | val);
      }
      s.setKey(dst, res);
      return [`r${dst} = ${res}`, null];
    };

    // TYPEOF - 348
    s.ops[348] = () => {
      const [a, err] = s.getByte();
      if (err) return ['', err];
      const [c, err2] = s.getByte();
      if (err2) return ['', err2];
      const [, err3] = s.getKey(a);
      if (err3) return ['', err3];
      const res = `r${c} = typeof r${a}`;
      s.setKey(c, res);
      return [res, null];
    };
  }

  handler(err) {
    if (this.loop === 0) {
      const [loopIdx0] = this.getKey(160);
      const loopIdx = to32(loopIdx0) >> 3;
      const errVals = err;
      if (errVals.length >= 3) {
        this.decompiled += `r239.push(${errVals[1]}, ${(loopIdx >> 8) & 255}, ${loopIdx & 255}, ${to32(errVals[2]) & 255})\n`;
      }
      this.decompiled += `for (let idx = 0; idx < loop; idx++) {\n`;
      this.decompiled += `r360.push(95)\n`;
      this.decompiled += `r122.push(9, 0, 0)\n`;
      this.decompiled += `}\n`;
    }
    this.loop += 1;
  }

  getBytecode(enc) {
    const b64 = enc.substring(3);
    const buf = Buffer.from(b64, 'base64');
    return Array.from(buf);
  }

  decompile(enc) {
    this.bytecode = this.getBytecode(enc);
    this.bcLength = to32(this.bytecode.length) << 3;
    this.setup();

    while (this.maxIter > 0) {
      this.maxIter -= 1;
      const [bp, err] = this.getKey(87);
      if (err) {
        this.handler(err);
        continue;
      }
      this.bytePos = bp;
      if (this.bytePos >= this.bcLength) break;
      this.setKey(160, this.bytePos);
      const [opcode, err2] = this.getByte();
      if (err2) {
        this.handler(err2);
        continue;
      }
      const [op, err3] = this.getKey(opcode);
      if (err3) {
        this.handler(err3);
        continue;
      }
      if (typeof op === 'function') {
        const [result, err4] = op();
        if (err4) {
          this.handler(err4);
        } else {
          this.decompiled += result + '\n';
        }
      } else {
        this.handler([{}, 21, opcode]);
      }
    }

    return this.decompiled.replace(/loop/g, String(this.loop));
  }
}

// ─── Parser ───

function parse(decompiled) {
  let key = '';
  const arr = [];
  let loop = '';

  for (const line of decompiled.split('\n')) {
    if (line.includes(' = ')) {
      const parts = line.split(' = ');
      if (parts.length === 2 && parts[1].trim().length === 3) {
        const val = parseInt(parts[1].trim(), 10);
        if (!isNaN(val)) {
          key = parts[1].trim();
        }
      }
    }
    if (line.includes('.push(') && line.includes(',')) {
      const start = line.indexOf('(') + 1;
      const end = line.indexOf(')');
      if (start > 0 && end > start) {
        const s = line.substring(start, end);
        for (const part of s.split(',')) {
          const val = parseInt(part.trim(), 10);
          if (!isNaN(val)) {
            arr.push(val);
          }
        }
      }
    }
    if (line.includes('< ') && line.includes('; idx++)')) {
      const start = line.indexOf('< ') + 2;
      const end = line.indexOf('; idx++)');
      if (start > 2 && end > start) {
        loop = line.substring(start, end);
      }
    }
  }

  const keyInt = key ? parseInt(key, 10) : 0;
  const loopInt = loop ? parseInt(loop, 10) : 0;
  return { key: keyInt, arr: Buffer.from(arr), loop: loopInt };
}

// ─── Sign (Token Generator) ───

class Meta {
  constructor(data) {
    this.slice = Buffer.isBuffer(data) ? [...data] : [...data];
    this.ew = 0;
    this.br = [];
  }
}

function rnd(n) {
  return Array.from(crypto.randomBytes(n));
}

function toArr(v1, v2) {
  const int32Val = v2 - 1;
  const arr = new Array(v2).fill(0);
  for (let i = int32Val; i >= 0; i--) {
    arr[v2 - 1 - i] = (u32(v1) >> (i * 8)) & 255;
  }
  return arr;
}

let r460 = [0, 0, 0];

function byteEncr(keyArr, v1, v2) {
  v1 = u32(v1);
  v2 = u32(v2);
  let key0 = u32(keyArr[3]);
  let keyArrVal = u32(keyArr[2]);
  for (let idx = 0; idx < 14; idx++) {
    v1 = u32(v1 >> 8 | v1 << 24);
    v1 = u32(v1 + v2);
    key0 = u32(key0 >> 8 | key0 << 24);
    key0 = u32(key0 + keyArrVal);
    key0 ^= u32(idx + 930);
    v1 ^= u32(keyArrVal + 930);
    keyArrVal = u32(keyArrVal << 3 | keyArrVal >> 29);
    keyArrVal ^= key0;
    v2 = u32(v2 << 3 | v2 >> 29);
    v2 ^= v1;
  }
  return [
    (v2 >> 24) & 255, (v2 >> 16) & 255, (v2 >> 8) & 255, v2 & 255,
    (v1 >> 24) & 255, (v1 >> 16) & 255, (v1 >> 8) & 255, v1 & 255,
  ];
}

function shiftBytes(obj, idx) {
  return u32(obj[idx] << 24 | obj[idx + 1] << 16 | obj[idx + 2] << 8 | obj[idx + 3]);
}

function modify(data, target, num) {
  let mod;
  if (target instanceof Meta) {
    const meta = target;
    mod = (b) => {
      const shLen = (meta.slice.length - 4) >> 3;
      if (meta.ew !== shLen) {
        meta.ew = shLen;
        const key = [0, 0, r460[1], r460[2]];
        const shPos = (shLen << 3) - 4;
        if (meta.slice.length >= shPos + 8) {
          meta.br = byteEncr(key, shiftBytes(meta.slice, shPos + 4), shiftBytes(meta.slice, shPos));
        }
      }
      if (meta.br.length) {
        meta.slice.push(meta.br[meta.slice.length & 7] ^ b);
      } else {
        meta.slice.push(b);
      }
    };
  } else {
    // target is an array reference
    mod = (b) => {
      target.push(b);
    };
  }

  if (num !== undefined && num !== 0) {
    mod(num & 255);
  }
  for (const b of data) {
    mod(b);
  }
}

function b64urlEncode(payload) {
  let result = Buffer.from(payload).toString('base64');
  result = result.replace(/\+/g, '-').replace(/\//g, '_').replace(/=/g, '');
  return result;
}

function sign(parsed) {
  r460 = [0, 0, 0];

  const r192 = new Meta(rnd(4));
  const r477 = [2048];
  const r360arr = [];
  const r122 = new Meta(rnd(4));
  const r444arr = [160, 0, 0];
  const r443 = parsed.key;
  const r239 = [...parsed.arr];

  for (let i = 0; i < parsed.loop; i++) {
    r360arr.push(95);
    modify([0, 0], r122, 9);
  }

  r477[0] -= 114;
  const uArr = toArr(r444arr.length + 2, 2);

  if (r239.length > 0) {
    const data = [...toArr(r239.length, 2), ...r239];
    modify(data, r444arr, 10);
  }

  modify(toArr(1, 1), r444arr, 109);
  modify(toArr(7, 1), r444arr);

  const r360data = [...toArr(r360arr.length, 2), ...r360arr];
  modify(r360data, r192, 122);

  let intAsf = 0;
  intAsf -= r444arr.length + 5;
  intAsf += r443 & 2047;

  if (r122.slice.length > 4) {
    intAsf -= r122.slice.length + 3;
  }

  if (intAsf > 0) {
    const padding = [...toArr(intAsf, 2), ...rnd(intAsf)];
    modify(padding, r444arr, 15);
  }

  if (r122.slice.length > 4) {
    if (r122.slice.length > 1000000) {
      r122.slice = r122.slice.slice(0, 1000000);
      modify([], r444arr, 255);
      modify([], r444arr, 30);
    }
    const r122data = [...toArr(r122.slice.length, 2), ...r122.slice];
    modify(r122data, r444arr, 156);
  }

  const result = [...rnd(2), ...r444arr];
  result[1] = result[0] ^ 6;
  result[3] = result[1] ^ uArr[0];
  result[4] = result[1] ^ uArr[1];

  return '!' + b64urlEncode(result);
}

// ─── Public API ───

function generateBG(bytecodeStr) {
  const vm = new VMState();
  const decompiled = vm.decompile(bytecodeStr);
  const parsed = parse(decompiled);
  return sign(parsed);
}

module.exports = { generateBG };
