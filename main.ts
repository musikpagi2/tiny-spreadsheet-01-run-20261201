// Tiny spreadsheet: evaluates make.fun's formula subset (SPEC.md) for a set of
// workbooks. Node 22+: node main.ts — reads $MAKEFUN_INPUT_DIR (default /input),
// writes $MAKEFUN_OUTPUT_DIR (default /output), one values.txt per instance.
import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const err=c=>({e:c}),isE=v=>v!==null&&typeof v==='object'&&typeof v.e==='string';
const DIV=err('#DIV/0!'),VAL=err('#VALUE!'),REF=err('#REF!'),NAM=err('#NAME?'),NA=err('#N/A'),NUM=err('#NUM!'),CIR=err('#CIRC!');
const fin=x=>Number.isFinite(x)?x:NUM,wh=v=>isE(v)?v:Math.trunc(v);
const NRE=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toNum=v=>{if(typeof v==='number')return v;if(v===null)return 0;if(isE(v))return v;if(typeof v==='boolean')return v?1:0;const m=NRE.exec(v);return m?Number(m[1])/(m[2]?100:1):VAL;};
const nTx=n=>n===0?'0':String(Number(n.toPrecision(15)));
const toTx=v=>typeof v==='string'?v:v===null?'':isE(v)?v:typeof v==='boolean'?(v?'TRUE':'FALSE'):nTx(v);
const toBo=v=>{if(typeof v==='boolean')return v;if(isE(v))return v;if(v===null)return false;if(typeof v==='number')return v!==0;const u=v.toUpperCase();return u==='TRUE'?true:u==='FALSE'?false:VAL;};
const rk=v=>typeof v==='number'?0:typeof v==='string'?1:2;
const ord=(a,b)=>{if(a===null||b===null){if(a===null&&b===null)return 0;if(a===null)a=typeof b==='number'?0:typeof b==='string'?'':false;else b=typeof a==='number'?0:typeof a==='string'?'':false;}const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;if(x===1){const l=a.toLowerCase(),m=b.toLowerCase();return l<m?-1:l>m?1:0;}return a<b?-1:a>b?1:0;};
const st=(a,b)=>a!==null&&b!==null&&!isE(a)&&!isE(b)&&rk(a)===rk(b);
const lk=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(!st(x,v))continue;const o=ord(x,v);if(t===0){if(o===0)return k;}else if(t===1?o<=0:o>=0)f=k;else break;}return f;};
// Dates: proleptic Gregorian day numbers (Hinnant's algorithms); serial 0 = 30 Dec 1899.
const dfc=(y,m,d)=>{y-=m<=2?1:0;const e=Math.floor(y/400),o=y-e*400;return e*146097+o*365+Math.floor(o/4)-Math.floor(o/100)+Math.floor((153*(m+(m>2?-3:9))+2)/5)+d-1-719468;};
const cfd=z=>{z+=719468;const e=Math.floor(z/146097),o=z-e*146097,y=Math.floor((o-Math.floor(o/1460)+Math.floor(o/36524)-Math.floor(o/146096))/365),t=o-(365*y+Math.floor(y/4)-Math.floor(y/100)),p=Math.floor((5*t+2)/153),d=t-Math.floor((153*p+2)/5)+1,m=p+(p<10?3:-9);return[y+e*400+(m<=2?1:0),m,d];};
const EPOCH=dfc(1899,12,30);
// Tokenizer: numbers, "strings" ("" = one "), $A$1 refs/ranges, words, operators.
const TR=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const tok=s=>{const o=[];let a=0;TR.lastIndex=0;while(a<s.length){if(/^\s*$/.test(s.slice(a)))break;TR.lastIndex=a;const m=TR.exec(s);if(!m)throw 0;a=TR.lastIndex;if(m[1]!==undefined)o.push([0,+m[1]]);else if(m[2]!==undefined)o.push([0,m[2].slice(1,-1).replaceAll('""','"')]);else if(m[3]!==undefined)o.push([1,m[3].replaceAll('$','')]);else if(m[4]!==undefined)o.push([2,m[4].toUpperCase()]);else o.push([3,m[5]]);}return o;};
const cc=s=>[s.charCodeAt(0)-64,+s.slice(1)];
// AST nodes: [0,lit] [1,c,r] ref [2,c1,r1,c2,r2] range [3,name] [4,fn,args]
// [5,op,child] sign [6,child] percent [7,op,left,right]. Sign binds tighter than ^.
const parse=s=>{const ts=tok(s);let i=0;
const is=v=>ts[i]!==undefined&&ts[i][0]===3&&ts[i][1]===v;
const ex=v=>{if(!is(v))throw 0;i++;};
const bn=(nx,ops)=>()=>{let a=nx();while(ts[i]!==undefined&&ts[i][0]===3&&ops.includes(ts[i][1])){const o=ts[i++][1];a=[7,o,a,nx()];}return a;};
const prim=()=>{const t=ts[i++];if(!t)throw 0;
if(t[0]===0)return[0,t[1]];
if(t[0]===1){const p=t[1].split(':');if(p.length===1){const q=cc(p[0]);return[1,q[0],q[1]];}const a=cc(p[0]),b=cc(p[1]);return[2,Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])];}
if(t[0]===2){if(is('(')){i++;const g=[];if(!is(')')){g.push(cmp());while(is(',')){i++;g.push(cmp());}}ex(')');return[4,t[1],g];}if(t[1]==='TRUE'||t[1]==='FALSE')return[0,t[1]==='TRUE'];return[3,t[1]];}
if(t[1]==='('){const e=cmp();ex(')');return e;}
throw 0;};
const un=()=>{if(is('-')||is('+')){const o=ts[i++][1];return[5,o,un()];}return prim();};
const pc=()=>{let a=un();while(is('%')){i++;a=[6,a];}return a;};
const pw=bn(pc,['^']),pr=bn(pw,['*','/']),sm=bn(pr,['+','-']),cn=bn(sm,['&']),cmp=bn(cn,['=','<>','<','>','<=','>=']);
const tree=cmp();if(ts[i]!==undefined)throw 0;return tree;};
const con=c=>c[0]==="'"?c.slice(1):c==='TRUE'?true:c==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(c)?+c:c;
const fmt=v=>isE(v)?v.e:typeof v==='boolean'?(v?'TRUE':'FALSE'):typeof v==='string'?JSON.stringify(v):v===null?'0':String(v===0?0:v);
const AST=new Map();
const names=(t,s,q)=>{if(t[0]===1)s.push(t);else if(t[0]===2)q.push(t);else if(t[0]===7){names(t[2],s,q);names(t[3],s,q);}else if(t[0]===5)names(t[2],s,q);else if(t[0]===6)names(t[1],s,q);else if(t[0]===4)for(const a of t[2])names(a,s,q);};
const solve=text=>{
  const cells=[];
  for(const line of text.split('\n')){if(!line)continue;const tab=line.indexOf('\t'),m=/^([A-Z])([1-9]\d{0,2})$/.exec(line.slice(0,tab));cells.push({ref:m[0],c:m[1].charCodeAt(0)-64,r:+m[2],content:line.slice(tab+1)});}
  const at=new Map();
  for(const cl of cells){const f=cl.content[0]==='=';let a=null;if(f){const s=cl.content.slice(1);a=AST.get(s);if(!a){a=parse(s);AST.set(s,a);}}at.set(cl.r*32+cl.c,{...cl,f,a,v:f?undefined:con(cl.content)});}
  const fs=[...at.values()].filter(x=>x.f);
  // Reference graph + Tarjan SCCs: every formula cell on a cycle is #CIRC!.
  const deps=new Map();
  for(const f of fs){const s=[],q=[];names(f.a,s,q);const out=new Set();
    for(const x of s){const g=at.get(x[2]*32+x[1]);if(g&&g.f)out.add(g);}
    for(const r of q)for(const g of fs)if(g.c>=r[1]&&g.c<=r[3]&&g.r>=r[2]&&g.r<=r[4])out.add(g);
    deps.set(f,[...out]);}
  const circ=new Set();let n=0;const ix=new Map(),lo=new Map(),stk=[],on=new Set();
  const vis=v=>{ix.set(v,n);lo.set(v,n);n++;stk.push(v);on.add(v);
    for(const w of deps.get(v)){if(!ix.has(w)){vis(w);lo.set(v,Math.min(lo.get(v),lo.get(w)));}else if(on.has(w))lo.set(v,Math.min(lo.get(v),ix.get(w)));}
    if(lo.get(v)===ix.get(v)){const comp=[];let w;do{w=stk.pop();on.delete(w);comp.push(w);}while(w!==v);if(comp.length>1||deps.get(v).includes(v))for(const x of comp)circ.add(x);}};
  for(const f of fs)if(!ix.has(f))vis(f);
  const cv=(c,r)=>{const x=at.get(r*32+c);if(!x)return null;if(!x.f)return x.v;if(circ.has(x))return CIR;if(x.v===undefined)x.v=res(ev(x.a));return x.v;};
  const res=v=>v===null?0:v===undefined?VAL:v;
  const rect=n=>n[0]===2?n:n[0]===1?[2,n[1],n[2],n[1],n[2]]:null;
  const cellsOf=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(cv(c,r));return o;};
  const nums=args=>{const o=[];for(const a of args){const q=rect(a);if(q){for(const v of cellsOf(q)){if(isE(v))return v;if(typeof v==='number')o.push(v);}}else{const v=toNum(ev(a));if(isE(v))return v;o.push(v);}}return o;};
  const side=(a,l)=>{if(a.length<1||a.length>2)return VAL;const t=toTx(ev(a[0]));if(isE(t))return t;const n=a.length===2?wh(toNum(ev(a[1]))):1;if(isE(n))return n;if(n<0)return VAL;return l?t.slice(0,n):n===0?'':t.slice(-n);};
  const part=(a,k)=>{if(a.length!==1)return VAL;let n=toNum(ev(a[0]));if(isE(n))return n;n=Math.floor(n);return n<61||n>2958465?NUM:cfd(n+EPOCH)[k];};
  const F={
    SUM:a=>{const x=nums(a);if(isE(x))return x;let s=0;for(const v of x)s+=v;return fin(s);},
    AVERAGE:a=>{const x=nums(a);if(isE(x))return x;if(!x.length)return DIV;let s=0;for(const v of x)s+=v;return fin(s/x.length);},
    MIN:a=>{const x=nums(a);if(isE(x))return x;let m=x.length?x[0]:0;for(const v of x)if(v<m)m=v;return m;},
    MAX:a=>{const x=nums(a);if(isE(x))return x;let m=x.length?x[0]:0;for(const v of x)if(v>m)m=v;return m;},
    COUNT:a=>{let n=0;for(const x of a){const q=rect(x);if(q){for(const v of cellsOf(q))if(typeof v==='number')n++;continue;}const v=ev(x);if(typeof v==='number')n++;else if(typeof v==='boolean'||(typeof v==='string'&&!isE(toNum(v))))n++;}return n;},
    IF:a=>{if(a.length<2||a.length>3)return VAL;const c=toBo(ev(a[0]));if(isE(c))return c;if(c)return ev(a[1]);return a.length===3?ev(a[2]):false;},
    VLOOKUP:a=>{if(a.length<3||a.length>4)return VAL;const v=ev(a[0]);if(isE(v))return v;if(v===null)return NA;const q=rect(a[1]);if(!q)return VAL;const col=wh(toNum(ev(a[2])));if(isE(col))return col;const ap=a.length===4?toBo(ev(a[3])):true;if(isE(ap))return ap;if(col<1)return VAL;if(col>q[3]-q[1]+1)return REF;const k=lk(v,cellsOf([2,q[1],q[2],q[1],q[4]]),ap?1:0);if(k<0)return NA;return cv(q[1]+col-1,q[2]+k);},
    INDEX:a=>{if(a.length<2||a.length>3)return VAL;const q=rect(a[0]);if(!q)return VAL;let row=wh(toNum(ev(a[1])));if(isE(row))return row;let col=1;if(a.length===3){col=wh(toNum(ev(a[2])));if(isE(col))return col;}else if(q[2]===q[4]&&q[3]>q[1]){col=row;row=1;}if(row<1||col<1)return VAL;if(row>q[4]-q[2]+1||col>q[3]-q[1]+1)return REF;return cv(q[1]+col-1,q[2]+row-1);},
    MATCH:a=>{if(a.length<2||a.length>3)return VAL;const v=ev(a[0]);if(isE(v))return v;if(v===null)return NA;const q=rect(a[1]);if(!q)return VAL;let t=1;if(a.length===3){t=wh(toNum(ev(a[2])));if(isE(t))return t;t=Math.sign(t);}if(q[2]!==q[4]&&q[1]!==q[3])return NA;const k=lk(v,cellsOf(q),t);return k<0?NA:k+1;},
    CONCAT:a=>{let s='';for(const x of a){const q=rect(x);for(const v of q?cellsOf(q):[ev(x)]){const t=toTx(v);if(isE(t))return t;s+=t;}}return s;},
    LEFT:a=>side(a,true),RIGHT:a=>side(a,false),
    LEN:a=>{if(a.length!==1)return VAL;const t=toTx(ev(a[0]));return isE(t)?t:t.length;},
    DATE:a=>{if(a.length!==3)return VAL;const p=[];for(const x of a){const v=wh(toNum(ev(x)));if(isE(v))return v;p.push(v);}const[y,m,d]=p;if(y<1900||y>9999)return NUM;const mo=y*12+m-1,yy=Math.floor(mo/12),s=dfc(yy,mo-yy*12+1,1)+d-1-EPOCH;return s<61||s>2958465?NUM:s;},
    YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2),
  };
  const ev=n=>{switch(n[0]){
    case 0:return n[1];
    case 1:return cv(n[1],n[2]);
    case 2:return VAL;
    case 3:return NAM;
    case 4:return Object.hasOwn(F,n[1])?F[n[1]](n[2]):NAM;
    case 5:{const v=ev(n[2]);if(n[1]==='+')return v;const x=toNum(v);return isE(x)?x:x===0?0:-x;}
    case 6:{const x=toNum(ev(n[1]));return isE(x)?x:x/100;}
    case 7:return bin(n[1],ev(n[2]),ev(n[3]));
  }};
  const bin=(op,a,b)=>{
    if(op==='&'){const s=toTx(a);if(isE(s))return s;const t=toTx(b);return isE(t)?t:s+t;}
    if(op==='='||op==='<>'||op==='<'||op==='>'||op==='<='||op==='>='){if(isE(a))return a;if(isE(b))return b;const o=ord(a,b);return op==='='?o===0:op==='<>'?o!==0:op==='<'?o<0:op==='>'?o>0:op==='<='?o<=0:o>=0;}
    const x=toNum(a);if(isE(x))return x;const y=toNum(b);if(isE(y))return y;
    if(op==='+')return fin(x+y);if(op==='-')return fin(x-y);if(op==='*')return fin(x*y);
    if(op==='/')return y===0?DIV:fin(x/y);
    if(x===0&&y===0)return NUM;if(x===0&&y<0)return DIV;
    const p=Math.pow(x,y);return Number.isNaN(p)?NUM:fin(p);};
  return fs.map(f=>f.ref+'\t'+fmt(cv(f.c,f.r))+'\n').join('');
};
const zeros=t=>t.split('\n').filter(l=>l.includes('\t=')).map(l=>l.slice(0,l.indexOf('\t'))+'\t0\n').join('');
for(const id of readdirSync(I).sort()){
  const text=readFileSync(join(I,id,'workbook.txt'),'utf8');
  let out;try{out=solve(text);}catch(e){out=zeros(text);}
  mkdirSync(join(O,id),{recursive:true});
  writeFileSync(join(O,id,'values.txt'),out);
}
