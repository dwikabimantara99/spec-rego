// L034-rule-conflicts: the ref of a rule as OPA v1.23.0's conflict check reads it — the full data ref (package, head
// name, head segments), its text, whether it is ground, and how two refs order, prefix and overlap. A segment is a
// ground scalar value, a variable, or a rewritten local (a head segment that is neither, `p[1 + 1]`, which OPA
// rewrites to a generated variable before it checks conflicts).

import { KEYWORDS } from '../../core/syntax.js';
import { quote, textOf } from '../../core/text.js';
import { compare } from '../../core/value.js';

const IDENT_SEG = /^[a-zA-Z_][a-zA-Z0-9_]*$/;
const KEYWORD_SET = new Set(KEYWORDS);

function segOf(term) {
  if (term.kind === 'Scalar') return { value: term.value };
  if (term.kind === 'Var') return { name: /^_\$\d+$/.test(term.name) ? '_' : term.name };
  return { name: '__local0__' };
}

/** The segments of `rule`'s full ref under `program`: package, head name, then the head's own segments. */
export function ruleSegs(program, rule) {
  const pkg = program.modules?.[rule.module]?.package.path.map((s) => s.value) ?? [];
  return [...pkg.map((value) => ({ value })), { value: rule.ref.head.name }, ...rule.ref.path.map(segOf)];
}

/** The segments of `rule`'s ref as written in its module: head name, then the head's own segments. */
export const writtenSegs = (rule) => [{ value: rule.ref.head.name }, ...rule.ref.path.map(segOf)];

const isGroundSeg = (seg) => 'value' in seg;

/** Whether every segment of `segs` is a ground scalar: a ref with a variable segment is dynamic. */
export const isGround = (segs) => segs.every(isGroundSeg);

// A string segment as OPA's ref text writes it: Go-quoted, except that a double quote inside stands as itself.
const stringSegText = (s) => `"${[...s].map((ch) => (ch === '"' ? ch : quote(ch).slice(1, -1))).join('')}"`;

function segText(seg) {
  if (!isGroundSeg(seg)) return `[${seg.name}]`;
  const v = seg.value;
  if (typeof v === 'string' && IDENT_SEG.test(v) && !KEYWORD_SET.has(v)) return `.${v}`;
  return `[${typeof v === 'string' ? stringSegText(v) : textOf(v)}]`;
}

/** The text of the full ref `segs`: `data.test.p[k]`, `data.test.p["a b"].q`. */
export const refText = (segs) => `data${segs.map(segText).join('')}`;

/** The text of a package path or a written rule ref: the first segment bare, the rest as in a ref. */
export function pathText(segs) {
  const [first, ...rest] = segs;
  return `${typeof first.value === 'string' ? first.value : textOf(first.value)}${rest.map(segText).join('')}`;
}

/** Where `rule` stands: its file (`module-<i>.rego`) and line, the order conflicts are reported in. */
export const locOf = (rule) => ({ file: `module-${rule.module}.rego`, row: rule.line });

/** The package location of `rule`'s module, where OPA pins the default and package errors: before every rule. */
export const packageLocOf = (rule) => ({ file: `module-${rule.module}.rego`, row: 1 });

const segCompare = (a, b) => {
  if (isGroundSeg(a) && isGroundSeg(b)) return compare(a.value, b.value);
  if (isGroundSeg(a) !== isGroundSeg(b)) return isGroundSeg(a) ? -1 : 1;
  return 0;
};

/** OPA's ref order for the extent list: segment by segment, a variable segment after every ground one. */
export function refCompare(a, b) {
  for (let i = 0; i < Math.min(a.length, b.length); i++) {
    const cmp = segCompare(a[i], b[i]);
    if (cmp !== 0) return cmp;
  }
  return Math.sign(a.length - b.length);
}

const segEqual = (a, b) => (isGroundSeg(a) && isGroundSeg(b)
  ? compare(a.value, b.value) === 0
  : !isGroundSeg(a) && !isGroundSeg(b) && a.name === b.name);

/** Whether ref `a` is a prefix of ref `b`, segment values equal (`p[1]` prefixes `p[1.0].q`). */
export const isPrefix = (a, b) => a.length <= b.length && a.every((seg, i) => segEqual(seg, b[i]));

/** Whether refs `a` and `b` can name one document: no position holds two different ground segments. */
export const refsOverlap = (a, b) => a.every((seg, i) => i >= b.length
  || !isGroundSeg(seg) || !isGroundSeg(b[i]) || compare(seg.value, b[i].value) === 0);

/** Whether `rule` is multi-value in OPA's sense (a set, or a contains ref head); the rest are single-value. */
export const isMulti = (rule) => rule.kind === 'set' || (rule.kind === 'ref' && rule.key !== null && rule.key !== undefined);
