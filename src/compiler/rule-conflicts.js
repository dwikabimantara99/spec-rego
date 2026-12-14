// L034-rule-conflicts: Rule conflicts at compile time, as OPA v1.23.0's checkRuleConflicts reports them. Two passes
// collect every conflict, up to OPA's limit of ten, and the report is ordered by location, then by error text, the
// limit marker last. The rule-tree pass visits each node holding rules, children in key order: a ground rule with
// rules under it conflicts with each of them (a rule already listed under a shorter ref is not listed again), a
// function under a dynamic rule's extent conflicts with it, single- and multi-value kinds mixed on one path, arities
// that differ, a ground single-value rule beside a partial one and a set beside an object of sets are
// `conflicting rules <ref> found`, and several defaults are their own error naming every default's place. The ref a
// node is named by is its last rule's, in file-name then source order. The package pass then reports a package
// declared exactly where a ground rule stands. A complete rule defined twice by `:=`, and a zero-arity function
// beside a complete rule, are no compile conflict: differing values are the eval_conflict_error of L007-complete.

import { walk } from '../core/ast-walk.js';
import { onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { compare, compareStrings, keyOf } from '../core/value.js';
import { runChecks } from './modules/checks.js';
import {
  isGround, isMulti, isPrefix, locOf, packageLocOf, pathText, refCompare, refText, refsOverlap, ruleSegs, writtenSegs,
} from './rule-conflicts/refs.js';

const LIMIT = 10;

const fileOf = (index) => `module-${index}.rego`;
const byFile = (a, b) => compareStrings(fileOf(a), fileOf(b));
const byFileThenLine = (a, b) => byFile(a.module, b.module) || a.line - b.line;

// Every rule at `node`, defaults included, in the order OPA's rule tree holds them.
const rulesAt = (node) => (node.rules === null ? [] : [...node.rules.rules, ...node.rules.defaults].sort(byFileThenLine));

const childrenInOrder = (node) => [...node.children.values()].sort((a, b) => compare(a.key, b.key));

// The rules under `node` that `keep` accepts, each named by its ref, a rule under an already listed ref dropped and
// a shorter ref replacing the longer ones it prefixes, in ref order.
function extentList(program, node, keep) {
  const listed = [];
  const visit = (child) => {
    for (const rule of rulesAt(child)) {
      if (!keep(rule)) continue;
      const entry = { rule, segs: ruleSegs(program, rule) };
      if (listed.some((e) => isPrefix(e.segs, entry.segs))) continue;
      for (let i = listed.length - 1; i >= 0; i--) {
        if (isPrefix(entry.segs, listed[i].segs)) listed.splice(i, 1);
      }
      listed.push(entry);
    }
    childrenInOrder(child).forEach(visit);
  };
  childrenInOrder(node).forEach(visit);
  return listed.sort((a, b) => refCompare(a.segs, b.segs));
}

const typeError = (loc, message) => ({ code: CODES.type, message, loc });

const extentError = (rules, name, listed) => typeError(locOf(rules[0]),
  `rule ${name} conflicts with:${listed.map((e) => `\n  rule ${refText(e.segs)} at ${fileOf(e.rule.module)}:${e.rule.line}`).join('')}`);

// Whether the rules at one node mix kinds OPA forbids together: single- with multi-value where their refs can meet,
// arities that differ, a ground single-value rule beside a partial one, or a set beside an object of sets.
function kindsConflict(rules, segs) {
  const multi = rules.map(isMulti);
  const mixedKinds = rules.some((rule, i) => rules.some((other, j) => j > i
    && multi[i] !== multi[j] && refsOverlap(segs[i], segs[j])));
  const arities = new Set(rules.map((rule) => rule.args?.length ?? 0));
  const complete = rules.filter((rule, i) => !multi[i] && isGround(segs[i])).length;
  const setAndObject = rules.some((rule, i) => multi[i] && isGround(segs[i]))
    && rules.some((rule, i) => multi[i] && !isGround(segs[i]));
  return mixedKinds || arities.size > 1 || (complete >= 1 && rules.length - complete >= 1) || setAndObject;
}

// The one conflict at `node`, or null: extent first, then the mixed kinds, then several defaults.
function conflictAt(program, node) {
  const rules = rulesAt(node);
  if (rules.length === 0) return null;
  const segs = rules.map((rule) => ruleSegs(program, rule));
  const name = refText(segs[segs.length - 1]);
  if (node.children.size > 0) {
    const ground = segs.some(isGround);
    const listed = extentList(program, node, ground ? () => true : (rule) => rule.kind === 'function');
    if (listed.length > 0) return extentError(rules, name, listed);
    if (ground && segs.some((s) => !isGround(s))) {
      const fns = extentList(program, node, (rule) => rule.kind === 'function');
      if (fns.length > 0) return extentError(rules, name, fns);
    }
  }
  if (kindsConflict(rules, segs)) return typeError(locOf(rules[0]), `conflicting rules ${name} found`);
  const defaults = rules.filter((rule) => rule.default);
  if (defaults.length > 1) {
    const places = defaults.map((rule) => `${fileOf(rule.module)}:${rule.line}`).join(', ');
    return typeError(packageLocOf(defaults[0]), `multiple default rules ${name} found at ${places}`);
  }
  return null;
}

function rulePass(program, add) {
  const visit = (node) => {
    const error = conflictAt(program, node);
    if (error !== null && !add(error)) return;
    childrenInOrder(node).forEach(visit);
  };
  visit(program.tree);
}

// A package declared exactly where a ground rule stands, one error per module of that package and per such rule,
// packages visited in path order, modules in file-name order, rules in source order.
function packagePass(program, add) {
  const byPackage = new Map();
  (program.modules ?? []).forEach((mod, index) => {
    const path = mod.package.path.map((s) => s.value);
    const key = path.join('/');
    if (!byPackage.has(key)) byPackage.set(key, { path, modules: [] });
    byPackage.get(key).modules.push(index);
  });
  const asSegs = (path) => path.map((value) => ({ value }));
  const ordered = [...byPackage.values()].sort((a, b) => refCompare(asSegs(a.path), asSegs(b.path)));
  for (const { modules } of ordered) {
    for (const index of [...modules].sort(byFile)) {
      for (const rule of program.modules[index].rules) {
        const segs = ruleSegs(program, rule);
        if (!isGround(segs) || segs.some((s) => typeof s.value !== 'string')) continue;
        const target = byPackage.get(segs.map((s) => s.value).join('/'));
        if (target === undefined) continue;
        for (const other of target.modules) {
          if (other === index) continue;
          const message = `package ${pathText(target.path.map((value) => ({ value })))}`
            + ` conflicts with rule ${pathText(writtenSegs(rule))} defined at ${fileOf(rule.module)}:${rule.line}`;
          if (!add(typeError(packageLocOf(rule), message))) return;
        }
      }
    }
  }
}

// Every conflict of the program, collected rule pass then package pass up to the limit, then ordered by location and
// error text, the limit marker last when the limit was reached.
function collectConflicts(program) {
  const errors = [];
  const add = (error) => {
    if (errors.length < LIMIT) errors.push(error);
    return errors.length < LIMIT;
  };
  rulePass(program, add);
  if (errors.length < LIMIT) packagePass(program, add);
  const text = (e) => `${e.loc.file}:${e.loc.row}: ${e.code}: ${e.message}`;
  errors.sort((a, b) => (a.loc.file < b.loc.file ? -1 : a.loc.file > b.loc.file ? 1
    : a.loc.row - b.loc.row || (text(a) < text(b) ? -1 : text(a) > text(b) ? 1 : 0)));
  const out = errors.map(({ code, message }) => ({ code, message }));
  if (errors.length >= LIMIT) out.push({ code: CODES.compile, message: 'error limit reached' });
  return out;
}

// OPA reads a zero-arity function head, `p() := 2`, as a complete rule: it stands beside `p := 1` with no compile
// conflict (differing values are the eval conflict), a document in a dynamic extent, and no function at all, so a
// call of it is an undefined function. The parser classifies it `function`; this stage rewrites it to `complete`
// before judging conflicts, and answers the paths so rewritten with no function left at them.
const pathKey = (path) => path.map(keyOf).join('/');

function normalizeRule(rule) {
  let changed = false;
  if (rule.kind === 'function' && (rule.args?.length ?? 0) === 0 && (rule.key === null || rule.key === undefined)) {
    // The kind the same head without `()` would carry: complete on a ground ref, a partial object on a
    // variable last segment, a ref head past an earlier variable segment.
    const path = rule.ref.path;
    const last = path.length - 1;
    if (path.slice(0, last).some((seg) => seg.kind !== 'Scalar')) rule.kind = 'ref';
    else if (last >= 0 && path[last].kind !== 'Scalar') {
      rule.kind = 'object';
      rule.key = path[last];
    } else rule.kind = 'complete';
    rule.args = null;
    changed = true;
  }
  if (rule.else) changed = normalizeRule(rule.else) || changed;
  return changed;
}

function normalizeZeroArity(program) {
  const paths = new Set();
  const visit = (node) => {
    if (node.rules !== null) {
      const all = [...node.rules.rules, ...node.rules.defaults];
      if (all.map(normalizeRule).some(Boolean)) {
        node.rules.kinds = new Set(all.map((rule) => rule.kind));
        if (!node.rules.kinds.has('function')) {
          node.rules.kind = all[0].kind;
          paths.add(pathKey(node.path));
        }
      }
    }
    node.children.forEach(visit);
  };
  visit(program.tree);
  return paths;
}

// A call of a rule this stage rewrote from zero-arity function to complete: OPA's type checker refuses it as an
// undefined function, after the safety and recursion checks, so it is reported here only once those have passed.
function checkNormalizedCalls(program, paths) {
  if (paths.size === 0) return;
  const errors = [];
  const visit = (node) => {
    if (node.kind === 'Call' && node.target?.kind === 'function' && paths.has(pathKey(node.target.path))) {
      errors.push(typeError(null, `undefined function ${refText(node.target.path.map((value) => ({ value })))}`));
    }
  };
  const ordered = (program.modules ?? [])
    .map((mod, index) => ({ mod, name: fileOf(index) }))
    .sort((a, b) => compareStrings(a.name, b.name));
  for (const { mod } of ordered) for (const rule of mod.rules) walk([rule], visit);
  walk(program.query ?? [], visit);
  if (errors.length > 0) throw compileErrors(errors.map(({ code, message }) => ({ code, message })));
}

/** checkRuleConflicts(program): the `conflicts` stage: every conflicting rule set reported, if any. */
export function checkRuleConflicts(program) {
  if (program.tree === null || program.tree === undefined) return;
  const paths = normalizeZeroArity(program);
  const errors = collectConflicts(program);
  if (errors.length > 0) throw compileErrors(errors);
  checkNormalizedCalls(program, paths);
}

defineStage('conflicts', checkRuleConflicts);

// OPA runs checkRuleConflicts before it looks for undefined functions, unsafe variables, recursion or types, which
// the landed `modules` stage already reports in reduced form: when that stage refuses a program for one of those,
// the rule conflicts in it are OPA's errors instead. The modules stage's own conflict guess is only a guess: the
// conflicts found here replace it, and when there are none the guess is set aside and the modules families after it
// (declarations, calls, safety, recursion, kinds, refs) run again on the normalized program, since the guess
// stopped them before they could report.
const LATER = new Set([CODES.type, CODES.unsafeVar, CODES.recursion]);

onStageError((name, error, program) => {
  if (name !== 'modules' || program.tree === null || program.tree === undefined) return false;
  const guess = error?.code === CODES.type && /^conflicting rules .* found$/.test(error.message ?? '');
  if (!guess && !LATER.has(error?.code)) return false;
  const paths = normalizeZeroArity(program);
  const errors = collectConflicts(program);
  if (errors.length > 0) throw compileErrors(errors);
  // A later-family refusal with no zero-arity head rewritten stands as reported; one the rewrite may have caused
  // (a zero-arity rule read as a function reference) is judged again by the same families on the normalized program.
  if (!guess && paths.size === 0) return false;
  const ordered = (program.modules ?? [])
    .map((mod, index) => ({ mod, name: fileOf(index) }))
    .sort((a, b) => compareStrings(a.name, b.name))
    .map(({ mod }) => mod);
  runChecks(ordered, program.tree, program.query);
  checkNormalizedCalls(program, paths);
  return true;
});
