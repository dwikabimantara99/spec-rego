// L034-rule-conflicts: every conflict OPA v1.23.0 reports, in its order with its messages — kinds mixed on one path,
// rules and functions inside another rule's extent, a package where a rule stands, several defaults, arities that
// differ — each against a near twin that compiles, and the evaluation conflicts that stay evaluation errors. The
// cases follow the behaviour of OPA's own conflict suite (dots in rule heads, dynamic extents, package conflicts),
// written here against the public API and checked against the OPA oracle.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (modules, query = 'data', extra = {}) => rego({ modules, query, ...extra });
const value = (text, v) => `[{"expressions":[{"text":${JSON.stringify(text)},"value":${v}}]}]`;
const T = 'rego_type_error: ';

// The whole error list of a program, `code: message` each, in report order.
function errorsOf(modules, query = 'data') {
  try {
    run(modules, query, { input: '{}' });
  } catch (err) {
    return err.errors.map((e) => `${e.code}: ${e.message}`);
  }
  return null;
}

const conflicts = (modules, expected, query) => assert.deepEqual(errorsOf(modules, query), expected);

test('rule kinds mixed on one path are the compile conflict, named by the last rule', () => {
  conflicts(['package test\np := 1\np contains 2'], [`${T}conflicting rules data.test.p found`]);
  conflicts(['package test\np contains 1\np[k] := 2 if { k := "a" }'], [`${T}conflicting rules data.test.p[k] found`]);
  conflicts(['package test\np[k] := 1 if { k := "a" }\np contains 2'], [`${T}conflicting rules data.test.p found`]);
  conflicts(['package test\np := 1\np[k] := 2 if { k := "a" }'], [`${T}conflicting rules data.test.p[k] found`]);
  conflicts(['package test\np := 1\np(x) := x'], [`${T}conflicting rules data.test.p found`]);
  conflicts(['package test\np contains 1\np(x) := x'], [`${T}conflicting rules data.test.p found`]);
  conflicts(['package test\np[k] := 1 if { k := "a" }\np(x) := x'], [`${T}conflicting rules data.test.p found`]);
  conflicts(['package test\ndefault p := 1\np contains 2'], [`${T}conflicting rules data.test.p found`]);
  conflicts(['package test\ndefault p := 1\np[k] contains 2 if { k := "a" }'],
    [`${T}conflicting rules data.test.p[k] found`]);
  conflicts(['package test\np contains 2\np[_] := 1'], [`${T}conflicting rules data.test.p[_] found`]);
  conflicts(['package test\nindex contains 1\nindex[k] contains 2 if { k := "a" }'],
    [`${T}conflicting rules data.test.index[k] found`]);
  conflicts(['package test\np.q.w[x] := 1 if { x := "foo" }\np.q.w contains "bar"'],
    [`${T}conflicting rules data.test.p.q.w found`]);
  conflicts(['package test\nobj[x].y := "foo" if { x := "node" }\nobj[x].y contains "bar" if { x := "node" }'],
    [`${T}conflicting rules data.test.obj[x].y found`]);
  // Near twins: different ground keys after a variable do not overlap, and one kind alone compiles.
  assert.equal(run(['package test\np.q := 1\np.r := 2'], 'data.test.p'), value('data.test.p', '{"q":1,"r":2}'));
  assert.equal(run(['package test\np contains 1\np contains 2'], 'data.test.p'), value('data.test.p', '[1,2]'));
});

test('a rule inside a ground rule extent conflicts, listed per rule in ref order', () => {
  conflicts(['package test\np := 1\np.q := 2'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\np contains 1\np.q.r := 2'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.q.r at module-0.rego:3`]);
  conflicts(['package test\np(x) := x\np.q := 2'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\np := 1\np.q(x) := x'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\ndefault p := {"q": 1}\np.q := 2'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\np.q.r := 1\np.q.r.s := 2\np.q.r.t := 3'], [
    `${T}rule data.test.p.q.r conflicts with:\n  rule data.test.p.q.r.s at module-0.rego:3`
    + '\n  rule data.test.p.q.r.t at module-0.rego:4',
  ]);
  // A rule under an already listed ref is not listed again; the inner node reports its own extent too.
  conflicts(['package test\np := 1\np.z := 1\np.a.q := 1\np.a := 2\np.m contains 1'], [
    `${T}rule data.test.p conflicts with:\n  rule data.test.p.a at module-0.rego:5`
    + '\n  rule data.test.p.m at module-0.rego:6\n  rule data.test.p.z at module-0.rego:3',
    `${T}rule data.test.p.a conflicts with:\n  rule data.test.p.a.q at module-0.rego:4`,
  ]);
  conflicts(['package test\np["a"] := 1\np contains 2'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.a at module-0.rego:2`]);
  conflicts(['package test\np := 1\np[true] := 1\np[null] := 1\np[2] := 1'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p[null] at module-0.rego:4`
    + '\n  rule data.test.p[true] at module-0.rego:3\n  rule data.test.p[2] at module-0.rego:5']);
  // Near twin: a partial object merges with the documents under it.
  assert.equal(run(['package test\np[k] := 1 if { k := "a" }\np.q := 2'], 'data.test.p'),
    value('data.test.p', '{"a":1,"q":2}'));
  // A quote inside a string segment stands as itself, and `p[1]` prefixes `p[1.0].q` in the extent list.
  conflicts(['package test\np["a\\"b"] := 1\np := 2'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p["a"b"] at module-0.rego:2`]);
  conflicts(['package test\np := 1\np[1] := 1\np[1.0].q := 2'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p[1] at module-0.rego:3`]);
  // In the extent list a ground segment orders before a variable one, and neither prefixes the other.
  conflicts(['package test\np := 1\np.q[k] contains 2 if { k := "a" }\np.q[1] := 1'], [
    `${T}rule data.test.p conflicts with:\n  rule data.test.p.q[1] at module-0.rego:4`
    + '\n  rule data.test.p.q[k] at module-0.rego:3',
  ]);
});

test('a function inside a dynamic extent conflicts, a document there does not', () => {
  conflicts(['package test\np[k] := 1 if { k := "a" }\np.q(x) := x'],
    [`${T}rule data.test.p[k] conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\na[x].c := 1 if { x := "one" }\na.b.d(x) := x'],
    [`${T}rule data.test.a[x].c conflicts with:\n  rule data.test.a.b.d at module-0.rego:3`]);
  conflicts(['package test\np[x].q := 1 if { x := "a" }\np.r.s.t(x) := x'],
    [`${T}rule data.test.p[x].q conflicts with:\n  rule data.test.p.r.s.t at module-0.rego:3`]);
  conflicts(['package test\na[x].c := 1 if { x := "one" }', 'package test.a.b\nd(x) := x'],
    [`${T}rule data.test.a[x].c conflicts with:\n  rule data.test.a.b.d at module-1.rego:2`]);
  conflicts(['package test\np[k] contains 1 if { k := "a" }\np.q(x) := x'],
    [`${T}rule data.test.p[k] conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\np[k] := 1 if { k := "a" }\ndefault p.q(x) := 0\np.q(x) := x'],
    [`${T}rule data.test.p[k] conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  // Each function in the extent is listed, one under a listed function is not, documents are not listed.
  conflicts(['package test\np[k] := 1 if { k := "a" }\np.q(x) := x\np.q.r(y) := y\np.a(x) := x\np.b := 1'], [
    `${T}rule data.test.p[k] conflicts with:\n  rule data.test.p.a at module-0.rego:5`
    + '\n  rule data.test.p.q at module-0.rego:3',
    `${T}rule data.test.p.q conflicts with:\n  rule data.test.p.q.r at module-0.rego:4`,
  ]);
  // Near twins: a document in the dynamic extent, and a function beside the rule, compile.
  assert.equal(run(['package test\np[k] := 1 if { k := "a" }\np.q := 2'], 'data.test.p'),
    value('data.test.p', '{"a":1,"q":2}'));
  assert.equal(run(['package test\np[k] := 1 if { k := "a" }\nq(x) := x'], 'data.test.q(2)'),
    value('data.test.q(2)', '2'));
});

test('a package where a ground rule stands conflicts, an empty one too', () => {
  conflicts(['package test\np := 1', 'package test.p\nq := 2'], [
    `${T}package test.p conflicts with rule p defined at module-0.rego:2`,
    `${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-1.rego:2`,
  ]);
  conflicts(['package test\np := 1', 'package test.p'],
    [`${T}package test.p conflicts with rule p defined at module-0.rego:2`]);
  conflicts(['package test\np contains 1', 'package test.p'],
    [`${T}package test.p conflicts with rule p defined at module-0.rego:2`]);
  conflicts(['package test\np.q.r := 1', 'package test.p.q.r'],
    [`${T}package test.p.q.r conflicts with rule p.q.r defined at module-0.rego:2`]);
  conflicts(['package test\np := 1\np := 2', 'package test.p\nq := 1'], [
    `${T}package test.p conflicts with rule p defined at module-0.rego:2`,
    `${T}package test.p conflicts with rule p defined at module-0.rego:3`,
    `${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-1.rego:2`,
  ]);
  // Near twins: a package inside a dynamic extent, and one deeper than the rule with nothing in it, compile.
  assert.equal(run(['package test\np[x] := y if { x := "a"; y := "b" }', 'package test.p\nq := 1'], 'data.test.p'),
    value('data.test.p', '{"a":"b","q":1}'));
  assert.equal(run(['package test\np := 1', 'package test.p.q'], 'data.test.p'), value('data.test.p', '1'));
});

test('several defaults are their own error, naming every default', () => {
  conflicts(['package test\ndefault p := 1\ndefault p := 2\np := 3 if { input.x }'],
    [`${T}multiple default rules data.test.p found at module-0.rego:2, module-0.rego:3`]);
  conflicts(['package test\ndefault f(x) := 0\ndefault f(x) := 1\nf(x) := x if { x > 0 }'],
    [`${T}multiple default rules data.test.f found at module-0.rego:2, module-0.rego:3`]);
  conflicts(['package test\ndefault p := 1', 'package test\ndefault p := 2\np := 3 if { input.x }'],
    [`${T}multiple default rules data.test.p found at module-0.rego:2, module-1.rego:2`]);
  conflicts(['package test\ndefault p.q.r := 3\np.q.r := 1', 'package test.p.q\ndefault r := 4\nr := 2'],
    [`${T}multiple default rules data.test.p.q.r found at module-0.rego:2, module-1.rego:2`]);
  // Extent and arity outrank the defaults at the same node.
  conflicts(['package test\ndefault p := 1\ndefault p := 2\np.q := 3'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-0.rego:4`]);
  conflicts(['package test\ndefault f(x) := 0\ndefault f(x, y) := 0\nf(x) := x'],
    [`${T}conflicting rules data.test.f found`]);
  // The places are in file-name order: module-10 before module-2.
  const eleven = Array.from({ length: 11 }, (_, i) => (i === 2 || i === 10
    ? 'package test\ndefault p := 1' : `package test\nq${i} := 1`));
  conflicts(eleven, [`${T}multiple default rules data.test.p found at module-10.rego:2, module-2.rego:2`]);
  // Near twin: one default behind a definition that gives nothing.
  assert.equal(run(['package test\ndefault p := 1\np := 3 if { input.x }'], 'data.test.p', { input: '{}' }),
    value('data.test.p', '1'));
});

test('function arities that differ are the compile conflict, defaults included', () => {
  conflicts(['package test\nf(x) := x\nf(x, y) := x'], [`${T}conflicting rules data.test.f found`]);
  conflicts(['package test\nf() := 1\nf(x) := x'], [`${T}conflicting rules data.test.f found`]);
  conflicts(['package test\nf(1) if { true }\nf if { true }'], [`${T}conflicting rules data.test.f found`]);
  conflicts(['package test\ndefault f(_) := 100\nf(x, y) := x if { x == y }'],
    [`${T}conflicting rules data.test.f found`]);
  conflicts(['package test\np.q.r := 1', 'package test.p.q\nr(x) := 2'],
    [`${T}conflicting rules data.test.p.q.r found`]);
  assert.equal(run(['package test\nf(x) := x\nf(x) := x'], 'data.test.f(1)'), value('data.test.f(1)', '1'));
});

test('every conflict is reported, ordered by location then text, up to the limit of ten', () => {
  conflicts(['package test\nz := 1\nz contains 2\na := 1\na contains 2'], [
    `${T}conflicting rules data.test.z found`,
    `${T}conflicting rules data.test.a found`,
  ]);
  conflicts(['package test\ndefault d := 1\ndefault d := 2\np := 1\np.q := 2\na := 1\na contains 2'], [
    `${T}multiple default rules data.test.d found at module-0.rego:2, module-0.rego:3`,
    `${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-0.rego:5`,
    `${T}conflicting rules data.test.a found`,
  ]);
  // Two defaults errors share the package location: the error text orders them.
  conflicts(['package test\ndefault b := 1\ndefault b := 2\ndefault a := 1\ndefault a := 2'], [
    `${T}multiple default rules data.test.a found at module-0.rego:4, module-0.rego:5`,
    `${T}multiple default rules data.test.b found at module-0.rego:2, module-0.rego:3`,
  ]);
  const many = (n) => `package test\n${Array.from({ length: n }, (_, i) => `a${i} := 1\na${i} contains 2`).join('\n')}`;
  const ten = Array.from({ length: 10 }, (_, i) => `${T}conflicting rules data.test.a${i} found`);
  conflicts([many(10)], [...ten, 'rego_compile_error: error limit reached']);
  // Key order collects a10 and a11 before a8: the cap drops a8 and a9, location order reports the rest.
  conflicts([many(12)], [...ten.slice(0, 8),
    `${T}conflicting rules data.test.a10 found`, `${T}conflicting rules data.test.a11 found`,
    'rego_compile_error: error limit reached']);
  // Collection walks the rule tree in key order, so a conflict named later in the source can be the one dropped.
  conflicts([`package test\nz := 1\nz contains 2\n${many(10).split('\n').slice(1).join('\n')}`],
    [...ten, 'rego_compile_error: error limit reached']);
});

test('differing values stay evaluation conflicts, not compile conflicts', () => {
  assert.deepEqual(errorsOf(['package test\np := 1\np := 2'], 'data.test.p'),
    ['eval_conflict_error: rule data.test.p produced conflicting values:\n  1 at module-0.rego:2\n  2 at module-0.rego:3']);
  assert.equal(run(['package test\np := 1\np := 1'], 'data.test.p'), value('data.test.p', '1'));
  // A zero-arity function beside a complete rule is one single-value rule, not a kind mix.
  assert.deepEqual(errorsOf(['package test\np := 1\np() := 2'], 'data.test.p'),
    ['eval_conflict_error: rule data.test.p produced conflicting values:\n  1 at module-0.rego:2\n  2 at module-0.rego:3']);
  assert.equal(errorsOf(['package test\ndefault p() := 0\np := 1'], 'true'), null);
  assert.equal(errorsOf(['package test\ndefault p := 0\np() := 1'], 'true'), null);
  assert.deepEqual(errorsOf(['package test\nf(x) := 1\nf(x) := 2'], 'data.test.f(9)'),
    ['eval_conflict_error: function data.test.f produced conflicting values for the same inputs:'
    + '\n  1 at module-0.rego:2\n  2 at module-0.rego:3']);
  assert.equal(run(['package test\np contains 1\np contains 1'], 'data.test.p'), value('data.test.p', '[1]'));
});

test('a zero-arity function head is a complete rule, in either order', () => {
  assert.deepEqual(errorsOf(['package test\np() := 2\np := 1'], 'data.test.p'),
    ['eval_conflict_error: rule data.test.p produced conflicting values:\n  2 at module-0.rego:2\n  1 at module-0.rego:3']);
  assert.equal(run(['package test\np() := 1\np := 1'], 'data.test.p'), value('data.test.p', '1'));
  assert.equal(run(['package test\np() := 2'], 'data.test.p'), value('data.test.p', '2'));
  assert.equal(run(['package test\ndefault p() := 0\np := 1'], 'data.test.p'), value('data.test.p', '1'));
  assert.equal(run(['package test\ndefault p() := 0\np() := 1 if { input.x }'], 'data.test.p', { input: '{}' }),
    value('data.test.p', '0'));
  assert.equal(run(['package test\np.q() := 2'], 'data.test.p'), value('data.test.p', '{"q":2}'));
  // A document in a dynamic extent, where a function of any arity would conflict.
  assert.equal(run(['package test\np[k] := 1 if { k := "a" }\np.q() := 2'], 'data.test.p'),
    value('data.test.p', '{"a":1,"q":2}'));
  // No function stands at the path, so a call of it is an undefined function.
  conflicts(['package test\np() := 2'], [`${T}undefined function data.test.p`], 'data.test.p()');
  conflicts(['package test\np() := 2\nq := p()'], [`${T}undefined function data.test.p`], 'data.test.q');
  conflicts(['package test\np() := 2\nq := p()\nr := p()'],
    [`${T}undefined function data.test.p`, `${T}undefined function data.test.p`]);
});

test('a conflict outranks the later checks the modules stage guesses at', () => {
  conflicts(['package test\np[k] := 1 if { k := "a" }\np.q(x) := x\nr := nosuchfn(1)'],
    [`${T}rule data.test.p[k] conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\np := 1\np.q := 2\nr := data.test.nope'],
    [`${T}rule data.test.p conflicts with:\n  rule data.test.p.q at module-0.rego:3`]);
  conflicts(['package test\np := 1\np contains 2\nq := data.test.q'],
    [`${T}conflicting rules data.test.p found`]);
  // No conflict beside the zero-arity head: the checks the guess stopped report in their turn.
  conflicts(['package test\np := 1\np() := 2\nq := nosuchfn(1)'], [`${T}undefined function nosuchfn`]);
  conflicts(['package test\np() := 2\np := 1\nq := nosuchfn(1)'], [`${T}undefined function nosuchfn`]);
  conflicts(['package test\np := 1\np() := 2\nq := x'], ['rego_unsafe_var_error: var x is unsafe']);
  conflicts(['package test\np := 1\np() := 2\nq := data.test.q'],
    ['rego_recursion_error: rule data.test.q is recursive: data.test.q -> data.test.q']);
  conflicts(['package test\np := 1\np() := 2\nq := count(1, 2, 3)'], [`${T}count: arity mismatch`]);
  // A refusal that is neither the guess nor a later check stands as reported.
  conflicts(['package test\ninput := 1\np := 1\np() := 2'],
    ['rego_compile_error: rules must not shadow input (use a different rule name)']);
});
