# L034-rule-conflicts

The `conflicts` compile stage (`src/compiler/rule-conflicts.js`, exporting `checkRuleConflicts(program)`):
every rule conflict OPA v1.23.0 finds is reported, up to its limit of ten (`error limit reached` last),
ordered by location then error text. A rule-tree pass reports, per node, a ground rule with rules under it
(`rule <ref> conflicts with:` and each such rule in ref order, one already listed under a shorter ref
dropped), a function inside a dynamic rule's extent (`p[k] := 1` beside `p.q(x) := x`), single- and
multi-value kinds mixed on one path, arities that differ, a ground single-value rule beside a partial one,
and a set beside an object of sets — those as `conflicting rules <ref> found`, the ref being the node's
last rule's — and several defaults as `multiple default rules <ref> found at <place>, …`. A package pass
reports a package declared exactly where a ground rule stands, an empty package included. A partial object
merges with the documents under it, and differing values of one complete rule, function or object key stay
`eval_conflict_error` at evaluation, including a rule defined twice by `:=`. A zero-arity head (`p() := 2`)
is read as the complete rule OPA reads it as, in either order beside `p := 1` and as a document in a dynamic
extent; no function stands at its path, so a call of it is an undefined function, and the checks the modules
stage's conflict guess stopped run again once the guess is set aside.
