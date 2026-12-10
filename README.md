# A Lean 4 proof of Hardin's empirical recurrence and generating function for OEIS A297917

This repository contains a machine-checked proof, in Lean 4 with Mathlib, of
the empirical recurrence and the empirical generating function recorded in
[OEIS A297917](https://oeis.org/A297917), the number of n X 2 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

**This is a routine transfer-matrix result, not a research result and not
new mathematics.** It is the same row-by-row counting argument that Dev
Ambaram-Barth posted on OEIS on Nov 29 2026 for the sibling entries
[A297809](https://oeis.org/A297809) and [A297972](https://oeis.org/A297972),
and the same framework used for the other sequences in this batch
(A297860, A297909, A296719, A282310, A296946, A296033, A297917, A297953, A297980, A304004).
The value of the formalization is that the formulas in A297917 are still
marked "Empirical" in the entry, and the proof is checked by Lean.

**The entry.** A297917 counts the n X 2 arrays of 0s and 1s in which every cell has exactly 1, 2, 3 or 4 king-move neighbors with the same value as itself, and the upper left cell is 0
(king-move neighbors are the up to 5 cells at Chebyshev distance 1 inside the
array). The entry has offset 1 and starts 1, 4, 17, 61, 216, 793, 2907, 10622, ...

**The formulas proved.**

```text
Hardin (empirical):  a(n) = 3*a(n-1) + a(n-2) + 4*a(n-3) + 4*a(n-4)  for n > 5
Barker (empirical g.f., Feb 19 2018):  x*(1 + x + 4*x^2 + 2*x^3 - 4*x^4) / (1 - 3*x - x^2 - 4*x^3 - 4*x^4)
```

The recurrence is proved for every `n ≥ 6`, the range `n > 5` stated in
the entry. The Lean file also proves that it fails at `n = 5`
(`rec_fails_at_5`: 216 ≠ 220), so the stated range is sharp.

The generating function is
proved as the identity of formal power series over the rationals

```text
x (1 + x + 4x^2 + 2x^3 - 4x^4) / (1 - 3x - x^2 - 4x^3 - 4x^4) = Σ a(n) x^n
```

where the right-hand side is `Σ_{n≥1} a(n) x^n` (the `x^0` coefficient is 0,
because the sequence has offset 1). The Lean statement is `OEIS297917.full_result`
in `Proof.lean`.

**The argument.** Build the array row by row. Whether the cells of a row meet
the rule depends only on the row above it, the row itself, and the row below it.
So the state is the pair (row above, current row), where the row above is absent
for the first row: 5 × 4 = 20 states. Let `W(m, s)` be the number of ways to add
`m` more rows below state `s` so that every row from the current one down is
valid. Then `W(m+1, s)` is a sum of values `W(m, s')` over the successor states,
so any linear relation among the values `W(m+k, s), ..., W(m, s)` that holds for all 20
states at one depth holds for every larger depth. That finite identity,
`W(5, s) = 3 W(4, s) + W(3, s) + 4 W(2, s) + 4 W(1, s)`, is checked by `decide +kernel` (directly, or through explicit tables
of the values). Here the finite identity holds from depth 1 on, not at depth 0, which is why the recurrence starts at `n ≥ 6` rather than `n ≥ 5`. Since the upper left cell is 0, `a(m+1) = W(m, none, 00) + W(m, none, 01)`. The recurrence then follows, and the generating function follows from the recurrence and the initial values `a(1..5) = 1, 4, 17, 61, 216`.

**What this does and does not claim.** I have not found a
published proof of A297917 itself. The same method, with a different local
rule, is already on OEIS for A297809 and A297972 (Dev Ambaram-Barth, Nov 29 2026,
published Dec 6 2026). This proof is the same framework applied to another rule
in the same family, so it should be presented as a routine result following that
precedent, not as new mathematics and not as a first.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4), about 10 GB
of disk for Mathlib, and a network connection for the first Mathlib cache
download.

```bash
lake exe cache get && lake build
```

This version of Lake (`v4.36.0-rc1`) has no `-j` flag. To limit CPU on a
shared machine, run `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. The first
`import` may take a minute; after that the proof itself compiles quickly. A
warning about adding `module` to the start of the file is harmless and can
be ignored.

This project is pinned to Lean `v4.36.0-rc1` (`lean-toolchain`) and to Mathlib
commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (the `v4.36.0-rc1` tag),
recorded in `lakefile.toml` and `lake-manifest.json`.

The kernel should accept the proof with no `sorry`, no `admit`, no
`native_decide`, and no axioms beyond the standard ones:

```text
'OEIS297917.full_result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof files here are byte-for-byte the Auditor-verified files, so no
`#print axioms` line was added to them. To print the axiom list, run:

```bash
lake env lean Proof.lean
cat Proof.lean <(printf '\n#print axioms OEIS297917.full_result\n') | lake env lean --stdin
```

## Layout

- `Statement.lean`: the original reference statement (the definitions and
  the theorem `main`, with its proof left as `sorry`). It is not built by
  `lake`. `Proof.lean` contains the same definitions.
- `Proof.lean`: the proof of `OEIS297917.full_result`, whose statement is the
  theorem `main` in `Statement.lean`. This is the formalization written by Claude
  Code, copied verbatim from the Auditor-verified file. It contains the `HardinNx2` namespace (the row-state counting framework, generic in the local rule)
  and the `OEIS297917` instance.
- `alternatives/codex/FULL_PROOF.lean`: the Codex variant of the same proof
  (same framework and strategy, cosmetic differences), also Auditor-verified.
- `alternatives/grok/FULL_PROOF.lean`: the Grok Build variant of the same proof
  (same framework and strategy, cosmetic differences), also Auditor-verified.

## Credit

The recurrence is by R. H. Hardin (Jan 08 2018). The generating function is by Colin Barker (Feb 19 2018). The
transfer-matrix argument for the sibling sequences A297809 and A297972 is by
Dev Ambaram-Barth (OEIS, Nov 29 2026). This Lean formalization is by Alexander
Sheppert with AI assistance (Claude Code, Codex, Grok Build), machine-checked in Lean 4 +
Mathlib. An Auditor review on December 9, 2026 confirmed that the statement
is faithful to the OEIS entry.

## License

This project is licensed under the Apache License 2.0, the same license as
Mathlib. See `LICENSE`.
