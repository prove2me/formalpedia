-- Prove2me | Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq
-- name    : MultiunitProphetEVT_VSeq
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:49:03.647031+00:00
-- url     : https://prove2.me/theorems/e2a3e5a8-fc2f-55b3-8429-ca3db44709ce
-- title:
--   The sequence $v_k$ of Theorem 3.1
-- statement:
--   `IsVSeq γ v`: $v_1=1$ and, for every $k\ge2$, $v_k-v_{k-1}$ is positive and is the unique positive solution $x$ of
--   $$x^{1/\gamma}+v_{k-1}x^{1/\gamma-1}-1=0$$
--   (Theorem 3.1, p. 6). The predicate determines $v_k$ for all $k\ge1$; theorems assert the existence of such a $v$, so existence and uniqueness of the roots is part of each claim.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 3.1, p. 6

import Mathlib

namespace MultiunitProphetEVT

/-!
# The sequence `v_k` of Theorem 3.1

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Theorem 3.1, p. 6 (PDF 6): `v_1 = 1`, and for `k > 1`, `v_k − v_{k−1}` is the
unique positive value of `x` solving `x^{1/γ} + v_{k−1} x^{1/γ−1} − 1 = 0`.

**Formalization Note.** `IsVSeq γ v` says that `v` is that sequence: `v 1 = 1` and for every
`k ≥ 2` the number `v k − v (k−1)` is positive and is the only positive root of the equation
(the `↔` gives both that it is a root and that no other positive `x` is). The predicate
determines `v k` for every `k ≥ 1` by induction; `v 0` is not constrained (the paper never uses
it outside its proof, where it is `0`). Theorems assert `∃ v, IsVSeq γ v ∧ …`, so the existence
and uniqueness of the roots is part of each claim. Powers are real powers of positive numbers.
-/

/-- `v` is the sequence `{v_k}` of Theorem 3.1 for the index `γ`. -/
def IsVSeq (γ : ℝ) (v : ℕ → ℝ) : Prop :=
  v 1 = 1 ∧ ∀ k : ℕ, 2 ≤ k → 0 < v k - v (k - 1) ∧
    ∀ x : ℝ, 0 < x →
      (x ^ (1 / γ) + v (k - 1) * x ^ (1 / γ - 1) - 1 = 0 ↔ x = v k - v (k - 1))

end MultiunitProphetEVT


