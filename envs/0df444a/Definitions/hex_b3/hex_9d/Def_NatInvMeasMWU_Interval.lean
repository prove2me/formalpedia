-- Prove2me | Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
-- name    : NatInvMeasMWU_Interval
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:37.545496+00:00
-- url     : https://prove2.me/theorems/b39d5bf9-3803-5b4a-ab54-4b37965c170d
-- title:
--   Schwarzian derivative, smooth multimodal maps, acims and cycles of intervals
-- statement:
--   For $f:\mathbb R\to\mathbb R$ considered on $[0,1]$ (derivatives taken within $[0,1]$): the Schwarzian derivative $Sf=f'''/f'-\tfrac32(f''/f')^2$; the class of smooth multimodal maps with negative Schwarzian derivative and non-degenerate critical points ($f([0,1])\subseteq[0,1]$, $f$ is $C^\infty$ on $[0,1]$, finitely many critical points, $f''\neq 0$ at each, $Sf<0$ off the critical points); an absolutely continuous invariant probability measure (acim) of $g:[0,1]\to[0,1]$ (invariant Borel probability measure absolutely continuous w.r.t. Lebesgue measure); and "$S$ is a cycle of intervals of $f$": $S=J_0\cup\dots\cup J_{k-1}$ for $k\ge1$ non-degenerate closed intervals $J_i\subseteq[0,1]$ with pairwise disjoint interiors and $f(J_i)\subseteq J_{i+1 \bmod k}$.
-- source:
--   arXiv:2607.21805v1, Section 2, p. 3 (PDF 4); Proposition 4.4, p. 7 (PDF 8); Section 5, p. 10 (PDF 11)

import Mathlib

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff

namespace NatInvMeasMWU

/-- The Schwarzian derivative `Sf = f'''/f' − (3/2)(f''/f')²` of a map of the closed interval
`[0,1]` (arXiv:2607.21805v1, Section 2, p. 3 (PDF 4)). Derivatives are taken within `[0,1]`
(one-sided at the endpoints). It is only evaluated where `f' ≠ 0`. -/
noncomputable def schwarzian (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDerivWithin 3 f unitInterval x / iteratedDerivWithin 1 f unitInterval x -
    (3 / 2) * (iteratedDerivWithin 2 f unitInterval x / iteratedDerivWithin 1 f unitInterval x) ^ 2

/-- A smooth multimodal map `f : [0,1] → [0,1]` with negative Schwarzian derivative and
non-degenerate critical points (Proposition 4.4, p. 7 (PDF 8); Section 2, p. 3 (PDF 4)):
* `f` maps `[0,1]` into itself and is `C^∞` on `[0,1]`;
* it has finitely many critical points (points of `[0,1]` with `f' = 0`), so, being smooth, it is
  piecewise strictly monotone with finitely many turning points (multimodal);
* every critical point is non-degenerate (`f'' ≠ 0` there);
* `Sf < 0` at every point of `[0,1]` that is not a critical point. -/
structure IsSmoothMultimodalNegSchwarzian (f : ℝ → ℝ) : Prop where
  mapsTo : MapsTo f unitInterval unitInterval
  smooth : ContDiffOn ℝ ∞ f unitInterval
  finite_critical : {x ∈ unitInterval | iteratedDerivWithin 1 f unitInterval x = 0}.Finite
  nondegenerate : ∀ x ∈ unitInterval, iteratedDerivWithin 1 f unitInterval x = 0 →
    iteratedDerivWithin 2 f unitInterval x ≠ 0
  neg_schwarzian : ∀ x ∈ unitInterval, iteratedDerivWithin 1 f unitInterval x ≠ 0 →
    schwarzian f x < 0

/-- An absolutely continuous invariant probability measure (acim) of a map `g : [0,1] → [0,1]`
(Sections 2 and 5, pp. 2–3, 10 (PDF 3–4, 11)): a Borel probability measure on `[0,1]` that is
`g`-invariant (`μ(g⁻¹A) = μ(A)` for Borel `A`, Mathlib's `MeasurePreserving`, whose measurability
clause holds for every continuous `g`) and absolutely continuous with respect to Lebesgue measure
on `[0,1]` (`volume` on `unitInterval`). -/
def IsACIP (g : unitInterval → unitInterval) (μ : Measure unitInterval) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving g μ μ ∧ μ ≪ volume

/-- `S` is (the union of) a cycle of intervals of `f` (pp. 10 (PDF 11)): there are `k ≥ 1`
non-degenerate closed intervals `J_i = [l_i, r_i] ⊆ [0,1]`, `i = 0, …, k-1`, with pairwise
disjoint interiors, such that `f(J_i) ⊆ J_{i+1 mod k}` (`finRotate k` is `i ↦ i + 1 mod k`),
and `S = J_0 ∪ … ∪ J_{k-1}`. A cycle of length `k = 1` is allowed. -/
def IsCycleOfIntervals (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ k : ℕ, ∃ l r : Fin k → ℝ, 0 < k ∧
    (∀ i, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1) ∧
    Pairwise (fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) ∧
    (∀ i, MapsTo f (Icc (l i) (r i)) (Icc (l (finRotate k i)) (r (finRotate k i)))) ∧
    S = ⋃ i, Icc (l i) (r i)

end NatInvMeasMWU


