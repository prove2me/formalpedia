-- Prove2me | Definitions.hex_58.hex_0a.Def_Kyprianou_Ch10_SBorelTC
-- name    : Kyprianou_Ch10_SBorelTC
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T01:12:46.826688+00:00
-- url     : https://prove2.me/theorems/580aafaf-ecc4-5ee0-a6bf-40f9bb08afc0
-- title:
--   S-Borel criterion TC''' (two-cluster repair) for cadlag skeletons
-- statement:
--   The repaired two-cluster criterion TC''' for rational skeletons of cadlag functions (Ch10 Build 6, S-Borel leaf). It packages: the compatible metric d on Mass = R>=0-infinity given by d(x,y) = |x/(1+x) - y/(1+y)| with infinity sent to 1; the D-free predicate cadlagSkeleton (a rational sequence extends to a cadlag function); and TC''' = (A) two-clustering with countable separation on every finite rational partition of [0,N] at every scale 1/k, plus (B) rational right-continuity (C3). TC''' is proved equivalent to cadlagSkeleton in the two-cluster spike verdict, and is a countable Boolean combination of open cylinders, hence Borel (Pi^0_4).
-- source:
--   Ch10 Build 6; lamperti-r1r2/r1-spike/two-cluster/VERDICT.md §6

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag

/-!
# S-Borel criterion TC''' (two-cluster repair)

Source: `~/workspace/ch10-branching/lamperti-r1r2/r1-spike/two-cluster/VERDICT.md`
§6. This file holds ONLY definitions (no proofs): the compatible metric on
`Mass = ℝ≥0∞`, the D-free `cadlagSkeleton` predicate (CONVENTIONS.md), and
the repaired criterion TC''' = (C1) two-clustering + (C2) countable
separation + (C3) rational right-continuity.

## Metric choice (BUILD-TIME DECISION, recorded)

Mathlib 0df444a has NO `MetricSpace ℝ≥0∞` instance (grep: only a
`WeakEMetricSpace ℝ≥0∞` instance in `Mathlib/Topology/EMetricSpace/Weak.lean`;
`ENNReal.toReal ⊤ = 0`, so a bare `toReal` formula would misplace `⊤`).
Hence `massDist` is defined EXPLICITLY as
`d x y = |φ x - φ y|` with `φ x = x.toReal / (1 + x.toReal)` for `x ≠ ⊤`
and `φ ⊤ = 1`. This is the compatible metric of VERDICT.md §1.

## TC''' encoding notes

* `k : ℕ` is quantified with `0 < k` (the verdict's `ε = 1/k` needs `k ≥ 1`;
  in Lean `1/0 = 0` in `ℝ`, which would make the criterion vacuously false).
* A finite rational partition of `[0, N]` is encoded as `m : ℕ` and
  `r : ℕ → ℚ≥0` with `r 0 = 0`, `r m = N`, `StrictMonoOn r (Iic m)`;
  piece `j` is `[r j, r (j+1)]` for `j < m`.
* (C2) is stated in the countable no-alternation form of VERDICT.md §6
  (equivalent to the `sup A₁ ≤ inf A₂ ∨ sup A₂ ≤ inf A₁` form).
-/

set_option autoImplicit false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

namespace Kyprianou.Ch10.Draft

/-- Compatible metric on `Mass = ℝ≥0∞`: `φ x = x/(1+x)` with `φ ⊤ = 1`. -/
noncomputable def massDist (x y : Kyprianou.Ch10.Mass) : ℝ :=
  |(if x = ⊤ then (1 : ℝ) else x.toReal / (1 + x.toReal)) -
    (if y = ⊤ then (1 : ℝ) else y.toReal / (1 + y.toReal))|

/-- D-free definition of `S` (CONVENTIONS.md): `a` extends to a cadlag function. -/
def cadlagSkeleton (a : ℚ≥0 → Kyprianou.Ch10.Mass) : Prop :=
  ∃ g : Kyprianou.Ch10.Time → Kyprianou.Ch10.Mass,
    IsCadlag g ∧ ∀ q : ℚ≥0, g q = a q

/-- (C1)+(C2) on one piece `[r j, r (j+1)]` with centres `v₁ v₂`, tolerance `ε`. -/
def twoClusterPiece (a : ℚ≥0 → Kyprianou.Ch10.Mass) (r : ℕ → ℚ≥0) (j : ℕ)
    (v₁ v₂ : ℚ≥0) (ε : ℝ) : Prop :=
  (∀ q : ℚ≥0, r j ≤ q → q ≤ r (j + 1) →
    massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∨
    massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε) ∧
  ((∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) → q < q' →
      ¬ (massDist (a q) (v₁ : Kyprianou.Ch10.Mass) < ε ∧
          massDist (a q) (v₂ : Kyprianou.Ch10.Mass) ≥ ε ∧
          massDist (a q') (v₂ : Kyprianou.Ch10.Mass) < ε ∧
          massDist (a q') (v₁ : Kyprianou.Ch10.Mass) ≥ ε)) ∨
   (∀ q q' : ℚ≥0, r j ≤ q → q ≤ r (j + 1) → r j ≤ q' → q' ≤ r (j + 1) → q < q' →
      ¬ (massDist (a q) (v₂ : Kyprianou.Ch10.Mass) < ε ∧
          massDist (a q) (v₁ : Kyprianou.Ch10.Mass) ≥ ε ∧
          massDist (a q') (v₁ : Kyprianou.Ch10.Mass) < ε ∧
          massDist (a q') (v₂ : Kyprianou.Ch10.Mass) ≥ ε)))

/-- (A) Two-clustering + separation at every scale. -/
def tcA (a : ℚ≥0 → Kyprianou.Ch10.Mass) : Prop :=
  ∀ (N k : ℕ), 0 < k →
    ∃ m : ℕ, ∃ r : ℕ → ℚ≥0,
      r 0 = 0 ∧ r m = (N : ℚ≥0) ∧ StrictMonoOn r (Set.Iic m) ∧
      ∀ j : ℕ, j < m → ∃ v₁ v₂ : ℚ≥0,
        twoClusterPiece a r j v₁ v₂ (1 / (k : ℝ))

/-- (B)/(C3) Rational right-continuity at every rational point. -/
def tcC3 (a : ℚ≥0 → Kyprianou.Ch10.Mass) : Prop :=
  ∀ (q₀ : ℚ≥0) (k : ℕ), 0 < k →
    ∃ δ : ℚ, 0 < δ ∧
      ∀ q : ℚ≥0, q₀ < q → q < q₀ + δ →
        massDist (a q) (a q₀) < 1 / (k : ℝ)

/-- The repaired criterion TC''' = (A) ∧ (B). -/
def tcTriplePrime (a : ℚ≥0 → Kyprianou.Ch10.Mass) : Prop :=
  tcA a ∧ tcC3 a

end Kyprianou.Ch10.Draft


