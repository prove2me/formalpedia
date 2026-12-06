-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.gatedProductRemoveRestrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:52:57.939464+00:00
-- url     : https://prove2.me/submissions/6acf0d6a-a2ea-4388-9928-27abf15af35c

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A nonnegative test integrated on finite stops with strict residual
survival is the same test integrated on the original product with its
actual extended-time survival indicator. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (M : Measure (WithTop ℝ≥0)) [SFinite M]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (G : Ω × WithTop ℝ≥0 → ℝ≥0∞) :
    let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
    let P' := P.restrict {ω | τ ω ≠ ⊤}
    let B := {p : Ω × WithTop ℝ≥0 | (T p.1 : WithTop ℝ≥0) < p.2}
    let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
    (∫⁻ p, B.indicator G p ∂(P'.prod M)) =
      ∫⁻ p, C.indicator G p ∂(P.prod M) := by
  intro T P' B C
  let D := {ω | τ ω ≠ ⊤}
  have hD : MeasurableSet D := ((measurableSet_singleton _).preimage hτ).compl
  change (∫⁻ p, B.indicator G p ∂((P.restrict D).prod M)) = _
  rw [Measure.restrict_prod_eq_prod_univ, ← lintegral_indicator (hD.prod MeasurableSet.univ)]
  apply lintegral_congr
  intro p
  rcases p with ⟨ω,r⟩
  by_cases h : τ ω = ⊤
  · simp [Set.indicator, D, C, h]
  · have hT : (T ω : WithTop ℝ≥0) = τ ω := by
      dsimp only [T]
      lift τ ω to ℝ≥0 using h with t
      rw [WithTop.untopD_coe]
    simp only [Set.indicator, D, C, B, Set.mem_prod, mem_univ, and_true, mem_setOf_eq, h, not_false_eq_true, if_true]
    rw [hT, if_pos h]
