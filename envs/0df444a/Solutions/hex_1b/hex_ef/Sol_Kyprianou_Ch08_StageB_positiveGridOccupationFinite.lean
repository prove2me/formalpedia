-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveGridOccupationFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:59:58.434979+00:00
-- url     : https://prove2.me/submissions/1e196bc1-e907-4998-bda5-8ffce683a47b

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_60.hex_79.Thm_Kyprianou_Ch08_StageB_normalizedDiscountedPositiveTimeProbabilityV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

/-- Positive exponential discount bounds every killed occupation by one
inverse discount, before any measurability of the killed mark is needed. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0 < q) (R : ℝ≥0 → Ω → Prop) [∀ t w, Decidable (R t w)] :
    (∫⁻ w, ∫⁻ t : ℝ≥0, if R t w then ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
      else 0 ∂positiveTimeLebesgue ∂P) < ⊤ := by
  obtain ⟨ν,hν,hEq⟩ := normalizedDiscountedPositiveTimeProbabilityV1 q hq
  letI : IsProbabilityMeasure ν := hν
  let k (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  let T := ∫⁻ t, k t ∂positiveTimeLebesgue
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have h := hEq (fun _ => 1) measurable_const
  have hT : ENNReal.ofReal q * T = 1 := by
    symm
    simpa [T,k] using h
  have hfin : T < ⊤ := lt_top_iff_ne_top.mpr fun ht => by
    rw [ht, ENNReal.mul_top hq0] at hT
    exact ENNReal.top_ne_one hT
  calc
    _ ≤ ∫⁻ _ : Ω, T ∂P := lintegral_mono fun w => lintegral_mono fun t => by
      change (if R t w then k t else 0) ≤ k t
      split <;> simp
    _ = T := by simp
    _ < ⊤ := hfin
