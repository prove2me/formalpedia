-- Prove2me | solution 1 for rogozinPositiveExitSubprobabilitiesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:38:33.137794+00:00
-- url     : https://prove2.me/submissions/60597f90-6587-4ec0-b990-c560305b5598

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Set Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

private lemma rbPhiZero (q : ℝ) : rogozinPhi q 0 = 0 := by
  simp [rogozinPhi]

/-- The actual overshoot laws have total mass at most one and no nonpositive part
once the one-sided CDFs give absence of an atom at the first passage level. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (p q : ℝ)
    (hmeas : ∀ x : ℝ,
      Measurable (fun w => x + X ((firstUpOfOne X x w).untopD 0) w - 1) ∧
      Measurable (fun w => -(x + X ((firstDownOfZero X x w).untopD 0) w)))
    (hU : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y →
       P {w | let tau := firstUpOfOne X x w
         tau ≠ ⊤ ∧ x + X (tau.untopD 0) w ≤ 1 + y} =
         if x = 1 then 1 else ENNReal.ofReal (rogozinPhi p (y/(1-x))))
    (hD : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
       P {w | let tau := firstDownOfZero X x w
         tau ≠ ⊤ ∧ -(x + X (tau.untopD 0) w) ≤ y} =
         if x = 0 then 1 else ENNReal.ofReal (rogozinPhi q (y/x))) :
    ∀ x : ℝ, 0 < x → x < 1 →
      upperExitOvershootLaw P X x univ ≤ 1 ∧ lowerExitOvershootLaw P X x univ ≤ 1 ∧
      upperExitOvershootLaw P X x (Iic 0) = 0 ∧ lowerExitOvershootLaw P X x (Iic 0) = 0 := by
  intro x hx hx1
  unfold upperExitOvershootLaw lowerExitOvershootLaw
  have hUp : P {w | let tau := firstUpOfOne X x w
      tau ≠ ⊤ ∧ x + X (tau.untopD 0) w ≤ 1 + 0} = 0 := by
    rw [hU x 0 hx1.le (by norm_num), if_neg hx1.ne, zero_div, rbPhiZero, ENNReal.ofReal_zero]
  have hDown : P {w | let tau := firstDownOfZero X x w
      tau ≠ ⊤ ∧ -(x + X (tau.untopD 0) w) ≤ 0} = 0 := by
    rw [hD x 0 hx.le (by norm_num), if_neg hx.ne', zero_div, rbPhiZero, ENNReal.ofReal_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.map_apply (hmeas x).1 MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans (le_of_eq (measure_univ (μ := P)))
  · rw [Measure.map_apply (hmeas x).2 MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans (le_of_eq (measure_univ (μ := P)))
  · rw [Measure.map_apply (hmeas x).1 measurableSet_Iic,
      Measure.restrict_apply ((hmeas x).1 measurableSet_Iic)]
    refine le_antisymm ?_ (zero_le)
    rw [← hUp]; apply measure_mono
    intro w hw
    have hle : x + X ((firstUpOfOne X x w).untopD 0) w - 1 ≤ 0 := hw.1
    exact ⟨ne_top_of_lt hw.2, by linarith⟩
  · rw [Measure.map_apply (hmeas x).2 measurableSet_Iic,
      Measure.restrict_apply ((hmeas x).2 measurableSet_Iic)]
    refine le_antisymm ?_ (zero_le)
    rw [← hDown]; apply measure_mono
    intro w hw
    exact ⟨ne_top_of_lt hw.2, hw.1⟩
