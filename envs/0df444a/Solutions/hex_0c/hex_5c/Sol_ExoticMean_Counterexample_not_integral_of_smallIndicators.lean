-- Prove2me | solution 1 for ExoticMean.Counterexample.not_integral_of_smallIndicators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:39.737148+00:00
-- url     : https://prove2.me/submissions/6a8c532e-b498-45c5-b651-a00ab8ff9dc6

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_a7.hex_ee.Thm_ExoticMean_Counterexample_inputIndicator_integral
public import Theorems.hex_e7.hex_81.Thm_ExoticMean_Counterexample_scalar_form_of_representation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
namespace ExoticMean.Counterexample
theorem _root_.solution (S : ScalarSystem)
    (hT : ∀ t, S.T t = ContinuousLinearMap.id ℝ ℝ)
    (hsmall : SmallIndicators S) : ¬ HasIntegralRepresentation S := by
  intro hrepr
  obtain ⟨b, hb⟩ := scalar_form_of_representation S hT hrepr
  let ε : ℝ := 1 / (2 * (|b| + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A, hA, hAC, hμ, hout⟩ := hsmall ε hε
  have hrep := hb 1 (by norm_num) (inputIndicator A hA)
  change S.Φ 1 (inputIndicator A hA) = b * ∫ s in cell, inputIndicator A hA s at hrep
  rw [inputIndicator_integral hA hAC, hout] at hrep
  have habs : (1 : ℝ) = |b| * (volume A).toReal := by
    have h := congrArg abs hrep
    simpa [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using h
  have hscaled := (lt_div_iff₀ (show 0 < 2 * (|b| + 1) by positivity)).mp hμ
  have hμ0 : 0 ≤ (volume A).toReal := ENNReal.toReal_nonneg
  nlinarith
end ExoticMean.Counterexample
