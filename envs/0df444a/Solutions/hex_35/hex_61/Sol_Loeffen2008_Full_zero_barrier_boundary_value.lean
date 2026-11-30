-- Prove2me | solution 1 for Loeffen2008.Full.zero_barrier_boundary_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:34:26.330466+00:00
-- url     : https://prove2.me/submissions/70137446-4fbb-4597-aa7f-ab1c693bf113

import Theorems.hex_a8.hex_d8.Thm_Loeffen2008_Full_zero_barrier_bounded_variation
import Theorems.hex_c5.hex_6b.Thm_AvramDividend_Classical_avram_root29_03_ubv_down_clock_immediate
import Theorems.hex_da.hex_3d.Thm_AvramDividend_Classical_negative_near_zero_of_twoSidedExitDownTime_zero
import Theorems.hex_09.hex_2d.Thm_AvramDividend_Classical_barrierRuinTime_zero_of_near_zero_negative_path
import Theorems.hex_87.hex_b3.Thm_AvramDividend_Classical_zero_reflectedSupValue_of_unbounded_instant_ruin
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation
import Theorems.hex_73.hex_15.Thm_AvramDividend_Classical_barrierValue_zero_of_scale_origin_zero
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    0 ≤ barrierValue W 0 0 ∧
      dividendValue X q 0 (barrierStrategy X 0 0) = ENNReal.ofReal (barrierValue W 0 0) := by 
  by_cases hBV : X.BoundedVariation
  · exact Loeffen2008.Full.zero_barrier_bounded_variation X hX hcomplete q hq W hW hreg hBV
  · have hRuin : ∀ᵐ ω ∂P, barrierRuinTime X 0 ω = 0 := by
      filter_upwards [avram_root29_03_ubv_down_clock_immediate X hBV] with ω hω
      exact barrierRuinTime_zero_of_near_zero_negative_path X ω
        (negative_near_zero_of_twoSidedExitDownTime_zero X ω hω)
    have hW0 := chat04_scale_zero_origin_of_unbounded_variation X hBV q hq W hW
    refine ⟨by rw [barrierValue_zero_of_scale_origin_zero W hW0], ?_⟩
    rw [barrierValue_self_eq_barrierSupValue]
    exact zero_reflectedSupValue_of_unbounded_instant_ruin X q hq W hW hBV hRuin
