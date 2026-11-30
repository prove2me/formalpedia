-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF.loc_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:25:48.312132+00:00
-- url     : https://prove2.me/submissions/ed15e271-fa4a-4ab3-b152-e9ca77624ba4

import Definitions.hex_a1.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfC
import Definitions.hex_04.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfF
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Set Filter
open scoped ENNReal
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF
theorem _root_.solution {U U' : Set (V n)} (hU : IsOpen U) (hU'o : IsOpen U') {g : V n → ℂ}
    (hU' : ∀ y, y ∈ U' ↔ y ∈ U ∧ g y ≠ 0) {H : V n → ℂ} (hH : ContinuousOn H U')
    {ω : V n → ℝ} (hω : ∀ K ⊆ U, IsCompact K → ∃ c > 0, ∀ y ∈ K ∩ U', c ≤ ω y)
    (hI : ∫⁻ y in U', ENNReal.ofReal (‖H y‖ ^ 2 * ω y) < ⊤) :
    ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ IntegrableOn (fun y => ‖H y‖ ^ 2) (ball z r \ {y | g y = 0}) := by
  intro z hz
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
  have hK : closedBall z (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨c, hc, hcω⟩ := hω _ hK (isCompact_closedBall z (ε / 2))
  refine ⟨ε / 2, by linarith, ball_subset_closedBall.trans hK, ?_⟩
  have hS : ball z (ε / 2) \ {y | g y = 0} = ball z (ε / 2) ∩ U' := by
    ext y
    simp only [mem_diff, mem_inter_iff, mem_setOf_eq, hU']
    constructor
    · rintro ⟨hy, hgy⟩
      exact ⟨hy, hK (ball_subset_closedBall hy), hgy⟩
    · rintro ⟨hy, -, hgy⟩
      exact ⟨hy, hgy⟩
  rw [hS]
  have hSo : IsOpen (ball z (ε / 2) ∩ U') := isOpen_ball.inter hU'o
  have hSU : ball z (ε / 2) ∩ U' ⊆ U' := inter_subset_right
  have hcont : ContinuousOn (fun y => ‖H y‖ ^ 2) (ball z (ε / 2) ∩ U') :=
    ((hH.mono hSU).norm).pow 2
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (‖H y‖ ^ 2))
      (volume.restrict (ball z (ε / 2) ∩ U')) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable hSo.measurableSet
  have hbound : ∫⁻ y in ball z (ε / 2) ∩ U', ENNReal.ofReal (‖H y‖ ^ 2) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top : ENNReal.ofReal c⁻¹ < ⊤) hI))
    calc ∫⁻ y in ball z (ε / 2) ∩ U', ENNReal.ofReal (‖H y‖ ^ 2)
        ≤ ∫⁻ y in ball z (ε / 2) ∩ U', ENNReal.ofReal c⁻¹ * ENNReal.ofReal (‖H y‖ ^ 2 * ω y) := by
          refine setLIntegral_mono' hSo.measurableSet fun y hy => ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcy : c ≤ ω y := hcω y ⟨ball_subset_closedBall hy.1, hy.2⟩
          have h1 : 1 ≤ c⁻¹ * ω y := by
            rw [inv_mul_eq_div, one_le_div hc]
            exact hcy
          nlinarith [mul_nonneg (sq_nonneg ‖H y‖) (sub_nonneg.2 h1)]
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ y in ball z (ε / 2) ∩ U', ENNReal.ofReal (‖H y‖ ^ 2 * ω y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ y in U', ENNReal.ofReal (‖H y‖ ^ 2 * ω y) :=
          by gcongr
  refine (integrable_toReal_of_lintegral_ne_top hmeas hbound).congr (ae_of_all _ fun y => ?_)
  exact ENNReal.toReal_ofReal (sq_nonneg _)
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF
