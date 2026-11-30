-- Prove2me | solution 1 for GlobalTheory.norm_le_sqrt_of_lintegral_ball_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:11.926149+00:00
-- url     : https://prove2.me/submissions/cfd73a05-dbd8-4b21-a7a9-5cf58c924915

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
import Definitions.hex_d4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeSqrtWeightNearOrthonormal
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (n : ℕ) (z : V n) {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    (u : V n → ℂ) (hu : DifferentiableOn ℂ u (Metric.ball z R)) {I : ℝ≥0∞} (hI : I < ⊤)
    (h : ∫⁻ w in Metric.ball z R, ENNReal.ofReal (‖u w‖ ^ 2) ≤ ENNReal.ofReal a * I) :
    ‖u z‖ ≤ Real.sqrt (I.toReal / (volume (Metric.ball (0 : V n) R)).toReal) * Real.sqrt a := by
  have hmv := ReciprocityTheory.L2DbarEstimates.C.mv n z R u (fun _ => 1) hu measurable_const
  simp only [mul_one, setLIntegral_const, one_mul] at hmv
  have hint : ∫⁻ w in Metric.ball z R, ENNReal.ofReal (‖u w‖ ^ 2) =
      ∫⁻ w in Metric.ball z R, ‖u w‖ₑ ^ 2 := by
    refine setLIntegral_congr_fun measurableSet_ball fun w _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint] at h
  have hvol : volume (Metric.ball z R) = volume (Metric.ball (0 : V n) R) :=
    Measure.addHaar_ball_center volume z R
  have hpos : 0 < volume (Metric.ball (0 : V n) R) := Metric.measure_ball_pos volume 0 hR
  have hfin : volume (Metric.ball (0 : V n) R) < ⊤ := measure_ball_lt_top
  have hle : ‖u z‖ₑ ^ 2 * volume (Metric.ball (0 : V n) R) ≤ ENNReal.ofReal a * I := by
    rw [← hvol]; exact hmv.trans h
  have hreal : ‖u z‖ ^ 2 * (volume (Metric.ball (0 : V n) R)).toReal ≤ a * I.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
      ENNReal.toReal_ofReal ha] at this
  have hvr : 0 < (volume (Metric.ball (0 : V n) R)).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hsq : ‖u z‖ ^ 2 ≤ I.toReal / (volume (Metric.ball (0 : V n) R)).toReal * a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hvr, mul_comm I.toReal]
    exact hreal
  rw [← Real.sqrt_mul (div_nonneg ENNReal.toReal_nonneg hvr.le), ← Real.sqrt_sq (norm_nonneg (u z))]
  exact Real.sqrt_le_sqrt hsq
end GlobalTheory
