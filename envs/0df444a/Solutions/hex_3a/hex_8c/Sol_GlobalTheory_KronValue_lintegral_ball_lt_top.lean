-- Prove2me | solution 1 for GlobalTheory.KronValue.lintegral_ball_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:04:45.70036+00:00
-- url     : https://prove2.me/submissions/0c5f40f3-4d5b-46e9-8b12-1e6e763ae519

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_17.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralLtTopOfCutoff
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.KronValue
namespace GlobalTheory.KronValue
theorem _root_.solution {n : ℕ} {Ω : Set (V n)} (hΩ : IsOpen Ω) {d w g H : V n → ℝ}
    (hd : ContinuousOn d Ω) (hdpos : ∀ z ∈ Ω, 0 < d z)
    (hw : ContinuousOn w Ω) (hwpos : ∀ z ∈ Ω, 0 < w z) {ρ : ℝ} (hρ : 0 < ρ)
    (hB : Metric.closedBall (0 : V n) ρ ⊆ Ω) (hg : ∀ z, 0 ≤ g z)
    (hH : ∀ z ∈ Metric.ball (0 : V n) ρ, H z = g z * w z)
    (hfin : ∫⁻ z, ENNReal.ofReal (H z)
      ∂((volume.restrict Ω).withDensity fun z => ENNReal.ofReal (d z)) < ⊤) :
    ∫⁻ z in Metric.ball (0 : V n) ρ, ENNReal.ofReal (g z) < ⊤ := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (d z)) (volume.restrict Ω) :=
    (hd.aemeasurable hΩ.measurableSet).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hfin
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_closedBall (0 : V n) ρ).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hρ.le⟩ ((hd.mul hw).mono hB)
  set c := d z0 * w z0 with hc
  have hcpos : 0 < c := mul_pos (hdpos _ (hB hz0)) (hwpos _ (hB hz0))
  have hsub : Metric.ball (0 : V n) ρ ⊆ Ω := Metric.ball_subset_closedBall.trans hB
  calc ∫⁻ z in Metric.ball (0 : V n) ρ, ENNReal.ofReal (g z)
      ≤ ∫⁻ z in Metric.ball (0 : V n) ρ, ENNReal.ofReal c⁻¹ *
          ((fun z => ENNReal.ofReal (d z)) * fun z => ENNReal.ofReal (H z)) z := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        have h1 : c ≤ d z * w z := hmin (Metric.ball_subset_closedBall hz)
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (hdpos z (hsub hz)).le, ← ENNReal.ofReal_mul (inv_pos.2 hcpos).le,
          hH z hz]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_inv_mul_iff₀ hcpos]
        nlinarith [mul_le_mul_of_nonneg_right h1 (hg z)]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ z in Metric.ball (0 : V n) ρ,
          ((fun z => ENNReal.ofReal (d z)) * fun z => ENNReal.ofReal (H z)) z :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set hsub).trans_lt hfin)
end GlobalTheory.KronValue
