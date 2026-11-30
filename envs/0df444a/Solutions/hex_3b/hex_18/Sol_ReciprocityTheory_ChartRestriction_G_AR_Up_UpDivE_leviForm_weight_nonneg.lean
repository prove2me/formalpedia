-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE.leviForm_weight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:37.158042+00:00
-- url     : https://prove2.me/submissions/9aae79c1-fa06-467c-9915-9e8b0a90feb2

import Definitions.hex_37.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfD
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_3d.hex_df.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfE
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_fc.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfE
import Theorems.hex_9c.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivE_logSw_cdAt
import Theorems.hex_6b.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivE_levi_logSw_nonneg
import Theorems.hex_49.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_levi_rhF_nonneg
import Theorems.hex_0d.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_contDiffAt
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_ee.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_logDens_contDiffAt
import Theorems.hex_bf.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_rhF_contDiffAt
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_99.hex_d2.Thm_ReciprocityTheory_L2DbarEstimates_H_leviV_ofReal_sum
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ea.hex_75.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviV_const_mul
import Theorems.hex_3b.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_leviV_ofReal_sum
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE
open NumberField Complex Topology Filter ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates UpDivD
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (x0 : Frame X.Ψ r) (bb : ℝ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE
theorem _root_.solution {m : ℝ} (hbm : bb ≤ m) (ho : IsOrth X x0)
    (hmar : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      m * leviRh X x0 z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ)
    {z : V (nd X)} (hz : z ∈ OmF X x0) (ξ : Fin (nd X) → ℂ) :
    0 ≤ (leviV (nd X) (fun w => ((ph0 X Xa x0 bb w : ℝ) : ℂ)) z ξ).re := by
  have hA := (IW.phla_cpt_cdAt X x0 hz Xa.Fp).of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)
  have hB := (OntoB.logDens_contDiffAt hz).of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)
  have hC := (logSw_cdAt X Xa x0 hz).of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)
  have hD := (OntoB.rhF_contDiffAt hz).of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)
  set u : Fin 4 → V (nd X) → ℝ := ![fun w => phla X Xa.Fp (cpt X x0 w),
    fun w => -1 * Real.log (densF X x0 w) + 0, fun w => 1 / 2 * Real.log (Sw X Xa x0 w) + 0,
    fun w => -bb * rhF X x0 w + 0] with hu
  have hu0 : u 0 = fun w => phla X Xa.Fp (cpt X x0 w) := rfl
  have hu1 : u 1 = fun w => -1 * Real.log (densF X x0 w) + 0 := rfl
  have hu2 : u 2 = fun w => 1 / 2 * Real.log (Sw X Xa x0 w) + 0 := rfl
  have hu3 : u 3 = fun w => -bb * rhF X x0 w + 0 := rfl
  have hcu : ∀ i, ContDiffAt ℝ 2 (u i) z := by
    intro i; fin_cases i
    · show ContDiffAt ℝ 2 (u 0) z; rw [hu0]; exact hA
    · show ContDiffAt ℝ 2 (u 1) z; rw [hu1]; exact (contDiffAt_const.mul hB).add contDiffAt_const
    · show ContDiffAt ℝ 2 (u 2) z; rw [hu2]; exact (contDiffAt_const.mul hC).add contDiffAt_const
    · show ContDiffAt ℝ 2 (u 3) z; rw [hu3]; exact (contDiffAt_const.mul hD).add contDiffAt_const
  have he : (fun w => ((ph0 X Xa x0 bb w : ℝ) : ℂ)) = fun w => ((∑ i, u i w : ℝ) : ℂ) := by
    funext w
    rw [Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    unfold ph0
    push_cast; ring
  rw [he, leviV_ofReal_sum hcu, Complex.re_sum, Fin.sum_univ_four]
  have e1 := Y.leviV_const_mul (f := fun w => Real.log (densF X x0 w)) hB (-1) 0 ξ
  have e2 := Y.leviV_const_mul (f := fun w => Real.log (Sw X Xa x0 w)) hC (1 / 2) 0 ξ
  have e3 := Y.leviV_const_mul (f := fun w => rhF X x0 w) hD (-bb) 0 ξ
  rw [hu0, hu1, hu2, hu3, e1, e2, e3]
  have hm := hmar z hz ξ
  have hrh := ExF.levi_rhF_nonneg X x0 ho hz ξ
  have hlw := levi_logSw_nonneg X Xa x0 hz ξ
  unfold leviO leviM leviDens leviRh at hm
  simp only [Complex.re_ofReal_mul] at *
  have : (m - bb) * (leviV (nd X) (fun y => ((rhF X x0 y : ℝ) : ℂ)) z ξ).re ≥ 0 :=
    mul_nonneg (by linarith) hrh
  nlinarith
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE
