-- Prove2me | solution 1 for GlobalTheory.GoodTop.exists_logCutoff_hyperplanes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:48:27.009515+00:00
-- url     : https://prove2.me/submissions/5e156b41-8a0d-4493-914a-35082161ebf7

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_b5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffBoundedPoincareGradient
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffCoordinateHyperplanesPoincareBoun
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_b3.hex_ad.Thm_GlobalTheory_GoodTop_contDiff_logCutoff
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


section
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
namespace GlobalTheory.GoodTop
open MeasureTheory Filter Topology in
open scoped ContDiff Matrix in
set_option autoImplicit false in
private lemma exists_bound_abs_deriv_smoothTransition_mul_sub_two :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| * |x - 2| ≤ M := by
  have hc : Continuous fun x : ℝ => |deriv Real.smoothTransition x| * |x - 2| :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs.mul
      (continuous_id.sub continuous_const).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have := hM x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (le_max_left _ _)
  · have hd : deriv Real.smoothTransition x = 0 := by
      rcases not_and_or.mp hx with h | h
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
    rw [hd, abs_zero, zero_mul]
    exact le_max_right _ _
open MeasureTheory Filter Topology in
open scoped ContDiff Matrix in
set_option autoImplicit false in
private lemma exists_bound_fderiv_logCutoff_mul_norm_mul_log :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (z c : ℂ),
      ‖fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) z c‖ * (‖z‖ * |Real.log ‖z‖|) ≤ M * ‖c‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_abs_deriv_smoothTransition_mul_sub_two
  refine ⟨M, hM0, fun k z c => ?_⟩
  by_cases h0 : z = 0
  · subst h0
    simp only [norm_zero, zero_mul, mul_zero]
    positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hev : _root_.GlobalTheory.GoodTop.logCutoff k =ᶠ[𝓝 z]
      fun w => Real.smoothTransition (2 + Real.log ‖w‖ / ((k : ℝ) + 1)) := by
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    simp only [_root_.GlobalTheory.GoodTop.logCutoff, if_neg (show w ≠ 0 from hw)]
  set N := fderiv ℝ (fun w : ℂ => ‖w‖) z
  have hn : HasFDerivAt (fun w : ℂ => ‖w‖) N z :=
    ((contDiffAt_norm ℝ (n := 1) h0).differentiableAt one_ne_zero).hasFDerivAt
  have hN : ‖N‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (f := fun w : ℂ => ‖w‖) (x₀ := z)
      (lipschitzWith_one_norm (E := ℂ))
  have hl := (((Real.hasDerivAt_log hz.ne').div_const ((k : ℝ) + 1)).const_add 2)
  have hg := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 + Real.log ‖z‖ / ((k : ℝ) + 1))
  have hs := (hg.hasDerivAt.comp ‖z‖ hl).comp_hasFDerivAt z hn
  have hs' : HasFDerivAt (fun w : ℂ => Real.smoothTransition (2 + Real.log ‖w‖ / ((k : ℝ) + 1)))
      ((deriv Real.smoothTransition (2 + Real.log ‖z‖ / ((k : ℝ) + 1)) *
        (‖z‖⁻¹ / ((k : ℝ) + 1))) • N) z := hs
  rw [hev.fderiv_eq, hs'.fderiv]
  set x := 2 + Real.log ‖z‖ / ((k : ℝ) + 1)
  have hlog : Real.log ‖z‖ = (x - 2) * ((k : ℝ) + 1) := by
    simp only [x]; field_simp; ring
  have hNc : ‖N c‖ ≤ ‖c‖ := (N.le_opNorm c).trans (by simpa using mul_le_mul_of_nonneg_right hN (norm_nonneg c))
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul, Real.norm_eq_abs]
  rw [hlog]
  have e : |deriv Real.smoothTransition x * (‖z‖⁻¹ / ((k : ℝ) + 1)) * N c| *
      (‖z‖ * |(x - 2) * ((k : ℝ) + 1)|) = |deriv Real.smoothTransition x| * |x - 2| * |N c| := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_inv, abs_of_pos hz, abs_of_pos hk]
    field_simp
  rw [e]
  exact mul_le_mul (hM x) (by rw [← Real.norm_eq_abs]; exact hNc) (abs_nonneg _) hM0
open MeasureTheory Filter Topology in
open scoped ContDiff Matrix in
set_option autoImplicit false in
private lemma logCutoff_mem_Icc (k : ℕ) (z : ℂ) :
    0 ≤ _root_.GlobalTheory.GoodTop.logCutoff k z ∧ _root_.GlobalTheory.GoodTop.logCutoff k z ≤ 1 := by
  unfold _root_.GlobalTheory.GoodTop.logCutoff
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
open MeasureTheory Filter Topology in
open scoped ContDiff Matrix in
set_option autoImplicit false in
private lemma logCutoff_eq_zero_of_norm_le_exp_neg_two_mul (k : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (-2 * ((k : ℝ) + 1))) : _root_.GlobalTheory.GoodTop.logCutoff k z = 0 := by
  unfold _root_.GlobalTheory.GoodTop.logCutoff
  split_ifs with h0
  · rfl
  apply Real.smoothTransition.zero_of_nonpos
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog : Real.log ‖z‖ ≤ -2 * ((k : ℝ) + 1) := by
    rw [← Real.log_exp (-2 * ((k : ℝ) + 1))]
    exact Real.log_le_log (norm_pos_iff.mpr h0) hz
  rw [← sub_nonneg, show 0 - (2 + Real.log ‖z‖ / ((k : ℝ) + 1)) =
    (-2 * ((k : ℝ) + 1) - Real.log ‖z‖) / ((k : ℝ) + 1) by field_simp; ring]
  exact div_nonneg (by linarith) hk.le
open MeasureTheory Filter Topology in
open scoped ContDiff Matrix in
set_option autoImplicit false in
private lemma logCutoff_eq_one_of_exp_le_norm (k : ℕ) {z : ℂ}
    (hz : Real.exp (-((k : ℝ) + 1)) ≤ ‖z‖) : _root_.GlobalTheory.GoodTop.logCutoff k z = 1 := by
  have h0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact absurd hz (not_le.mpr (Real.exp_pos _))
  unfold _root_.GlobalTheory.GoodTop.logCutoff
  rw [if_neg h0]
  apply Real.smoothTransition.one_of_one_le
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog : -((k : ℝ) + 1) ≤ Real.log ‖z‖ := by
    rw [← Real.log_exp (-((k : ℝ) + 1))]
    exact Real.log_le_log (Real.exp_pos _) hz
  rw [← sub_nonneg, show 2 + Real.log ‖z‖ / ((k : ℝ) + 1) - 1 =
    (Real.log ‖z‖ + ((k : ℝ) + 1)) / ((k : ℝ) + 1) by field_simp; ring]
  exact div_nonneg (by linarith) hk.le
open MeasureTheory Filter Topology in
open scoped ContDiff Matrix in
set_option autoImplicit false in
private lemma fderiv_prod_logCutoff_coordVec {n : ℕ} (k : ℕ) (S : Finset (Fin n))
    (v : _root_.ReciprocityTheory.L2DbarEstimates.V n) (b : Fin n) (c : ℂ) :
    fderiv ℝ (fun w : _root_.ReciprocityTheory.L2DbarEstimates.V n => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k (w a)) v
        (c • _root_.GlobalTheory.GoodMetric.coordVec b) =
      if b ∈ S then (∏ a ∈ S.erase b, _root_.GlobalTheory.GoodTop.logCutoff k (v a)) *
        fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) (v b) c else 0 := by
  have hψ : ∀ z, HasFDerivAt (_root_.GlobalTheory.GoodTop.logCutoff k) (fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) z) z :=
    fun z => ((_root_.GlobalTheory.GoodTop.contDiff_logCutoff k).differentiable (by simp) z).hasFDerivAt
  have hχ : ContDiff ℝ 1 (fun w : _root_.ReciprocityTheory.L2DbarEstimates.V n => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k (w a)) :=
    contDiff_prod fun a _ =>
      ((_root_.GlobalTheory.GoodTop.contDiff_logCutoff k).of_le (by simp)).comp
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin n) a).contDiff.restrict_scalars ℝ)
  have hline : HasDerivAt (fun t : ℝ => v + t • (c • _root_.GlobalTheory.GoodMetric.coordVec b))
      (c • _root_.GlobalTheory.GoodMetric.coordVec b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c • _root_.GlobalTheory.GoodMetric.coordVec b)).const_add v
  have h1 := ((hχ.differentiable one_ne_zero) v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp)
  have hcoord : ∀ (t : ℝ) (a : Fin n), (v + t • (c • _root_.GlobalTheory.GoodMetric.coordVec b)) a =
      if a = b then v b + (t : ℂ) * c else v a := by
    intro t a
    simp only [_root_.GlobalTheory.GoodMetric.coordVec, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    split_ifs with h
    · subst h; simp [Complex.real_smul]
    · simp
  have hψline : HasDerivAt (fun t : ℝ => _root_.GlobalTheory.GoodTop.logCutoff k (v b + (t : ℂ) * c))
      (fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) (v b) c) 0 := by
    have hl : HasDerivAt (fun t : ℝ => v b + (t : ℂ) * c) c 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).const_add (v b)
    exact (hψ (v b)).comp_hasDerivAt_of_eq 0 hl (by simp)
  split_ifs with hb
  · have h2 : HasDerivAt (fun t : ℝ => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k
        ((v + t • (c • _root_.GlobalTheory.GoodMetric.coordVec b)) a))
        ((∏ a ∈ S.erase b, _root_.GlobalTheory.GoodTop.logCutoff k (v a)) *
          fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) (v b) c) 0 := by
      have e : (fun t : ℝ => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k
          ((v + t • (c • _root_.GlobalTheory.GoodMetric.coordVec b)) a)) =
          fun t : ℝ => (∏ a ∈ S.erase b, _root_.GlobalTheory.GoodTop.logCutoff k (v a)) *
            _root_.GlobalTheory.GoodTop.logCutoff k (v b + (t : ℂ) * c) := by
        funext t
        rw [← Finset.mul_prod_erase S _ hb, mul_comm, hcoord, if_pos rfl]
        congr 1
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [hcoord, if_neg (Finset.ne_of_mem_erase ha)]
      rw [e]
      exact hψline.const_mul _
    exact h1.unique h2
  · have h2 : HasDerivAt (fun t : ℝ => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k
        ((v + t • (c • _root_.GlobalTheory.GoodMetric.coordVec b)) a)) 0 0 := by
      have e : (fun t : ℝ => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k
          ((v + t • (c • _root_.GlobalTheory.GoodMetric.coordVec b)) a)) =
          fun _ => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k (v a) := by
        funext t
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [hcoord, if_neg (fun h : a = b => hb (h ▸ ha))]
      rw [e]
      exact hasDerivAt_const _ _
    exact h1.unique h2
end GlobalTheory.GoodTop
end

set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop
open MeasureTheory Filter Topology
open scoped ContDiff Matrix
set_option autoImplicit false
namespace GlobalTheory.GoodTop
namespace _root_.GlobalTheory.GoodTop
theorem _root_.solution {n : ℕ} (S : Finset (Fin n)) :
    ∃ (C : ℝ) (χ : ℕ → _root_.ReciprocityTheory.L2DbarEstimates.V n → ℝ),
    (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k v, 0 ≤ χ k v ∧ χ k v ≤ 1) ∧
    (∀ k v, (∃ a ∈ S, v a = 0) → χ k =ᶠ[𝓝 v] fun _ => 0) ∧
    (∀ v : _root_.ReciprocityTheory.L2DbarEstimates.V n, (∀ a ∈ S, v a ≠ 0) → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 v] fun _ => 1) ∧
    ∀ k v b, ‖_root_.GlobalTheory.dbar (fun x => (χ k x : ℂ)) v (_root_.GlobalTheory.GoodMetric.coordVec b)‖ *
      _root_.GlobalTheory.GoodMetric.poinWt S v b ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_logCutoff_mul_norm_mul_log
  have hproj : ∀ a : Fin n, ContDiff ℝ ∞ fun w : _root_.ReciprocityTheory.L2DbarEstimates.V n => w a := fun a =>
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin n) a).contDiff.restrict_scalars ℝ
  have hcont : ∀ a : Fin n, Continuous fun w : _root_.ReciprocityTheory.L2DbarEstimates.V n => w a := fun a => (hproj a).continuous
  refine ⟨M, fun k v => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k (v a), fun k => ?_, fun k v => ?_,
    fun k v hv => ?_, fun v hv => ?_, fun k v b => ?_⟩
  · exact contDiff_prod fun a _ => (_root_.GlobalTheory.GoodTop.contDiff_logCutoff k).comp (hproj a)
  · exact ⟨Finset.prod_nonneg fun a _ => (logCutoff_mem_Icc k _).1,
      Finset.prod_le_one (fun a _ => (logCutoff_mem_Icc k _).1)
        (fun a _ => (logCutoff_mem_Icc k _).2)⟩
  · obtain ⟨a, ha, h0⟩ := hv
    have hopen : IsOpen {w : _root_.ReciprocityTheory.L2DbarEstimates.V n | ‖w a‖ < Real.exp (-2 * ((k : ℝ) + 1))} :=
      isOpen_lt (hcont a).norm continuous_const
    filter_upwards [hopen.mem_nhds (by simp [h0, Real.exp_pos])] with w hw
    exact Finset.prod_eq_zero ha (logCutoff_eq_zero_of_norm_le_exp_neg_two_mul k (le_of_lt hw))
  · have hone : ∀ a ∈ S, ∀ᶠ k : ℕ in atTop, ∀ᶠ w in 𝓝 v, _root_.GlobalTheory.GoodTop.logCutoff k (w a) = 1 := by
      intro a ha
      have hr : 0 < ‖v a‖ / 2 := by have := norm_pos_iff.mpr (hv a ha); positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log (‖v a‖ / 2))
      have hopen : IsOpen {w : _root_.ReciprocityTheory.L2DbarEstimates.V n | ‖v a‖ / 2 < ‖w a‖} :=
        isOpen_lt continuous_const (hcont a).norm
      have hvm : v ∈ {w : _root_.ReciprocityTheory.L2DbarEstimates.V n | ‖v a‖ / 2 < ‖w a‖} := by
        have := norm_pos_iff.mpr (hv a ha)
        show ‖v a‖ / 2 < ‖v a‖
        linarith
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      filter_upwards [hopen.mem_nhds hvm] with w hw
      apply logCutoff_eq_one_of_exp_le_norm
      refine le_trans ?_ hw.le
      rw [← Real.exp_log hr]
      apply Real.exp_le_exp.mpr
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    filter_upwards [(Filter.eventually_all_finset S).2 hone] with k hk
    filter_upwards [(Filter.eventually_all_finset S).2 hk] with w hw
    exact Finset.prod_eq_one hw
  · set χk := fun w : _root_.ReciprocityTheory.L2DbarEstimates.V n => ∏ a ∈ S, _root_.GlobalTheory.GoodTop.logCutoff k (w a) with hχk
    have hd : DifferentiableAt ℝ χk v :=
      ((contDiff_prod fun a _ => (_root_.GlobalTheory.GoodTop.contDiff_logCutoff k).comp (hproj a)).differentiable
        (by simp)) v
    have hF : ∀ w, fderiv ℝ (fun x => (χk x : ℂ)) v w = ((fderiv ℝ χk v w : ℝ) : ℂ) := by
      intro w
      have hc := Complex.ofRealCLM.hasFDerivAt.comp v hd.hasFDerivAt
      rw [show (fun x => (χk x : ℂ)) = Complex.ofRealCLM ∘ χk from rfl, hc.fderiv]
      rfl
    rw [_root_.GlobalTheory.dbar_apply, hF, hF]
    have h1 := fderiv_prod_logCutoff_coordVec k S v b 1
    have hI := fderiv_prod_logCutoff_coordVec k S v b Complex.I
    rw [one_smul] at h1
    rw [h1, hI]
    unfold _root_.GlobalTheory.GoodMetric.poinWt
    split_ifs with hb
    · set P := ∏ a ∈ S.erase b, _root_.GlobalTheory.GoodTop.logCutoff k (v a)
      have hP : |P| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => (logCutoff_mem_Icc k _).1)]
        exact Finset.prod_le_one (fun a _ => (logCutoff_mem_Icc k _).1)
          (fun a _ => (logCutoff_mem_Icc k _).2)
      have hw : 0 ≤ ‖v b‖ * |Real.log ‖v b‖| := by positivity
      have b1 := hM k (v b) 1
      have bI := hM k (v b) Complex.I
      rw [norm_one, mul_one] at b1
      rw [Complex.norm_I, mul_one] at bI
      rw [Real.norm_eq_abs] at b1 bI
      calc ‖(1 / 2 : ℂ) • (((P * fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) (v b) 1 : ℝ) : ℂ) +
            Complex.I • ((P * fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) (v b) Complex.I : ℝ) : ℂ))‖ *
            (‖v b‖ * |Real.log ‖v b‖|)
          ≤ (1 / 2) * (|fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) (v b) 1| +
              |fderiv ℝ (_root_.GlobalTheory.GoodTop.logCutoff k) (v b) Complex.I|) * (‖v b‖ * |Real.log ‖v b‖|) := by
            refine mul_le_mul_of_nonneg_right ?_ hw
            rw [norm_smul, norm_div, norm_one, Complex.norm_two]
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by norm_num)
            rw [norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
            exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hP)
              (mul_le_of_le_one_left (abs_nonneg _) hP)
        _ ≤ M := by nlinarith
    · simpa using hM0
end _root_.GlobalTheory.GoodTop
end GlobalTheory.GoodTop
