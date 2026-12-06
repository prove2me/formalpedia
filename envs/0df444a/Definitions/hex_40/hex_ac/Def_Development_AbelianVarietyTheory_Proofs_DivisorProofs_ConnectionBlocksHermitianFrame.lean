-- Prove2me | Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionBlocksHermitianFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionBlocksHermitianFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:54:14.788673+00:00
-- url     : https://prove2.me/theorems/40ac8c4a-2ae2-54ec-b261-298e615c80f3
-- title:
--   Connection Blocks Hermitian Frame
-- statement:
--   Definitions and structural lemmas for Connection Blocks Hermitian Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionBlocksHermitianFrame.lean

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_cb.hex_e3.Thm_GlobalTheory_HermFrame_IsHermFrame_eventually_herm
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_44.hex_77.Thm_GlobalTheory_HermFrame_MContDiffAt_conjTranspose
import Theorems.hex_8d.hex_e7.Thm_GlobalTheory_HermFrame_extForm_eq_neg_secondFormAdj
import Theorems.hex_f4.hex_12.Thm_GlobalTheory_HermFrame_isHermitian_quotGram
import Theorems.hex_2a.hex_7e.Thm_GlobalTheory_HermFrame_isUnit_det_quotGram
import Theorems.hex_61.hex_8e.Thm_GlobalTheory_HermFrame_mdel_conjTranspose
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_HermFrame_mdel_mul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_HermFrame_mdel_transpose
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_16.hex_40.Thm_GlobalTheory_HermFrame_orthLift_transpose_mul
import Theorems.hex_3b.hex_8d.Thm_GlobalTheory_HermFrame_orthProj_mul_incl
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_HermFrame_orthProj_mul_orthLift
import Theorems.hex_ad.hex_4c.Thm_GlobalTheory_HermFrame_quotMap_mul_incl
import Theorems.hex_16.hex_02.Thm_GlobalTheory_HermFrame_quotMap_mul_orthLift
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_63.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_covDel
import Theorems.hex_46.hex_1f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_mulVec
import Theorems.hex_86.hex_c9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_secDbar
import Theorems.hex_7c.hex_9d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_mContDiffAt_orthLift
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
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
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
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
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_00.hex_09.Thm_GlobalTheory_Vert_VertDiv_cls_add
import Theorems.hex_ce.hex_95.Thm_GlobalTheory_Vert_VertDiv_cls_const
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_Vert_VertDiv_cls_neg
import Theorems.hex_61.hex_8c.Thm_GlobalTheory_Vert_VertDiv_cls_ofEff
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_Vert_VertDiv_vCls_cls
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_Vert_smallPicEquiv_smallCls
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_32.hex_ae.Thm_GlobalTheory_dbar_add
import Theorems.hex_e7.hex_13.Thm_GlobalTheory_dbar_mul
import Theorems.hex_48.hex_8c.Thm_GlobalTheory_dbar_sum
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_del_sum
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
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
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
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_add
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_const
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_neg
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_ofEff
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_zero
attribute [local simp] GlobalTheory.Vert.VertDiv.vCls_cls
attribute [local simp] GlobalTheory.Vert.firstChernPic_class
attribute [local simp] GlobalTheory.Vert.smallPicEquiv_smallCls
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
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
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
namespace GlobalTheory.SubQuotConn
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
variable {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
section Leibniz
variable {p k : Type*} [Fintype k] {M : V → Matrix p k ℂ} {v : V → k → ℂ} {z : V}
omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in

theorem diff_mulVec (hM : MContDiffAt 1 M z) (hv : ∀ a, DifferentiableAt ℝ (fun x => v x a) z)
    (a : p) : DifferentiableAt ℝ (fun x => (M x *ᵥ v x) a) z := by
  simp only [mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun b _ => (hM.diff a b).fun_mul (hv b)
theorem del_mulVec (hM : MContDiffAt 1 M z) (hv : ∀ a, DifferentiableAt ℝ (fun x => v x a) z)
    (ξ : V) (a : p) : del (fun x => (M x *ᵥ v x) a) z ξ =
      (M z *ᵥ (fun b => del (fun x => v x b) z ξ) + mdel M z ξ *ᵥ v z) a := by
  simp only [mulVec, dotProduct, Pi.add_apply]
  rw [del_sum fun b _ => (hM.diff a b).fun_mul (hv b), ContinuousLinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [del_mul (hM.diff a b) (hv b), mdel_apply]
theorem dbar_mulVec (hM : MContDiffAt 1 M z) (hv : ∀ a, DifferentiableAt ℝ (fun x => v x a) z)
    (η : V) (a : p) : dbar (fun x => (M x *ᵥ v x) a) z η =
      (M z *ᵥ (fun b => dbar (fun x => v x b) z η) + mdbar M z η *ᵥ v z) a := by
  simp only [mulVec, dotProduct, Pi.add_apply]
  rw [dbar_sum fun b _ => (hM.diff a b).fun_mul (hv b), ContinuousLinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [dbar_mul (hM.diff a b) (hv b), mdbar_apply]
end Leibniz
section Blocks
variable {H : Matrix (m ⊕ l) (m ⊕ l) ℂ}
theorem incl_transpose_mul_mul (M : Matrix (m ⊕ l) (m ⊕ l) ℂ) :
    (incl m l)ᵀ * M * incl m l = M.toBlocks₁₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [incl, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem orthProj_transpose_mul (hs : IsUnit (subGram H).det) :
    (orthProj H)ᵀ * subGram H = H * incl m l := by
  conv_rhs => rw [← fromBlocks_toBlocks H]
  rw [orthProj, incl, transpose_fromCols, fromRows_mul, fromBlocks_mul_fromRows]
  congr 1
  · simp [subGram]
  · rw [orthCoeff, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_transpose,
      subGram, Matrix.mul_assoc, nonsing_inv_mul H.toBlocks₁₁ hs]
    simp
theorem mul_orthLift_conj (hh : H.IsHermitian) (hs : IsUnit (subGram H).det) :
    H * (orthLift H)ᴴᵀ = fromRows 0 (quotGram H) := by
  have := congrArg conjTranspose (orthLift_transpose_mul hs)
  rw [conjTranspose_mul, hh.eq] at this
  rw [show (orthLift H)ᴴᵀ = (orthLift H)ᵀᴴ from rfl, this]
  ext (a | a) b <;> simp [(isHermitian_quotGram hh).apply]
end Blocks
section Frame
variable {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V}
theorem mdel_orthLift (ξ : V) :
    mdel (fun x => orthLift (H x)) z ξ = fromRows (-mdel (fun x => orthCoeff (H x)) z ξ) 0 := by
  ext (a | a) b <;> simp [orthLift, del_neg]
theorem mdbar_orthLift (η : V) :
    mdbar (fun x => orthLift (H x)) z η = fromRows (-mdbar (fun x => orthCoeff (H x)) z η) 0 := by
  ext (a | a) b <;> simp [orthLift, dbar_neg]
theorem quotMap_mul_mdel_orthLift (ξ : V) :
    quotMap m l * mdel (fun x => orthLift (H x)) z ξ = 0 := by
  rw [mdel_orthLift]; simp [quotMap, fromCols_mul_fromRows]
theorem quotMap_mul_mdbar_orthLift (η : V) :
    quotMap m l * mdbar (fun x => orthLift (H x)) z η = 0 := by
  rw [mdbar_orthLift]; simp [quotMap, fromCols_mul_fromRows]
variable (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U)
include h hs hz
theorem conn_gramS (ξ : V) : conn (gramS H) z ξ = orthProj (H z) * conn H z ξ * incl m l := by
  refine (eq_conn_of_compatible (H := gramS H) (hs z hz) ?_).symm
  have e : mdel (gramS H) z ξ = (mdel H z ξ).toBlocks₁₁ := rfl
  rw [e, ← conn_transpose_mul (h.isUnit z hz), ← incl_transpose_mul_mul, transpose_mul,
    transpose_mul]
  simp only [gramS, Matrix.mul_assoc]
  rw [orthProj_transpose_mul (hs z hz)]
theorem conn_gramQ (ξ : V) :
    conn (gramQ H) z ξ = quotMap m l * conn H z ξ * orthLift (H z) := by
  have hH1 := h.one hz
  have hsz := hs z hz
  have hL : MContDiffAt 1 (fun x => orthLift (H x)) z :=
    GlobalTheory.IndefiniteRowSideFullHecke.CovariantSecondFundamentalForm.mContDiffAt_orthLift hH1 hsz
  refine (eq_conn_of_compatible (H := gramQ H)
    (isUnit_det_quotGram (h.isUnit z hz) hsz) ?_).symm
  have hev : gramQ H =ᶠ[𝓝 z] fun x => (orthLift (H x))ᵀ * H x * (orthLift (H x))ᴴᵀ := by
    filter_upwards [h.isOpen.mem_nhds hz] with x hx
    rw [orthLift_transpose_mul (hs x hx)]
    simp [gramQ, orthLift, fromCols_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      transpose_fromCols]
  have hK : (quotMap m l)ᵀ * quotGram (H z) = fromRows 0 (quotGram (H z)) := by
    simp [quotMap, transpose_fromCols, fromRows_mul]
  rw [mdel_congr hev, mdel_mul (hL.transpose.mul hH1) hL.conjTranspose.transpose,
    mdel_mul hL.transpose hH1, mdel_transpose (fun x => (orthLift (H x))ᴴ), mdel_conjTranspose,
    mdel_transpose, orthLift_transpose_mul hsz, ← conn_transpose_mul (h.isUnit z hz),
    mdbar_orthLift, mdel_orthLift]
  simp only [Matrix.add_mul, Matrix.mul_assoc, mul_orthLift_conj (h.herm z hz) hsz, transpose_mul,
    gramQ, hK]
  simp [fromCols_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, transpose_fromCols,
    transpose_fromRows]
theorem orthProj_mul_covDel_orthLift (ξ : V) :
    orthProj (H z) * (mdel (fun x => orthLift (H x)) z ξ + conn H z ξ * orthLift (H z)) = 0 := by
  have hH1 := h.one hz
  have hsz := hs z hz
  have hL : MContDiffAt 1 (fun x => orthLift (H x)) z :=
    GlobalTheory.IndefiniteRowSideFullHecke.CovariantSecondFundamentalForm.mContDiffAt_orthLift hH1 hsz
  have hev : (fun x => (orthLift (H x))ᵀ * H x * incl m l) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds hz] with x hx
    rw [orthLift_transpose_mul (hs x hx)]
    simp [incl, fromCols_mul_fromRows]
  have h1 := mdel_congr hev ξ
  rw [mdel_const, mdel_mul (hL.transpose.mul hH1) (mContDiffAt_const _), mdel_const,
    Matrix.mul_zero, zero_add, mdel_mul hL.transpose hH1, mdel_transpose,
    ← conn_transpose_mul (h.isUnit z hz)] at h1
  set X := orthProj (H z) * (mdel (fun x => orthLift (H x)) z ξ + conn H z ξ * orthLift (H z))
  have h2 : Xᵀ * subGram (H z) = 0 := by
    rw [transpose_mul, Matrix.mul_assoc, orthProj_transpose_mul hsz, transpose_add, transpose_mul,
      ← h1]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    abel
  have h3 : Xᵀ = 0 := by
    rw [← Matrix.mul_nonsing_inv_cancel_right (subGram (H z)) Xᵀ hsz, h2, Matrix.zero_mul]
  rw [← transpose_transpose X, h3, transpose_zero]
end Frame
theorem connBlocks_secondForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsHermFrame U H)
    (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) :
    ConnBlocks H z (fun η => -secondFormAdj H z η) (secondForm H z) := by
  have hH1 := h.one hz
  have hu := h.isUnit z hz
  have hsz := hs z hz
  have hL : MContDiffAt 1 (fun x => orthLift (H x)) z :=
    GlobalTheory.IndefiniteRowSideFullHecke.CovariantSecondFundamentalForm.mContDiffAt_orthLift hH1 hsz
  have hI : MContDiffAt 1 (fun _ : V => incl m l) z := mContDiffAt_const _
  intro u q hu' hq'
  have e1 : ∀ ξ, covDel H (splitSec H u q) z ξ =
      incl m l *ᵥ (fun a => del (fun x => u x a) z ξ) +
        orthLift (H z) *ᵥ (fun a => del (fun x => q x a) z ξ) +
        mdel (fun x => orthLift (H x)) z ξ *ᵥ q z +
        conn H z ξ *ᵥ (incl m l *ᵥ u z + orthLift (H z) *ᵥ q z) := by
    intro ξ
    rw [covDel]
    congr 1
    funext a
    simp only [splitSec, Pi.add_apply]
    rw [del_add (diff_mulVec hI hu' a) (diff_mulVec hL hq' a), ContinuousLinearMap.add_apply,
      del_mulVec hI hu' ξ a, del_mulVec hL hq' ξ a]
    simp [add_assoc]
  have e2 : ∀ η, secDbar (splitSec H u q) z η =
      incl m l *ᵥ (fun a => dbar (fun x => u x a) z η) +
        orthLift (H z) *ᵥ (fun a => dbar (fun x => q x a) z η) +
        mdbar (fun x => orthLift (H x)) z η *ᵥ q z := by
    intro η
    funext a
    simp only [secDbar, splitSec, Pi.add_apply]
    rw [dbar_add (diff_mulVec hI hu' a) (diff_mulVec hL hq' a), ContinuousLinearMap.add_apply,
      dbar_mulVec hI hu' η a, dbar_mulVec hL hq' η a]
    simp [add_assoc]
  have kP := orthProj_mul_covDel_orthLift h hs hz
  refine ⟨fun ξ => ?_, fun ξ => ?_, fun η => ?_, fun η => ?_⟩
  · have k : orthProj (H z) * mdel (fun x => orthLift (H x)) z ξ =
        -(orthProj (H z) * conn H z ξ * orthLift (H z)) := by
      rw [Matrix.mul_assoc, eq_neg_iff_add_eq_zero, ← Matrix.mul_add, kP]
    rw [e1, covDel, conn_gramS h hs hz]
    simp only [mulVec_add, mulVec_mulVec, orthProj_mul_incl, orthProj_mul_orthLift, one_mulVec,
      zero_mulVec, k, neg_mulVec, ← Matrix.mul_assoc]
    abel
  · rw [e1, covDel, conn_gramQ h hs hz, secondForm, blockQS]
    simp only [mulVec_add, mulVec_mulVec, quotMap_mul_incl, quotMap_mul_orthLift,
      quotMap_mul_mdel_orthLift, one_mulVec, zero_mulVec, ← Matrix.mul_assoc]
    abel
  · beta_reduce
    rw [e2, ← extForm_eq_neg_secondFormAdj hH1 (h.eventually_herm hz) hu hsz, extForm]
    simp only [mulVec_add, mulVec_mulVec, orthProj_mul_incl, orthProj_mul_orthLift, one_mulVec,
      zero_mulVec, add_zero]
    rfl
  · rw [e2]
    simp only [mulVec_add, mulVec_mulVec, quotMap_mul_incl, quotMap_mul_orthLift,
      quotMap_mul_mdbar_orthLift, one_mulVec, zero_mulVec, zero_add, add_zero]
    rfl
example : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U), ConnBlocks H z (fun η => -secondFormAdj H z η) (secondForm H z) := @connBlocks_secondForm
end GlobalTheory.SubQuotConn


