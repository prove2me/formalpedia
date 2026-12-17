-- Prove2me | solution 1 for GlobalTheory.CoverHodge.cxDeg_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:42:34.309735+00:00
-- url     : https://prove2.me/submissions/578da6d3-1489-418f-a4b8-1d3d6c7aa358

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_df.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlteration
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagModelOfIsIsometry
import Definitions.hex_fd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIntegralEqDegree
import Definitions.hex_bd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreePullbackFinite
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurve
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverDegreeOmega
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_CoverHodge_ratDeg_pull_of_isFinite
import Theorems.hex_4f.hex_42.Thm_GlobalTheory_CoverHodge_isFinite_ratFibre_map
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_32.hex_d1.Thm_GlobalTheory_ChernDegree_cxDeg_eq_ratDeg
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_95.hex_9f.Thm_GlobalTheory_Published_SemiAbelianHomExtension_generic
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_83.hex_8c.Thm_GlobalTheory_SW_Base_cls_eq_iff
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_b3.hex_7d.Thm_GlobalTheory_T_rational_fibre_projective_curve
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_12.hex_9a.Thm_GlobalTheory_TripleGlue_DensePart_generic
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_93.hex_fa.Thm_GlobalTheory_VB_IsVB_lbIso_det_pullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_3c.Thm_GlobalTheory_Vert_VertDiv_cls_eq_iff
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_51.hex_08.Thm_GlobalTheory_ratDeg_eq_degLB
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CoverHodge
namespace GlobalTheory.CoverHodge
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} [IsIntegral X]
    (hX : IsArithVar p 1) (C : RegCover p) {E : X.Modules} {r : ℕ} (hE : IsVB E r) :
    cxDeg (C.ρ ≫ p) ((Scheme.Modules.pullback C.ρ).obj E) r = C.deg * cxDeg p E r := by
  have hY : IsArithVar (C.ρ ≫ p) 1 := C.reg.toIsArithVar
  have cX := GlobalTheory.T.rational_fibre_projective_curve k X p hX
  have cY := GlobalTheory.T.rational_fibre_projective_curve k C.Y (C.ρ ≫ p) hY
  have := isFinite_ratFibre_map hX C
  have := cY.isIntegral
  have hE' := hE.pullback C.ρ
  rw [ChernDegree.cxDeg_eq_ratDeg hY hE', ChernDegree.cxDeg_eq_ratDeg hX hE]
  have hA := Semi.LB.isLB_pull hE.isLB_det C.ρ
  have c : CechPic.cls _ hA = CechPic.cls _ hE'.isLB_det :=
    (CechPic.cls_eq_iff hA hE'.isLB_det).2 (hE.lbIso_det_pullback C.ρ)
  have hA' := Semi.LB.isLB_pull hA (ratFibre.fst (C.ρ ≫ p))
  have hB' := Semi.LB.isLB_pull hE'.isLB_det (ratFibre.fst (C.ρ ≫ p))
  have i : LBIso ((LB.pull (det E r) C.ρ).pull (ratFibre.fst (C.ρ ≫ p)))
      ((det ((Scheme.Modules.pullback C.ρ).obj E) r).pull (ratFibre.fst (C.ρ ≫ p))) := by
    refine (CechPic.cls_eq_iff hA' hB').1 ?_
    rw [CechPic.cls_pull hA _ hA', CechPic.cls_pull hE'.isLB_det _ hB', c]
  rw [ratDeg_eq_degLB hE'.isLB_det, ← degLB_congr hA' hB' i, ← ratDeg_eq_degLB hA,
    ratDeg_pull_of_isFinite p C.ρ cX cY C.generic _ hE.isLB_det]
  rfl
end GlobalTheory.CoverHodge
