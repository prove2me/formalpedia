-- Prove2me | solution 1 for GlobalTheory.TermsMove.isCoef_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:55:59.927681+00:00
-- url     : https://prove2.me/submissions/778a1552-4856-4b0c-b0f5-2985037eedd4

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberDividingThetaConstantNeZero
import Definitions.hex_4a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsFramesThetaSectionGenericFibreMember
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorsProjectiveRepresentation
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct
import Definitions.hex_50.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullIso
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ec.hex_f2.Thm_GlobalTheory_ExpUniq_gs_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_1b.hex_19.Thm_GlobalTheory_FrameCmp_gs_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_cd.hex_0c.Thm_GlobalTheory_FramePull_gs_comp
import Theorems.hex_57.hex_0d.Thm_GlobalTheory_FramePull_sval_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_af.hex_71.Thm_GlobalTheory_LevelExpansion_good_comp
import Theorems.hex_1b.hex_e4.Thm_GlobalTheory_LevelExpansion_sval_comp
import Theorems.hex_7e.hex_23.Thm_GlobalTheory_LevelExpansion_val_comp
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LiftTest_gs_comp
import Theorems.hex_8c.hex_5a.Thm_GlobalTheory_LinDescent_gs_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_MulSplit_gs_comp
import Theorems.hex_f8.hex_09.Thm_GlobalTheory_OneBasis_TabMap_gs_comp
import Theorems.hex_ce.hex_50.Thm_GlobalTheory_OneBasis_ThMove_gs_comp
import Theorems.hex_2c.hex_2f.Thm_GlobalTheory_PushInv_gs_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_d1.hex_ce.Thm_GlobalTheory_SecMove_gs_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_SecRingIso_gs_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_TorusGrading_val_comp
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_UU_IntExp_gs_comp
import Theorems.hex_47.hex_f5.Thm_GlobalTheory_UU_IntExp_sval_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_30.hex_d4.Thm_GlobalTheory_ZH_PolAgree_gs_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d4.hex_a3.Thm_GlobalTheory_ZJ_OmTest_gs_comp
import Theorems.hex_5a.hex_2b.Thm_GlobalTheory_ZJ_TestNorm_gs_comp
import Theorems.hex_87.hex_7c.Thm_GlobalTheory_ZM_NearBuild_good_comp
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f2.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.FieldBaseChange GlobalTheory.TorsionExt GlobalTheory.UT.CoefBasic
noncomputable section
open GlobalTheory GlobalTheory.TermsMove
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.TermsMove
theorem _root_.solution {g : GtPtF D F} {w : Frm D F k g.b} {χ : D.X} {s} {x : F} (h : IsCoef k g w χ s x)
    {Z : Scheme.{0}} (r : Z ⟶ Sp F) {z : Z} {J} (hJ : Good D.P.L z J) :
    constVal r z x * (rigV D (r ≫ (TF (R := R) F).hom) z J).val ^ k =
      sval s (r ≫ (lift (𝟙 (TF (R := R) F)) g.b).left) z J * (val (g.s χ) r z J).val * (val w r z J).val := by
  have a := congrArg (r.stalkMap z).hom (h (r z) _ (LevelExpansion.good_comp r hJ))
  refine Eq.trans ?_ (a.trans ?_)
  · refine Eq.symm ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ((map_pow _ _ _).trans (congrArg (· ^ k) ?_))))
    · exact (LiftTest.gs_comp r (𝟙 _) z ⊤ trivial _).symm.trans (by rw [Category.comp_id]; rfl)
    · exact (LevelExpansion.val_comp (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig r _ hJ).symm
  · refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·)
      (LevelExpansion.sval_comp s r _ hJ).symm ?_)) ?_)
    · exact (LevelExpansion.val_comp _ r (𝟙 _) hJ).symm.trans (by rw [Category.comp_id])
    · exact (LevelExpansion.val_comp _ r (𝟙 _) hJ).symm.trans (by rw [Category.comp_id])
end GlobalTheory.TermsMove
