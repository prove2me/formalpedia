-- Prove2me | Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:57.636484+00:00
-- url     : https://prove2.me/theorems/eff4872e-ac17-5652-9054-a304bacd6653
-- title:
--   Fin Model
-- statement:
--   Definitions and structural lemmas for Fin Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/FinModel.lean

import Mathlib
import Definitions.hex_04.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IsGen
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_84.hex_38.Thm_GlobalTheory_CompRat_Acts_corr
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_MatchTerm_Cl_cong
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_65.hex_23.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_mul
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e4.hex_05.Thm_GlobalTheory_TorusCube_HasVal_mul
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_a2.hex_a8.Thm_GlobalTheory_UPel_HT_ES_KilledBy_one
import Theorems.hex_6a.hex_bb.Thm_GlobalTheory_UPel_HT_Hecke_IsHecke_eta
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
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
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open GlobalTheory.GalV (HTower Splits)
open UpperTheory.Gal.crystallineComparison.Mod (Std TjD TjE KSOKE)
open scoped TensorProduct
attribute [local instance] Ideal.Quotient.field
namespace UpperTheory.Gal.Int.Geo
structure CoverOn {k A : Type} [Field k] [Field A] (H : HTower k) (θ : H.Γ → A) {O : Type} [CommRing O] [Algebra O k] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (CommRingCat.of O)) (π : H.Z ⟶ Y) : Type 1 where
  smooth : Smooth p
  proj : IsProjOver p
  ov : π ≫ p = H.q ≫ gen O k
  Δ : Type
  [grp : Group Δ]
  [fin : Finite Δ]
  a : Δ → (H.Z ⟶ H.Z)
  finπ : IsFinite (pullback.lift π H.q ov)
  etπ : Etale (pullback.lift π H.q ov)
  one : a 1 = 𝟙 _
  mul : ∀ g h, a (g * h) = a g ≫ a h
  spl : Splits (pullback.lift π H.q ov) (pullback.lift π H.q ov) a
  fix : ∀ δ, ∃ g, IsIso (H.s g) ∧ H.t g = H.s g ≫ a δ ∧ θ g = 1
  dim : ∃ d, SmoothOfRelativeDimension d p
def CoverOn.toCover {k A : Type} [Field k] [Field A] {H : HTower k} {θ : H.Γ → A} {O : Type} [CommRing O] [Algebra O k] {Y : Scheme.{0}}
    {p : Y ⟶ Spec (CommRingCat.of O)} {π : H.Z ⟶ Y} (C : CoverOn H θ p π) : Cover H θ O :=
  { C with Y := Y, p := p, π := π }
structure MIn : Prop where
  ex : GlobalTheory.EtaleLevelHecke.ModelExists
  proj : GlobalTheory.EtaleLevelHecke.ModelProj
  cmp : GlobalTheory.EtaleLevelHecke.GenCmp
  finModel : FiniteEtaleModels.FinModel
  placeOf : FiniteEtaleModels.PlaceOf
  cong : crystallineComparison.Mod.CongKS
  corr : crystallineComparison.Mod.CorrBC
def SplitQ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.m = 1 → ∀ (q : ℕ) [Fact q.Prime],
    Nonempty ((D.O ⊗[ℤ] ℤ_[q]) ≃ₐ[𝓞 D.F] Matrix (Fin D.m) (Fin D.m) (𝓞 D.F ⊗[ℤ] ℤ_[q]))
def BaseEx : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q), D.a = 1 → D.m = 1 → ∀ (E : Type) [Field E] [NumberField E] (e : D.F ≃+* E) (gb : GBase D.toG E), IsStd e gb →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (𝔴 : Ideal (𝓞 D.F)) (r : ℤ), IsPl e w 𝔴 → ES.uIdeal D r ≤ 𝔴 → ∀ N₀ : ℕ, 3 ≤ N₀ → N₀.Coprime q →
    ∃ (f : ℕ) (b : Base D (Ow w)), Match b gb (algebraMap (Ow w) E) ∧ Std f b N₀ r 𝔴 ∧ (q : 𝓞 E) ∈ w.asIdeal ∧ Ideal.absNorm w.asIdeal = q ^ f
def PowProj : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime q →
    ∀ (X : Scheme.{0}) (s : X ⟶ Sp R) (o : Obj b N s) (k : ℕ), (IsProjOver s → IsProjOver ((GlobalTheory.KS.pow o.A k).hom ≫ s)) ∧
    ∀ d, SmoothOfRelativeDimension d s → ∃ d', SmoothOfRelativeDimension d' ((GlobalTheory.KS.pow o.A k).hom ≫ s)
def SiteEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p), Sc D G → ∀ (E : Type) [Field E] [NumberField E] (e : D.F ≃+* E)
    (gb : GBase D.toG E), IsStd e gb → ∀ (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)), IsPl e w 𝔴 →
    AtPrime D q r 𝔴 → LevOK D q r 𝔴 𝔫 → Nonempty (Site gb w q r 𝔴 𝔫)
def GenEx : Prop :=
  ∀ (A : Type) [CommRing A] [IsDedekindDomain A] [CharZero A] (𝔞 : Ideal A) (N : ℕ), 0 < N →
    ((N : A) ∈ 𝔞 → ∃ a, IsGen a N 𝔞) ∧ ∀ (a : A) (t : ℕ), IsGen a N 𝔞 → IsGen (t * a) (N * t) 𝔞
def NumEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (N : ℕ), 0 < N →
    ((N : 𝓞 D.F) ∈ 𝔫 → ∃ c a, S.Num N c a) ∧ ∀ c a (t : ℕ), S.Num N c a → S.Num (N * t) (c * t) (t * a)
def LatGen : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (a : 𝓞 D.F) (N : ℕ) (𝔞 : Ideal (𝓞 D.F)), 0 < N → IsGen a N 𝔞 →
    (∀ y : D.La, (∃ z, algebraMap (𝓞 D.F) D.O a • y = N • z) ↔ y ∈ wSub D 𝔞 1) ∧
    ∀ x : D.La, (∀ c ∈ 𝔞, ∃ z, algebraMap (𝓞 D.F) D.O c • x = N • z) → ∃ y z, x = algebraMap (𝓞 D.F) D.O a • y + N • z
def GPull : Prop :=
  ∀ (G : GDatum) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase G R) (N : ℕ) (X X' : Scheme.{0}) (s : X ⟶ Sp R) (e : X' ⟶ X)
    (o : GObj gb N s), ∃ o' : GObj gb N (e ≫ s), Nonempty (GObjMap o' o e)
def PowCart : Prop :=
  ∀ (X Y Z : Scheme.{0}) (A : Over X) (B : Over Y) (C : Over Z) (f : X ⟶ Y) (g : Y ⟶ Z) (φ : A.left ⟶ B.left) (χ : B.left ⟶ C.left)
    (u : φ ≫ B.hom = A.hom ≫ f) (v : χ ≫ C.hom = B.hom ≫ g) (k : ℕ),
    (IsPullback φ A.hom B.hom f → IsPullback (GlobalTheory.KS.powMap f φ u k) (GlobalTheory.KS.pow A k).hom (GlobalTheory.KS.pow B k).hom f) ∧
    GlobalTheory.KS.powMap f φ u k ≫ (GlobalTheory.KS.pow B k).hom = (GlobalTheory.KS.pow A k).hom ≫ f ∧
    ∀ w, GlobalTheory.KS.powMap f φ u k ≫ GlobalTheory.KS.powMap g χ v k = GlobalTheory.KS.powMap (f ≫ g) (φ ≫ χ) w k
def QObj : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R R' : Type) [CommRing R] [CommRing R'] [Algebra ℚ R'] (b : Base D R) (gb : GBase D.toG R') (β : R →+* R'), Match b gb β → ∀ (N N₀ c : ℕ), N = N₀ * c → 0 < N → N₀.Coprime q →
    ∀ (X : Scheme.{0}) (s : X ⟶ Sp R') (o : GObj gb N s), ∃ o₀ : Obj b N₀ (s ≫ spMap β), Nonempty (QMap o o₀ (𝟙 X) c)
def QComp : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R R' : Type) [CommRing R] [CommRing R'] [Algebra ℚ R'] (b : Base D R) (gb : GBase D.toG R') (N N₀ c : ℕ) (X X₁ X₂ : Scheme.{0}) (s : X ⟶ Sp R') (s₁ : X₁ ⟶ Sp R) (s₂ : X₂ ⟶ Sp R)
    (o : GObj gb N s) (u₁ : Obj b N₀ s₁) (u₂ : Obj b N₀ s₂) (f : X ⟶ X₁) (g : X₁ ⟶ X₂),
    (∀ (n : QMap o u₁ f c) (m : ObjMap u₁ u₂ g), ∃ n' : QMap o u₂ (f ≫ g) c, n'.φ = n.φ ≫ m.φ) ∧
    (∀ (n' : QMap o u₂ (f ≫ g) c) (m : ObjMap u₁ u₂ g), ∃ n : QMap o u₁ f c, n'.φ = n.φ ≫ m.φ) ∧
    (IsIso f → ∀ (n : QMap o u₁ f c) (n' : QMap o u₂ (f ≫ g) c), ∃ m : ObjMap u₁ u₂ g, n'.φ = n.φ ≫ m.φ) ∧
    ∀ (X' : Scheme.{0}) (s' : X' ⟶ Sp R') (o' : GObj gb N s') (e : X' ⟶ X) (m : GObjMap o' o e) (n : QMap o u₁ f c),
      ∃ n' : QMap o' u₁ (e ≫ f) c, n'.φ = m.φ ≫ n.φ
def QUniq : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R R' : Type) [CommRing R] [CommRing R'] [Algebra ℚ R'] (b : Base D R) (gb : GBase D.toG R') (N N₀ c : ℕ), 3 ≤ N₀ → N₀.Coprime q → ∀ (X X₁ : Scheme.{0}) (s : X ⟶ Sp R') (s₁ : X₁ ⟶ Sp R)
    (o : GObj gb N s) (u : Obj b N₀ s₁) (f : X ⟶ X₁) (n n' : QMap o u f c), n.φ = n'.φ
def QIso : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R R' : Type) [CommRing R] [CommRing R'] [Algebra ℚ R'] (b : Base D R) (gb : GBase D.toG R') (N N' N₀ c c' : ℕ) (X X₁ : Scheme.{0}) (s : X ⟶ Sp R') (s₁ : X₁ ⟶ Sp R)
    (o' : GObj gb N' s) (o : GObj gb N s) (u : Obj b N₀ s₁) (f : X ⟶ X₁) (ψ : o'.A ⟶ o.A), IsIso ψ → IsMonHom ψ →
    (∀ x : D.O, o'.act.act x ≫ ψ = ψ ≫ o.act.act x) → Nonempty (LBIso (Hecke.lbPow o'.P 1) (o.P.pull (Hecke.sq2 ψ))) →
    (∀ y : D.La, o'.eta (c' • y) ≫ ψ = o.eta (c • y)) → ∀ n : QMap o u f c, ∃ n' : QMap o' u f c', n'.φ = ψ.left ≫ n.φ
def QLev : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R R' : Type) [CommRing R] [CommRing R'] [Algebra ℚ R'] (b : Base D R) (gb : GBase D.toG R') (N N₀ c : ℕ) (a : 𝓞 D.F) (𝔞 : Ideal (𝓞 D.F)), 0 < N → IsGen a N 𝔞 → ∀ (X : Scheme.{0}) (s : X ⟶ Sp R') (s₀ : X ⟶ Sp R)
    (o : GObj gb N s) (o₀ : Obj b N₀ s₀) (n : QMap o o₀ (𝟙 X) c), ∃ l, IsEtLev o₀ 𝔞 1 l ∧
      ∀ y : D.La, (o.eta (algebraMap (𝓞 D.F) D.O a • y)).left ≫ n.φ = (l y).left
def ClsEx : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (D : Datum q) (R R' : Type) [CommRing R] [CommRing R'] [Algebra ℚ R'] (b : Base D R) (gb : GBase D.toG R') (β : R →+* R'), Match b gb β → ∀ (N N₀ c : ℕ) (a : 𝓞 D.F) (𝔞 : Ideal (𝓞 D.F)), N = N₀ * c → 0 < N → 3 ≤ N₀ →
    N₀.Coprime q → IsGen a N 𝔞 → ∀ (Y : EtModel b N₀ 𝔞 1) (X : Scheme.{0}) (s : X ⟶ Sp R') (o : GObj gb N s),
    Nonempty (Cls Y β o c a) ∧ ∀ C C' : Cls Y β o c a, C.j = C'.j ∧ C.m.φ = C'.m.φ
def TrEta : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (N' N : Lv p) (o' : GObj gb N'.1 s) (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ → ∀ (n c' c : ℕ), N'.1 = n * c' → N.1 = n * c → ∀ x y : D.La,
    (∃ v ∈ LaHat D, L.actG h (inAf D x) = inAf D y + n • v) → o'.eta (c' • x) ≫ ψ = o.eta (c • y)
def TrEtaPt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (N' N : Lv p) (o' : GObj gb N'.1 s) (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ X) (x : D.La),
    (toUnit (Over.mk z) ≫ o'.eta x ≫ ψ = 1 ↔ ∃ v ∈ LaHat D, L.actG h (inAf D x) = N'.1 • v) ∧
    (N' = N → ∀ y : D.La, toUnit (Over.mk z) ≫ o'.eta x ≫ ψ = toUnit (Over.mk z) ≫ o.eta y → ∃ v ∈ LaHat D, L.actG h (inAf D x) = inAf D y + N.1 • v)
def MultUnit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), (∀ u ∈ L.KN 1, ∃ t' : AfP p, IsIntAf (((u : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : (AfP p)ˣ) : AfP p) ∧ IsIntAf t' ∧
      (((u : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : (AfP p)ˣ) : AfP p) * t' = 1) ∧
    ∀ (c c' : ℕ) (t t' : AfP p), c.Coprime p → c'.Coprime p → IsIntAf t → IsIntAf t' → t * t' = 1 → (c : AfP p) = c' * t → c = c'
def TrBack : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (N' N : Lv p) (o' : GObj gb N'.1 s) (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ → ∀ c : ℕ, c.Coprime p → (∀ v ∈ LaHat D, ∃ v' ∈ LaHat D, L.actG h v' = c • v) →
    ∃ ψ' : o.A ⟶ o'.A, IsMonHom ψ' ∧ ψ ≫ ψ' = (𝟙 o'.A) ^ c ∧ ψ' ≫ ψ = (𝟙 o.A) ^ c
def TrUnit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (N' N : Lv p) (o' : GObj gb N'.1 s) (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ → h ∈ L.KN 1 → IsIso ψ ∧ Nonempty (LBIso (Hecke.lbPow o'.P 1) (o.P.pull (Hecke.sq2 ψ)))
def TrTj : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (R : Type) [CommRing R] [Algebra ℚ R] (gb : GBase D.toG R)
    (h : G.GAf) (X : Scheme.{0}) (s : X ⟶ Sp R) (N' N : Lv p) (o' : GObj gb N'.1 s) (o : GObj gb N.1 s) (ψ : o'.A ⟶ o.A), IsTrans L h o' o ψ → ∀ (q : ℕ) (r : ℤ) (𝔴 : Ideal (𝓞 D.F)) (i : ℕ) (h₀ u : G.GAf), AtPrime D q r 𝔴 → IsTjElt L q r 𝔴 i h₀ → Integ L h₀ →
    u ∈ L.KN 1 → h = h₀ * u → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ X),
    (∀ g : Over.mk z ⟶ o'.A, g ≫ ψ = 1 → (∃ e : ℕ, ∀ x ∈ uId D q r ^ e, g ≫ o'.act.act (algebraMap (𝓞 D.F) D.O x) = 1) →
      ∀ x ∈ 𝔴, g ≫ o'.act.act (algebraMap (𝓞 D.F) D.O x) = 1) ∧
    Nat.card {g : Over.mk z ⟶ o'.A // g ≫ ψ = 1 ∧ ∀ x ∈ 𝔴, g ≫ o'.act.act (algebraMap (𝓞 D.F) D.O x) = 1} = Ideal.absNorm 𝔴 ^ i
def CongCRT : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (q : ℕ) (r : ℤ) (N₀ : ℕ) (𝔞 : Ideal (𝓞 D.F)), N₀.Coprime q → (∃ e : ℕ, uId D q r ^ e ≤ 𝔞) → ∀ g : G.GAf, Integ L g →
    (CongId L (Ideal.span {(N₀ : 𝓞 D.F)} * 𝔞) g ↔ L.CongOne N₀ g ∧ CongId L 𝔞 g) ∧
    ∀ (a : 𝓞 D.F) (N : ℕ), 0 < N → N.Coprime p → IsGen a N 𝔞 → (CongId L 𝔞 g ↔ ∀ y : D.La, ∃ v ∈ LaHat D,
      L.actG g (inAf D (algebraMap (𝓞 D.F) D.O a • y)) = inAf D (algebraMap (𝓞 D.F) D.O a • y) + N • v)
def GrpLat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (M : ℕ), 0 < M → M.Coprime p → ∀ h₁ h₂ : G.GAf, Integ L h₁ → Integ L h₂ →
    (∀ v ∈ LaHat D, ∃ v' ∈ LaHat D, L.actG h₁ v' = M • v) → (∀ v ∈ LaHat D, ∃ v' ∈ LaHat D, L.actG h₂ v' = M • v) →
    (∀ x : D.La, (∃ v ∈ LaHat D, L.actG h₁ (inAf D x) = M • v) ↔ ∃ v ∈ LaHat D, L.actG h₂ (inAf D x) = M • v) → h₁ * h₂⁻¹ ∈ L.KN 1
def GrpCong : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (𝔫 : Ideal (𝓞 D.F)) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ h u : G.GAf, Integ L h → CongId L 𝔫 h → u ∈ K₀ →
    h * u * h⁻¹ ∈ L.KN 1 → h * u * h⁻¹ ∈ K₀
def BaseInv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (N' N : Lv p) (t c : ℕ) (a : 𝓞 D.F), N'.1 = N.1 * t → S.Num N.1 c a →
    ∀ (C' : S.Cl (T.M N').univ (c * t) (t * a)) (C : S.Cl (T.M N).univ c a), ∀ u ∈ K₀, ∀ W : Wit T u N' N,
    W.π ≫ C.j = C'.j ∧ W.ψ.left ≫ W.φ.φ ≫ C.m.φ = C'.m.φ
def PiInv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (N' N : Lv p) (t c : ℕ) (a : 𝓞 D.F), N'.1 = N.1 * t → S.Num N.1 c a →
    ∀ (C' : S.Cl (T.M N').univ (c * t) (t * a)) (C : S.Cl (T.M N).univ c a), ∀ u ∈ K₀, ∀ x y, T.X.tr (T.lev N') (T.lev N) u x y ≫ S.pi T C = S.pi T C'
def BaseSep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (N : Lv p) (c : ℕ) (a : 𝓞 D.F), S.Num N.1 c a → ∀ (C : S.Cl (T.M N).univ c a), ∀ u ∈ L.KN S.N₀, ∀ (W : Wit T u N N) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ (T.M N).X),
    z ≫ W.π ≫ C.j = z ≫ C.j → u ∈ K₀
def PiZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k), ∀ (N : Lv p) (c : ℕ) (a : 𝓞 D.F), S.Num N.1 c a → ∀ (C : S.Cl (T.M N).univ c a),
    ∃ (ρ : T.X.Z (T.lev ⟨S.N₀, S.std.three, S.cop⟩) ⟶ (GlobalTheory.KS.pow S.M.univ.A k).left)
      (e : ρ ≫ (GlobalTheory.KS.pow S.M.univ.A k).hom ≫ S.M.s = T.X.q _ ≫ gen (Ow w) E), IsOpenImmersion (pullback.lift ρ _ e) ∧
      IsClosedImmersion (pullback.lift ρ _ e) ∧
      ∀ x y, T.X.tr (T.lev N) _ 1 x y ≫ ρ = S.pi T C ≫ GlobalTheory.KS.powMap S.π S.mπ.φ S.mπ.cart.1.w k
def PiFet : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k), ∀ (N : Lv p) (c : ℕ) (a : 𝓞 D.F), S.Num N.1 c a → ∀ (C : S.Cl (T.M N).univ c a),
    ∃ e : S.pi T C ≫ (GlobalTheory.KS.pow S.Y.univ.A k).hom ≫ S.Y.s = T.X.q _ ≫ gen (Ow w) E,
      IsFinite (pullback.lift _ _ e) ∧ Etale (pullback.lift _ _ e)
def PiSep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (N : Lv p) (c : ℕ) (a : 𝓞 D.F), S.Num N.1 c a → ∀ (C : S.Cl (T.M N).univ c a), ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z z' : Sp Ω ⟶ T.X.Z (T.lev N)),
    z ≫ S.pi T C = z' ≫ S.pi T C → ∃ u ∈ K₀, ∃ x y, z' = z ≫ T.X.tr _ _ u x y
def SplitOf : Prop :=
  ∀ (W X : Scheme.{0}) (c : W ⟶ X) [IsFinite c] [Etale c] (Δ : Type) [Finite Δ] (a : Δ → (W ⟶ W)), (∀ δ, a δ ≫ c = c) →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z z' : Sp Ω ⟶ W), z ≫ c = z' ≫ c → ∃! δ, z' = z ≫ a δ) → Splits c c a
def KSCover : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (N : Lv p) (c : ℕ) (a : 𝓞 D.F), S.Num N.1 c a → ∀ (C : S.Cl (T.M N).univ c a), L.KN N.1 ≤ K₀ → ∀ (J A : Type) [Field A] (g : J → Mem L N) (θ : J → A), Deck g θ K₀ →
    Nonempty (CoverOn (T.tower N g) θ ((GlobalTheory.KS.pow S.Y.univ.A k).hom ≫ S.Y.s) (S.pi T C))
def TjIsog : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (i : ℕ) (h : G.GAf), IsTjElt L q r 𝔴 i h → Integ L h → ∀ u ∈ K₀, ∀ (N' N : Lv p) (c' c : ℕ),
    N'.1 = S.N₀ * c' → N.1 = S.N₀ * c → ∀ (W : Wit T (h * u) N' N) (s₀ : (T.M N').X ⟶ Sp (Ow w)) (o₁ o₂ : Obj S.b S.N₀ s₀)
    (n₁ : QMap (D := datAt S.atq S.sp) (gb := gb) (T.M N').univ o₁ (𝟙 _) c') (n₂ : QMap (D := datAt S.atq S.sp) (gb := gb) W.o o₂ (𝟙 _) c),
    ∃ ψ₀ : o₁.A ⟶ o₂.A, n₁.φ ≫ ψ₀.left = W.ψ.left ≫ n₂.φ ∧ ES.IsPIsog (q ^ (S.f * i)) o₁ o₂ ψ₀ ∧ ES.IsTj (D := datAt S.atq S.sp) r 𝔴 i o₁ o₂ ψ₀
def LiftEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (i : ℕ) (h : G.GAf), i ≤ D.n → IsTjElt L q r 𝔴 i h → Integ L h → ∀ (Tj : TjD S.M r 𝔴 i (q ^ (S.f * i))) (Lj : TjE S.Y S.mπ Tj), ∀ (N' N : Lv p) (t c : ℕ) (a : 𝓞 D.F), N'.1 = N.1 * t → S.Num N.1 c a →
    ∀ (C' : S.Cl (T.M N').univ (c * t) (t * a)) (C : S.Cl (T.M N).univ c a), ∀ u ∈ K₀, ∀ W : Wit T (h * u) N' N, Nonempty (Lift S T Lj W C' C)
def LiftSep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (i : ℕ) (h : G.GAf), i ≤ D.n → IsTjElt L q r 𝔴 i h → Integ L h → ∀ (Tj : TjD S.M r 𝔴 i (q ^ (S.f * i))) (Lj : TjE S.Y S.mπ Tj), ∀ (N' N : Lv p) (t c : ℕ) (a : 𝓞 D.F), N'.1 = N.1 * t → S.Num N.1 c a →
    ∀ (C' : S.Cl (T.M N').univ (c * t) (t * a)) (C : S.Cl (T.M N).univ c a), Ideal.absNorm 𝔴 ^ i ∣ N'.1 →
    ∀ u₁ ∈ K₀, ∀ u₂ ∈ K₀, ∀ v₁ ∈ K₀, ∀ v₂ ∈ K₀, ∀ (W₁ : Wit T (h * u₁) N' N) (W₂ : Wit T (h * u₂) N' N) (V₁ : Wit T v₁ N' N') (V₂ : Wit T v₂ N' N')
    (l₁ : Lift S T Lj W₁ C' C) (l₂ : Lift S T Lj W₂ C' C) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Sp Ω ⟶ (T.M N').X),
    z ≫ V₁.π ≫ l₁.y = z ≫ V₂.π ≫ l₂.y → h * (u₁ * v₁ * (u₂ * v₂)⁻¹) * h⁻¹ ∈ K₀
def Count : Prop :=
  ∀ (Γ : Type) [Group Γ] (K₀ H K : Subgroup Γ), K ≤ H → H ≤ K₀ → K.relIndex K₀ ≠ 0 → ∀ (F : Type) (κ : K₀ ⧸ K.subgroupOf K₀ → F),
    Nat.card F = H.relIndex K₀ → (∀ x y : K₀, κ (x : K₀ ⧸ K.subgroupOf K₀) = κ y → (x : Γ)⁻¹ * y ∈ H) →
    ∀ ζ : F, Nat.card {x // κ x = ζ} = K.relIndex H
def TjLies : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (E : Type) [Field E] [NumberField E] (gb : GBase D.toG E)
    (w : HeightOneSpectrum (𝓞 E)) (q : ℕ) [Fact q.Prime] (r : ℤ) (𝔴 𝔫 : Ideal (𝓞 D.F)) (S : Site gb w q r 𝔴 𝔫) (k : ℕ) (T : KS L gb k) (K₀ : Subgroup G.GAf), IsLev L 𝔫 K₀ → ∀ (N : Lv p) (c : ℕ) (a : 𝓞 D.F), S.Num N.1 c a → ∀ (C : S.Cl (T.M N).univ c a), L.KN N.1 ≤ K₀ → ∀ [𝔴.IsMaximal] (J : Type) (g : J → Mem L N) (j : J) (i : ℕ), i ≤ D.n → (g j).K = K₀ →
    IsTjElt L q r 𝔴 i (g j).h → Ideal.absNorm 𝔴 ^ i ∣ (g j).M.1 →
    (K₀ ⊓ K₀.comap (MulAut.conj (g j).h).toMonoidHom).relIndex K₀ = Nat.card (crystallineComparison.Gr (𝓞 D.F ⧸ 𝔴) (Fin D.n → 𝓞 D.F ⧸ 𝔴) i) →
    ∀ (Tj : TjD S.M r 𝔴 i (q ^ (S.f * i))) (Lj : TjE S.Y S.mπ Tj),
    0 < (L.KN (g j).M.1).relIndex (K₀ ⊓ K₀.comap (MulAut.conj (g j).h).toMonoidHom) ∧
    ∃ (κ : (T.tower N g).Y j ⟶ (GlobalTheory.KS.pow Lj.o.A k).left) (e : (T.tower N g).s j ≫ S.pi T C = κ ≫ Lj.ksP k),
      κ ≫ Lj.ksR k = (T.tower N g).t j ≫ S.pi T C ∧
      FEt (pullback.lift _ κ e) ((L.KN (g j).M.1).relIndex (K₀ ⊓ K₀.comap (MulAut.conj (g j).h).toMonoidHom))
def KSSm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), Sc D G → ∀ (R : Type) [Field R] [Algebra ℚ R]
    (gb : GBase D.toG R) (k : ℕ) (T : KS L gb k) (N : Lv p), Smooth (T.X.q (T.lev N)) ∧ IsProjOver (T.X.q (T.lev N))
end UpperTheory.Gal.Int.Geo
end


