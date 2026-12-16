-- Prove2me | Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:44:41.010258+00:00
-- url     : https://prove2.me/theorems/5cd31a51-c21a-560c-b52a-c5c47596d06d
-- title:
--   Scaled Twisting Sheaf Spec
-- statement:
--   Definitions and structural lemmas for Scaled Twisting Sheaf Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ScaledTwistingSheafSpec.lean

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_b6.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullGenLBIsGen
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_ArcDataDescent_lbIso_pull
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b3.Thm_GlobalTheory_ArcUnique_lbIso_pull
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_2e.hex_1c.Thm_GlobalTheory_EffCartierData_effCartier_idealSheaf
import Theorems.hex_24.hex_c9.Thm_GlobalTheory_EffCartierData_idealSheaf_zero
import Theorems.hex_c1.hex_ea.Thm_GlobalTheory_EffCartierData_lbIso_pull
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_Ex_GenericFibre_lbIso_pull
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_65.hex_75.Thm_GlobalTheory_Ex_UnitNorm_norm_valF_unit
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_42.hex_d2.Thm_GlobalTheory_FamRep_lbIso_pull
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_IsAmpleLB_pull_of_isAffineHom
import Theorems.hex_c7.hex_c8.Thm_GlobalTheory_IsBig_of_lbIso
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_d3.hex_5b.Thm_GlobalTheory_IsNef_of_lbIso
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a5.hex_f8.Thm_GlobalTheory_IsPsEff_of_lbIso
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_LN_GenericPoint_lbIso_pull
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_b8.hex_a9.Thm_GlobalTheory_MatchCoord_valF_appLE
import Theorems.hex_43.hex_50.Thm_GlobalTheory_MatchTerm_Cl_tor
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_3a.hex_8a.Thm_GlobalTheory_ModelSum_UnionAmple_Part_cocycle
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f1.hex_bd.Thm_GlobalTheory_PELPull_lbIso_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_04.hex_d3.Thm_GlobalTheory_ShFam_FinalTheorems_glob
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_56.hex_c5.Thm_GlobalTheory_SmallExtLift_Rel_cocycle
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_25.hex_e6.Thm_GlobalTheory_ThetaAffineGlue_lbIso_pull
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_69.hex_2a.Thm_GlobalTheory_ThetaCocycle_cocycle
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WeightPoint_HasWtGen_of_lbIso
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_67.hex_ec.Thm_GlobalTheory_ZH_MinorBundle_val_inv
import Theorems.hex_21.hex_79.Thm_GlobalTheory_ZH_PolAgree_lbIso_pull
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_ZH_RatModel_IsHom_valF_appLE
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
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
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullGenLB_isGen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_f3.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_g_self
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.ShFam.Pad
structure CDiv (X : Scheme.{0}) : Type where

  pos : X.IdealSheafData

  neg : X.IdealSheafData
  pos_cart : FinalTheorems.EffCartier pos
  neg_cart : FinalTheorems.EffCartier neg
namespace CDiv
variable {X X' : Scheme.{0}}
def ofEff (C : EffCartierData X) : CDiv X :=
  ⟨C.idealSheaf, (EffCartierData.zero X).idealSheaf, C.effCartier_idealSheaf, (EffCartierData.zero X).effCartier_idealSheaf⟩
def opp (B : CDiv X) : CDiv X := ⟨B.neg, B.pos, B.neg_cart, B.pos_cart⟩
def Eff (B : CDiv X) : Prop := B.pos ≤ B.neg
def ZeroAt (B : CDiv X) (g : X' ⟶ X) (x : X') : Prop := FinalTheorems.stalkId (B.pos.comap g) x = FinalTheorems.stalkId (B.neg.comap g) x
def PosAt (B : CDiv X) (g : X' ⟶ X) (x : X') : Prop := FinalTheorems.stalkId (B.pos.comap g) x < FinalTheorems.stalkId (B.neg.comap g) x
def AmpleTw (B : CDiv X) (g : X' ⟶ X) (L : LB X') : Prop :=
  ∃ C₁ C₂ : EffCartierData X', C₁.idealSheaf = B.pos.comap g ∧ C₂.idealSheaf = B.neg.comap g ∧
    IsAmpleLB (GlobalTheory.CechPic.tens (GlobalTheory.CechPic.tens L C₂.lb) (GlobalTheory.CechPic.dual C₁.lb))
theorem idealSheaf_zero (X : Scheme.{0}) : (EffCartierData.zero X).idealSheaf = ⊤ := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [(EffCartierData.zero X).ideal_idealSheaf U PUnit.unit le_top]
  exact Ideal.span_singleton_eq_top.2 (isUnit_one.map _)
theorem eff_ofEff (C : EffCartierData X) : (ofEff C).Eff := by
  change C.idealSheaf ≤ (EffCartierData.zero X).idealSheaf
  rw [idealSheaf_zero]; exact le_top
end CDiv
def LogBd {X Q : Scheme.{0}} (D : LB X) (ι : Q ⟶ X) (w : (D.pull ι).Gen) (p : ℕ) (δ : ℝ) : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C], ‖(p : C)‖ = (p : ℝ)⁻¹ →
    ∀ (z : Sp ↥(intO C) ⟶ X) (y : Sp C ⟶ Q), y ≫ ι = spMap (intO C).subtype ≫ z → ∀ i : D.ι, ⊤ ≤ z ⁻¹ᵁ D.U i →
      |Real.log ‖valF y _ (w.s fun _ => i).val‖| ≤ δ
theorem norm_valF_unit {X : Scheme.{0}} {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    (z : Sp ↥(intO C) ⟶ X) (U : X.Opens) (h : ⊤ ≤ z ⁻¹ᵁ U) (u : Γ(X, U)ˣ) :
    ‖valF (spMap (intO C).subtype ≫ z) U u.val‖ = 1 := by
  have h' : ⊤ ≤ (spMap (intO C).subtype ≫ z) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ _)
  let ev : Γ(X, U) →+* ↥(intO C) := (Scheme.ΓSpecIso (CommRingCat.of ↥(intO C))).hom.hom.comp (z.appLE U ⊤ h).hom
  have e : ∀ a, valF (spMap (intO C).subtype ≫ z) U a = (ev a : C) := fun a => by
    rw [valF, dif_pos h']
    have e1 : (spMap (intO C).subtype ≫ z).appLE U ⊤ h' = z.appLE U ⊤ h ≫ (spMap (intO C).subtype).appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact (Scheme.Hom.appLE_comp_appLE (spMap (intO C).subtype) z U ⊤ ⊤ h le_top).symm
    rw [e1]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (intO C).subtype)) _
  rw [e]
  have h1 : ‖(ev u.val : C)‖ ≤ 1 := (ev u.val).2
  have h2 : ‖(ev u.inv : C)‖ ≤ 1 := (ev u.inv).2
  have h3 : ‖(ev u.val : C)‖ * ‖(ev u.inv : C)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, ← map_mul, u.val_inv, map_one, Subring.coe_one, norm_one]
  nlinarith [norm_nonneg (ev u.val : C), norm_nonneg (ev u.inv : C)]
theorem logBd_pullGenLB {X Q : Scheme.{0}} {D : LB X} (t : D.Gen) (ι : Q ⟶ X) (p : ℕ) :
    LogBd D ι (pullGenLB t ι) p 0 := fun C _ _ _ z y hy i hi => by
  have h' : ⊤ ≤ (y ≫ ι) ⁻¹ᵁ D.U i := by rw [hy]; exact fun x _ => hi (Set.mem_univ _)
  have hle : (D.pull ι).U (fun _ => i) ≤ ι ⁻¹ᵁ D.U i := fun _ hx => Set.mem_iInter.1 hx PUnit.unit
  have h : ⊤ ≤ y ⁻¹ᵁ (D.pull ι).U (fun _ => i) := fun x _ => Set.mem_iInter.2 fun _ => h' (Set.mem_univ x)
  have e : valF y _ ((pullGenLB t ι).s fun _ => i).val = valF (y ≫ ι) _ (t.s i).val :=
    GlobalTheory.MatchCoord.valF_appLE ι (D.U i) hle h _
  rw [e, hy, norm_valF_unit z _ hi, Real.log_one, abs_zero]
def FinLB.pull {X X' : Scheme.{0}} (L : FinLB X) (f : X' ⟶ X) : FinLB X' where
  n := L.n
  U i := (L.lb.pull f).U fun _ => i
  g i k := (L.lb.pull f).g (fun _ => i) fun _ => k
  isLB := have h := LB.isLB_pull L.isLB f
    ⟨top_le_iff.1 (h.cover.ge.trans (iSup_le fun i => le_iSup_of_le (i PUnit.unit) le_rfl)),
      fun _ => h.g_self _, fun _ _ _ => h.cocycle _ _ _⟩
theorem FinLB.lbIso_pull {X X' : Scheme.{0}} (L : FinLB X) (f : X' ⟶ X) : LBIso (L.pull f).lb (L.lb.pull f) :=
  have h := LB.isLB_pull L.isLB f
  LBIso.chartPull (h := 𝟙 X') (A := L.lb.pull f) (B := L.lb.pull f) ⟨fun i _ => i, fun _ _ h => h, fun _ _ _ _ _ => rfl⟩
    ⟨fun i => i, fun _ _ h => h, fun _ _ _ _ _ => rfl⟩ ((GlobalTheory.CechPic.cls_eq_iff h h).1 rfl)
section Free
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {l : Level H}
abbrev GModel (Xo : ∀ l : Level H, Moduli Dw l) (c : Coeff l) : Type 1 :=
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo l) c (algebraMap (𝓞 c.F) c.F)
def DomLoc (Y : LocFam Xo) {c : Coeff l} (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (Z : GModel Xo c) : Prop :=
  ∀ (p : ℕ) (W : ValuationSubring ℂ) (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (b : 𝓞 c.F →+* c.V W),
    (∀ x, ((b x : c.V W) : c.F) = (x : c.F)) → Dominates Z (Y p W hp hW ⟨l, c, hg p hp⟩) b
structure PreCode (Xo : ∀ l : Level H, Moduli Dw l) (c : Coeff l) : Type where

  n : ℕ

  I : (PSpace (𝓞 c.F) n).IdealSheafData

  j : (Xo l).XF c ⟶ I.subscheme
variable {Y : LocFam Xo} {c : Coeff l} {hg : ∀ p : ℕ, p.Prime → l.GoodAt p}
namespace PreCode
variable (Z : PreCode Xo c)
abbrev X : Scheme.{0} := Z.I.subscheme
def s : Z.X ⟶ Sp (𝓞 c.F) := Z.I.subschemeι ≫ PSpace.str _ Z.n
def Iso (Z' : GModel Xo c) (e : Z'.X ≅ Z.X) : Prop := e.hom ≫ Z.s = Z'.s ∧ Z'.j ≫ e.hom = Z.j
abbrev gen : Scheme.{0} := pullback Z.s (spMap (algebraMap (𝓞 c.F) c.F))
abbrev genι : Z.gen ⟶ Z.X := pullback.fst _ _
abbrev genStr : Z.gen ⟶ Sp c.F := pullback.snd _ _
theorem proj : IsProjOver Z.s := ⟨Z.n, Z.I.subschemeι, inferInstance, rfl⟩
end PreCode
theorem exists_preCode (Z' : GModel Xo c) : ∃ (Z : PreCode Xo c) (e : Z'.X ≅ Z.X), Z.Iso Z' e := by
  obtain ⟨n, i, hi, e⟩ := Z'.proj
  have : IsIso i.toImage := inferInstance
  refine ⟨⟨n, i.ker, Z'.j ≫ i.toImage⟩, asIso i.toImage, ?_, rfl⟩
  change i.toImage ≫ i.imageι ≫ _ = _
  rw [← Category.assoc, i.toImage_imageι, e]
structure Code (Y : LocFam Xo) (c : Coeff l) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) : Type extends PreCode Xo c where
  ex : ∃ (Z' : GModel Xo c) (e : Z'.X ≅ toPreCode.X), toPreCode.Iso Z' e ∧ DomLoc Y hg Z'
theorem exists_code (Z' : GModel Xo c) (h : DomLoc Y hg Z') :
    ∃ (Z : Code Y c hg) (e : Z'.X ≅ Z.X), Z.Iso Z' e := by
  obtain ⟨Z, e, he⟩ := exists_preCode Z'
  exact ⟨⟨Z, Z', e, he, h⟩, e, he⟩
namespace Code
variable (Z : Code Y c hg)
theorem flat : Flat Z.s := by
  obtain ⟨Z', e, he, -⟩ := Z.ex
  have := Z'.flat
  rw [← e.inv_hom_id_assoc Z.s, he.1]
  infer_instance
def NoVert (B : CDiv Z.X) : Prop :=
  ∀ x : Z.X, ringKrullDim (Z.X.presheaf.stalk x) = 1 → ¬ CharZero (Z.X.residueField x) → B.ZeroAt (𝟙 _) x
def PosBd (B : CDiv Z.X) : Prop :=
  ∃ (Z' : GModel Xo c) (T : TorModel Z') (g : gen T.Z ⟶ Z.X),
    g ≫ Z.s = genStr T.Z ≫ spMap (algebraMap (𝓞 c.F) c.F) ∧ T.Z.jQ ≫ g = Z.j ∧
    ∀ x : gen T.Z, ringKrullDim ((gen T.Z).presheaf.stalk x) = 1 →
      (x ∈ genBd T.Z → B.PosAt g x) ∧ (x ∉ genBd T.Z → B.ZeroAt g x)
def AmpleHodge (m : ℕ) (B : CDiv Z.X) : Prop :=
  ∃ (Z' : GModel Xo c) (e : Z'.X ≅ Z.X), Z.Iso Z' e ∧ B.AmpleTw e.hom (lbPow (GlobalTheory.FlagMod.detOm Z') m)
section BC
variable {p : ℕ} {W : ValuationSubring ℂ} {hp : p.Prime} {hW : (p : ℂ) ∈ W.nonunits}
def IsBC (Z' : Mdl (Y p W hp hW) ⟨l, c, hg p hp⟩) : Prop :=
  ∃ hi : Z'.i = ⟨l, c, hg p hp⟩, (∀ σ, Z'.ty σ = ∅) ∧
    ∃ (b : 𝓞 c.F →+* Z'.i.c.V W) (ν : Z'.X ⟶ pullback Z.s (spMap b)),
      (∀ x, (((b x : Z'.i.c.V W) : Z'.i.c.F) : ℂ) = ((x : c.F) : ℂ)) ∧ IsFinite ν ∧ ν ≫ pullback.snd _ _ = Z'.s ∧
      pullback.fst Z'.π (Y p W hp hW Z'.i).j ≫ ν ≫ pullback.fst _ _ =
        pullback.snd Z'.π (Y p W hp hW Z'.i).j ≫ eqToHom (congrArg (fun i : Idx H p => (Xo i.l).XF i.c) hi) ≫ Z.j
end BC
end Code
structure QLB (Y : LocFam Xo) (c : Coeff l) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) : Type where

  Z : Code Y c hg

  L : FinLB Z.X

  m : ℕ
  m_pos : 0 < m
namespace QLB
variable (M : QLB Y c hg)
def NefFib : Prop :=
  ∀ (P : Ideal (𝓞 c.F)) [P.IsPrime],
    letI := algebraΓOfHom (pullback.snd M.Z.s (spMap (algebraMap (𝓞 c.F) P.ResidueField)))
    IsNef P.ResidueField (M.L.lb.pull (pullback.fst M.Z.s (spMap (algebraMap (𝓞 c.F) P.ResidueField))))
def AmpleGen : Prop := IsAmpleLB (M.L.lb.pull M.Z.genι)
def LimRA : Prop :=
  ∃ T : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ (X' : Scheme.{0}) (b : X' ⟶ M.Z.X) (ι : M.Z.gen ⟶ X') (k : ℕ) (L' : LB X')
    (w : ((LB.div L' (lbPow (M.L.lb.pull b) k)).pull ι).Gen),
    IsProjOver (b ≫ M.Z.s) ∧ Flat (b ≫ M.Z.s) ∧
    IsPullback ι M.Z.genStr (b ≫ M.Z.s) (spMap (algebraMap (𝓞 c.F) c.F)) ∧ ι ≫ b = M.Z.genι ∧
    0 < k ∧ IsAmpleLB L' ∧ w.IsGen ∧
    ∀ p : ℕ, p.Prime → LogBd _ ι w p (if p ∈ T then ε * (k * M.m) else 0)
variable {M}
theorem nefFib_of_ample (h : IsAmpleLB M.L.lb) : M.NefFib := fun P _ =>
  letI := algebraΓOfHom (pullback.snd M.Z.s (spMap (algebraMap (𝓞 c.F) P.ResidueField)))
  haveI := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback M.Z.s (spMap (algebraMap (𝓞 c.F) P.ResidueField))).flip inferInstance
  (h.pull_of_isAffineHom _).isNef
theorem ampleGen_of_ample (h : IsAmpleLB M.L.lb) : M.AmpleGen :=
  haveI := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback M.Z.s (spMap (algebraMap (𝓞 c.F) c.F))).flip inferInstance
  h.pull_of_isAffineHom _
theorem limRA_of_ample (h : IsAmpleLB M.L.lb) : M.LimRA := by
  have hA : IsAmpleLB (lbPow (M.L.lb.pull (𝟙 _)) 1) :=
    (isAmpleLB_pow_iff (LB.isLB_pull h.isLB _) le_rfl).2 (h.pull_of_isAffineHom _)
  obtain ⟨t, ht⟩ : LBIso (lbPow (M.L.lb.pull (𝟙 _)) 1) (lbPow (M.L.lb.pull (𝟙 _)) 1) :=
    (GlobalTheory.CechPic.cls_eq_iff hA.isLB hA.isLB).1 rfl
  refine ⟨∅, fun ε _ => ⟨M.Z.X, 𝟙 _, M.Z.genι, 1, _, pullGenLB t _, ?_, ?_, ?_, Category.comp_id _, one_pos, hA,
    pullGenLB_isGen ht _, fun p _ => ?_⟩⟩
  · rw [Category.id_comp]; exact M.Z.proj
  · rw [Category.id_comp]; exact M.Z.flat
  · rw [Category.id_comp]; exact IsPullback.of_hasPullback _ _
  · rw [if_neg (Finset.notMem_empty p)]; exact logBd_pullGenLB t _ p
open GlobalTheory.CechPic in

theorem LimRA.ampleGen (h : M.LimRA) : M.AmpleGen := by
  obtain ⟨_, h⟩ := h
  obtain ⟨X', b, ι, k, L', w, -, -, hp, hι, hk, hL, hw, -⟩ := h 1 one_pos
  have : IsAffineHom ι := MorphismProperty.of_isPullback (P := @IsAffineHom) hp.flip inferInstance
  have h₀ := M.L.isLB
  have h₁ := LB.isLB_pull h₀ b
  have h₂ := isLB_lbPow h₁ k
  have h₃ := LB.isLB_div hL.isLB h₂
  have h₄ := LB.isLB_pull h₀ M.Z.genι
  have e := (cls_eq_zero_iff (LB.isLB_pull h₃ ι)).2 ⟨w, hw⟩
  rw [cls_pull h₃, cls_div hL.isLB h₂, cls_lbPow h₁, cls_pull h₀, map_sub, map_nsmul, ← pull_comp, hι, sub_eq_zero] at e
  refine (isAmpleLB_pow_iff h₄ hk).1 ((hL.pull_of_isAffineHom ι).of_lbIso (isLB_lbPow h₄ k)
    ((cls_eq_iff (isLB_lbPow h₄ k) (LB.isLB_pull hL.isLB ι)).1 ?_))
  rw [cls_lbPow h₄, cls_pull h₀, cls_pull hL.isLB, e]
def scaledTwistingSheaf (Z : Code Y c hg) (m : ℕ) : QLB Y c hg :=
  ⟨Z, FinLB.pull ⟨Z.n + 1, (GlobalTheory.ProjSpace.O1 _ Z.n).U, (GlobalTheory.ProjSpace.O1 _ Z.n).g, GlobalTheory.ProjSpace.O1_isLB _ Z.n⟩
    Z.I.subschemeι, m + 1, m.succ_pos⟩
theorem scaledTwistingSheaf_spec (Z : Code Y c hg) (m : ℕ) : (scaledTwistingSheaf Z m).NefFib ∧ (scaledTwistingSheaf Z m).AmpleGen ∧ (scaledTwistingSheaf Z m).LimRA :=
  have h : IsAmpleLB (scaledTwistingSheaf Z m).L.lb :=
    ((isAmple_projective_O_one _ Z.n).pull_of_isAffineHom Z.I.subschemeι).of_lbIso (scaledTwistingSheaf Z m).L.isLB (FinLB.lbIso_pull _ _)
  ⟨nefFib_of_ample h, ampleGen_of_ample h, limRA_of_ample h⟩
end QLB
end Free
variable {D : D7} {A : Amb D} {N j : ℕ}
abbrev CodeAt (S : Sig A N j) (κ : Lv A) : Type := Code S.sys.Y κ.c κ.good
def IsBCAt {S : Sig A N j} {κ : Lv A} {p : ℕ} (ct : At S κ p) (Z : CodeAt S κ) (Z' : ct.Mdl) : Prop :=
  Z.IsBC (hp := ct.hp) (hW := ct.hW) Z'
open Classical in

def bcOf {S : Sig A N j} {κ : Lv A} {M : ℕ → Type} (dflt : ∀ p, M p) (a : ∀ p, p.Prime → At S κ p)
    (emb : ∀ p hp, (a p hp).Mdl → M p) (p : ℕ) (Z : CodeAt S κ) : M p :=
  if hp : p.Prime then
    if h : ∃ Z', IsBCAt (a p hp) Z Z' then emb p hp h.choose else dflt p
  else dflt p
def globSt (S : Sig A N j) (κ : Lv A) (M : ℕ → Type) (dflt : ∀ p, M p) (a : ∀ p, p.Prime → At S κ p)
    (emb : ∀ p hp, (a p hp).Mdl → M p) : GlobSt M where
  Xg := CodeAt S κ
  bc := bcOf dflt a emb
  DivG Z := CDiv Z.X
  effD B := B.Eff
  noVertD {Z} B := Z.NoVert B
  posBdD {Z} B := Z.PosBd B
  ampleOnAbelianBase Z m B := Z.AmpleHodge m B
  Met := QLB S.sys.Y κ.c κ.good
  nefFibM := QLB.NefFib
  ampleGen := QLB.AmpleGen
  limRA := QLB.LimRA
instance nonempty_codeAt (S : Sig A N j) (κ : Lv A) : Nonempty (CodeAt S κ) :=
  (exists_code (Y := S.sys.Y) _ (S.tor.glob κ.l κ.c κ.good).2.1).elim fun Z _ => ⟨Z⟩
example (S : Sig A N j) (κ : Lv A) : ∃ M : QLB S.sys.Y κ.c κ.good, M.NefFib ∧ M.AmpleGen ∧ M.LimRA :=
  (nonempty_codeAt S κ).elim fun Z => ⟨_, QLB.scaledTwistingSheaf_spec Z 0⟩
example {S : Sig A N j} {κ : Lv A} (Z : CodeAt S κ) :
    (CDiv.ofEff (.zero Z.X)).Eff ∧ Z.NoVert (.ofEff (.zero Z.X)) :=
  ⟨CDiv.eff_ofEff _, fun _ _ _ => rfl⟩
end GlobalTheory.ShFam.Pad


