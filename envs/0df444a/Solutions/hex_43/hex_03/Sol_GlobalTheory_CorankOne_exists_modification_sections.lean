-- Prove2me | solution 1 for GlobalTheory.CorankOne.exists_modification_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:27.976726+00:00
-- url     : https://prove2.me/submissions/ee836eaf-821b-4e6b-b7fb-a2b587c24859

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGenerating
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimOneOfFiniteGeneric
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CorankOne_fnMap_fnOf_appLE
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_a7.hex_a9.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_of_isOpenImmersion
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_69.hex_5e.Thm_GlobalTheory_PrimeSection_appLE_appLE
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_pullback
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_ProjSpace_pullRatio_of_eq
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_ProjSpace_resG_pullRatio
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_04.hex_c9.Thm_GlobalTheory_ProperCover_dim_le_of_residueDegree_pos
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_67.hex_fc.Thm_GlobalTheory_SameZeroScheme_appLE_appLE
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_59.hex_e3.Thm_GlobalTheory_WeightGen_exists_mem_chart
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_75.hex_d1.Thm_GlobalTheory_ZH_RatModel_isNoetherian
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_40.hex_26.Thm_GlobalTheory_ZM_RepBC_appLE_appLE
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_ad.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_appLE_of_eq
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_89.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_appLE_of_eq
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier
open GlobalTheory.TrueGeo.SmallSec (fnMap fnMap_fnOf)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM germ_resM)
open GlobalTheory GlobalTheory.CorankOne
namespace GlobalTheory.CorankOne
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k} {D : ℕ}
    (h : IsArithVar p D) {U : X.Opens} (hU : genericPoint X ∈ U) {N : ℕ} (r : Fin (N + 1) → Γ(X, U))
    (i₀ : Fin (N + 1)) (hr : r i₀ = 1) :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ X) (_ : IsIntegral Y) (hη : ρ (genericPoint Y) = genericPoint X),
      IsArithVar (ρ ≫ p) D ∧ ρ.residueDegree (genericPoint Y) ≠ 0 ∧
      ∀ y : Y, ∃ i, fnOf U hU (r i) ≠ 0 ∧ ∀ j, ∃ g, RegAt y g ∧
        g * fnMap ρ (specializes_of_eq hη) (fnOf U hU (r i)) = fnMap ρ (specializes_of_eq hη) (fnOf U hU (r j)) := by
  have := h.isNoetherian
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have hP : IsProjOver (PSpace.str k N) := ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
  have : IsProper (PSpace.str k N) := CommonModel.isProper_of_isProjOver hP
  have : IsDominant U.ι := ⟨(dense_iff_closure_eq.2 (genericPoint_spec X)).mono
    (Set.singleton_subset_iff.2 ⟨_, genericPoint_eq_of_isOpenImmersion U.ι⟩)⟩
  have w := (ProjSpace.ofCoords_str p U i₀ r).symm
  obtain ⟨Y, ρ, q, c, _, _, _, _, hc₁, hc₂, hproj⟩ : ∃ (Y : Scheme.{0}) (ρ : Y ⟶ X) (q : Y ⟶ PSpace k N)
      (c : U.toScheme ⟶ Y) (_ : IsIntegral Y) (_ : IsOpenImmersion c) (_ : IsProper ρ) (_ : Surjective ρ),
      c ≫ ρ = U.ι ∧ c ≫ q = ProjSpace.ofCoords p U i₀ r ∧ IsProjOver (ρ ≫ p) := by
    refine ⟨graphClosure p _ U.ι _ w, graphClosure.fst _ _ _ _ _, graphClosure.snd _ _ _ _ _,
      graphClosure.incl _ _ _ _ _, inferInstance, inferInstance, inferInstance, inferInstance,
      graphClosure.incl_fst _ _ _ _ _, graphClosure.incl_snd _ _ _ _ _, ?_⟩
    obtain ⟨M, j, _, hj⟩ := ProjSpace.isProjOver_pullback h.isProjOver hP
    exact ⟨M, graphClosure.ι _ _ _ _ w ≫ j, inferInstance, by
      rw [Category.assoc, hj, ← graphClosure.ι_fst, Category.assoc]⟩
  have hcη : c (genericPoint U) = genericPoint Y := genericPoint_eq_of_isOpenImmersion c
  have hη : ρ (genericPoint Y) = genericPoint X := by
    rw [← hcη, ← Scheme.Hom.comp_apply, hc₁]
    exact genericPoint_eq_of_isOpenImmersion U.ι
  have hdeg : ρ.residueDegree (genericPoint Y) ≠ 0 := by
    have e := CurveDegreesCompare.residueDegree_comp c ρ (genericPoint U)
    rw [hc₁, CurveDegreesCompare.residueDegree_of_isOpenImmersion, hcη] at e
    exact left_ne_zero_of_mul_eq_one e.symm
  have hch : CharZero Γ(Y, ⊤) := by
    have := h.charZero
    refine charZero_of_injective_ringHom (f := (ρ.appLE ⊤ ⊤ le_rfl).hom) fun a b e => ?_
    apply fnOf_injective ⊤ trivial
    apply (fnMap ρ (specializes_of_eq hη)).injective
    rw [fnMap_fnOf_appLE ρ _ (U := ⊤) (V := ⊤) le_rfl trivial trivial,
      fnMap_fnOf_appLE ρ _ (U := ⊤) (V := ⊤) le_rfl trivial trivial, e]
  refine ⟨Y, ρ, inferInstance, hη, ⟨h.1, h.2, inferInstance, hproj, (flat_int_iff_charZero _).2 hch,
    le_antisymm ((ProperCover.dim_le_of_residueDegree_pos ρ hη (Nat.pos_of_ne_zero hdeg)).trans h.dim_eq.le)
      (h.dim_eq.ge.trans (PosBaseChange.dim_le_of_isClosedMap ρ.isClosedMap ρ.surjective))⟩, hdeg, fun y => ?_⟩
  have h₁ : ⊤ ≤ (c ≫ q) ⁻¹ᵁ ProjSpace.chart k N i₀ := hc₂ ▸ ProjSpace.ofCoords_preimage_top p U i₀ r
  have hV : genericPoint Y ∈ q ⁻¹ᵁ ProjSpace.chart k N i₀ := hcη ▸ h₁ (Set.mem_univ (genericPoint U))
  have key (j) : fnOf _ hV (ProjSpace.pullRatio q _ i₀ le_rfl j) =
      fnMap ρ (specializes_of_eq hη) (fnOf U hU (r j)) := by
    have h₂ : ⊤ ≤ c ⁻¹ᵁ ρ ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, hc₁]; exact U.ι_preimage_self.ge
    have h₃ : ⊤ ≤ c ⁻¹ᵁ q ⁻¹ᵁ ProjSpace.chart k N i₀ := h₁
    have hU' : genericPoint Y ∈ ρ ⁻¹ᵁ U := show ρ _ ∈ U from hη ▸ hU
    apply (fnMap c (specializes_of_eq hcη)).injective
    rw [fnMap_fnOf_appLE ρ _ le_rfl hU hU',
      fnMap_fnOf_appLE c _ (V := ⊤) h₃ hV trivial,
      fnMap_fnOf_appLE c _ (V := ⊤) h₂ hU' trivial, ProjSpace.appLE_pullRatio, ProjSpace.appLE_appLE]
    congr 1
    have e₁ : c ≫ q = 𝟙 _ ≫ ProjSpace.ofCoords p U i₀ r := by rw [hc₂, Category.id_comp]
    have e₂ : c ≫ ρ = 𝟙 _ ≫ U.ι := by rw [hc₁, Category.id_comp]
    rw [ProjSpace.pullRatio_of_eq e₁ _ (e₁ ▸ h₁), ProjSpace.appLE_of_eq e₂ _ _ _ (e₂ ▸ h₂)]
    exact ProjSpace.pullRatio_comp_ofCoords p U i₀ hr _ _ _ _ j
  obtain ⟨a, ha⟩ := ProjSpace.exists_mem_chart k N (q y)
  have hy : y ∈ q ⁻¹ᵁ ProjSpace.chart k N a := ha
  have hW := memInf hV (gen_mem hy)
  have mul (i j l : Fin (N + 1)) (hi : _ ≤ q ⁻¹ᵁ ProjSpace.chart k N i) (hj : _ ≤ q ⁻¹ᵁ ProjSpace.chart k N j) :=
    congrArg (fnOf _ hW) (ProjSpace.pullRatio_mul_pullRatio (φ := q) (hi := hi) (hj := hj) (k := l))
  refine ⟨a, fun h0 => ?_, fun j => ⟨_, regAt_fnOf hy (gen_mem hy) (ProjSpace.pullRatio q _ a le_rfl j), ?_⟩⟩
  · have e := mul i₀ a i₀ inf_le_left inf_le_right
    rw [ProjSpace.pullRatio_self, map_one, map_mul, ← ProjSpace.resG_pullRatio (hi := le_rfl) inf_le_left,
      fnOf_resG, key, h0, map_zero, zero_mul] at e
    exact zero_ne_one e
  · have e := mul i₀ a j inf_le_left inf_le_right
    rw [map_mul, ← ProjSpace.resG_pullRatio (hi := le_rfl) inf_le_left,
      ← ProjSpace.resG_pullRatio (hi := le_rfl) inf_le_right,
      ← ProjSpace.resG_pullRatio (hi := le_rfl) inf_le_left, fnOf_resG, fnOf_resG, fnOf_resG, key, key] at e
    rw [mul_comm, e]
end GlobalTheory.CorankOne
