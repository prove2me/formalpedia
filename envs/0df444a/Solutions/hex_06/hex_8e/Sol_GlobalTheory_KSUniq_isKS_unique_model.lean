-- Prove2me | solution 1 for GlobalTheory.KSUniq.isKS_unique_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:12:54.412576+00:00
-- url     : https://prove2.me/submissions/34823844-36ab-4c1d-adf0-509993475f92

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVInterior
import Definitions.hex_b0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechOneCoboundaryOfRefinementStatement
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_16.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidChartDualNumberDeformation
import Theorems.hex_87.hex_9e.Thm_GlobalTheory_KSUniq_theta_eq_fibre
import Theorems.hex_32.hex_c3.Thm_GlobalTheory_KSUniq_eq_of_resG_eq_of_dense
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_AbelianPartLift_main
import Theorems.hex_c2.hex_4d.Thm_GlobalTheory_AdaptedBasis_main
import Theorems.hex_7e.hex_8f.Thm_GlobalTheory_AddClosure_main
import Theorems.hex_71.hex_84.Thm_GlobalTheory_AddCoeff_main
import Theorems.hex_1a.hex_34.Thm_GlobalTheory_AddEig_main
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_BXOf_main
import Theorems.hex_82.hex_00.Thm_GlobalTheory_Balanced_main
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_BetaAdd_main
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_BiextTriv_main
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_BilinCalc_main
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_CMGeneratorSquareModuli_main
import Theorems.hex_fa.hex_c8.Thm_GlobalTheory_CMGeneratorSquare_main
import Theorems.hex_8b.hex_71.Thm_GlobalTheory_CechKS_valR_eq_ev
import Theorems.hex_5f.hex_0e.Thm_GlobalTheory_CechKS_valR_resG
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_67.hex_15.Thm_GlobalTheory_ClosedPol_main
import Theorems.hex_03.hex_83.Thm_GlobalTheory_ClosingLemmaSecond_main
import Theorems.hex_38.hex_7a.Thm_GlobalTheory_Coisotropic_isReduced_of_isNormalScheme
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_84.hex_39.Thm_GlobalTheory_CompRat_Acts_main
import Theorems.hex_12.hex_e3.Thm_GlobalTheory_CompleteBaseExpansion_main
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_b6.hex_d9.Thm_GlobalTheory_CubNondeg_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_d2.hex_c4.Thm_GlobalTheory_CuspFormEvaluationComplement_main
import Theorems.hex_08.hex_b3.Thm_GlobalTheory_DenseFibreIso_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_1b.hex_8f.Thm_GlobalTheory_EighthPower_main
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_EpsAct_main
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_EquivDesc_main
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ba.hex_06.Thm_GlobalTheory_Ex_AbPartIso_main
import Theorems.hex_ef.hex_ed.Thm_GlobalTheory_Ex_ActPt_main
import Theorems.hex_43.hex_66.Thm_GlobalTheory_Ex_AdicNormSum_main
import Theorems.hex_1b.hex_6c.Thm_GlobalTheory_Ex_IntVal_main
import Theorems.hex_14.hex_f7.Thm_GlobalTheory_Ex_OneGen_main
import Theorems.hex_56.hex_1e.Thm_GlobalTheory_Ex_PrimitiveExpansion_main
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ExactTerm_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_FJZero_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_FiniteBirationalNear_main
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_FiniteDVRValuation_main
import Theorems.hex_56.hex_c4.Thm_GlobalTheory_FiniteFieldCountEstimate_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_FiniteImage_main
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_FiniteOnePoint_main
import Theorems.hex_04.hex_3c.Thm_GlobalTheory_FiniteTorsLift_main
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_49.hex_55.Thm_GlobalTheory_FormalExt_main
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_0a.hex_16.Thm_GlobalTheory_FullExtend_main
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_71.hex_fc.Thm_GlobalTheory_GBasis_main
import Theorems.hex_89.hex_ef.Thm_GlobalTheory_GenericExt_main
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_GenericExtend_eq_of_valR_eq
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_20.hex_80.Thm_GlobalTheory_GoodReductionUnif_main
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_db.hex_68.Thm_GlobalTheory_GradedPieces_basis_map
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_IntegralCombination_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_67.hex_0d.Thm_GlobalTheory_IotaInj_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_df.hex_ae.Thm_GlobalTheory_IsoLimitIdeal_main
import Theorems.hex_04.hex_91.Thm_GlobalTheory_IsoLimit_main
import Theorems.hex_32.hex_f2.Thm_GlobalTheory_KSUniq_exists_polAV_interior
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_KSUniq_pull_diff
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_KS_DlogPol_dlog_independent
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_KS_ProdLift_main
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_KS_SquareField_main
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_45.hex_16.Thm_GlobalTheory_KeyIota_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_KeyOnPol_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_52.hex_09.Thm_GlobalTheory_LabelsAgree_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_LevelVanishing_main
import Theorems.hex_3d.hex_8a.Thm_GlobalTheory_LiePull_lieBasis_of_tanBasis
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LocTriv_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_24.hex_71.Thm_GlobalTheory_LocalWeightUnits_main
import Theorems.hex_2a.hex_19.Thm_GlobalTheory_LogKS_dense_interior
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_e9.hex_8a.Thm_GlobalTheory_MatchTerm_main
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_ModelSum_isReduced_of_isNormalScheme
import Theorems.hex_a1.hex_1c.Thm_GlobalTheory_MulSupp_main
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_MultiplicativeTorusSetting_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_30.hex_64.Thm_GlobalTheory_NearFibreIso_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_2f.hex_a2.Thm_GlobalTheory_NonzeroClosedFibre_main
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_NormValuation_main
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_NotLeSqSup_main
import Theorems.hex_9e.hex_4e.Thm_GlobalTheory_NullExp_main
import Theorems.hex_fb.hex_9c.Thm_GlobalTheory_OneBasis_AdaptedFamily_main
import Theorems.hex_91.hex_4f.Thm_GlobalTheory_OneBasis_Calc_main
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_OneBasis_ModelBasis_main
import Theorems.hex_2a.hex_0b.Thm_GlobalTheory_OneBasis_UnifLoc_main
import Theorems.hex_df.hex_3c.Thm_GlobalTheory_PELOfUnif_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_PhiValue_main
import Theorems.hex_a6.hex_2e.Thm_GlobalTheory_PointLawsEdge_main
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_29.hex_03.Thm_GlobalTheory_PowerPullback_main
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_PowerTangent_main
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_PsiQuadratic_main
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_PsiScalUnit_main
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_0f.hex_60.Thm_GlobalTheory_PullGenG_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_PullbackValuation_main
import Theorems.hex_2d.hex_ea.Thm_GlobalTheory_QBox_main
import Theorems.hex_bb.hex_ef.Thm_GlobalTheory_QuasiAffineTorus_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_b7.hex_a9.Thm_GlobalTheory_RationalIntegralCoordinates_main
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_2b.hex_87.Thm_GlobalTheory_SS_OrdTwist_main
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_93.hex_d8.Thm_GlobalTheory_SatLin_main
import Theorems.hex_e9.hex_06.Thm_GlobalTheory_SaturatedNotDvd_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a9.hex_69.Thm_GlobalTheory_SecSpread_main
import Theorems.hex_8f.hex_58.Thm_GlobalTheory_SectionsDescent_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_34.hex_c2.Thm_GlobalTheory_SemiAbelianDescent_main
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_b0.hex_58.Thm_GlobalTheory_ShFam_TieUp_main
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_84.hex_80.Thm_GlobalTheory_SmoothLimit_main
import Theorems.hex_dd.hex_48.Thm_GlobalTheory_SmoothLocusBaseChange_main
import Theorems.hex_be.hex_a1.Thm_GlobalTheory_SmoothNilLift_main
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_32.hex_2e.Thm_GlobalTheory_SplitChartsField_main
import Theorems.hex_62.hex_95.Thm_GlobalTheory_SpreadLevel_main
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_81.hex_53.Thm_GlobalTheory_TauValues_main
import Theorems.hex_fc.hex_f6.Thm_GlobalTheory_TestValuation_main
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_1b.hex_3d.Thm_GlobalTheory_ThetaEigen_main
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_aa.hex_5e.Thm_GlobalTheory_ThetaIrred_main
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_81.hex_e8.Thm_GlobalTheory_TorusLift_main
import Theorems.hex_8e.hex_34.Thm_GlobalTheory_TorusModel_main
import Theorems.hex_05.hex_fd.Thm_GlobalTheory_TorusQuotLift_main
import Theorems.hex_f0.hex_20.Thm_GlobalTheory_TorusQuotientGlue_main
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_UT_EndBaseChange_main
import Theorems.hex_49.hex_5a.Thm_GlobalTheory_UT_EndTors_main
import Theorems.hex_c4.hex_95.Thm_GlobalTheory_UT_OLinEnd_main
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_UT_OLinTors_main
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1b.hex_35.Thm_GlobalTheory_UT_PrimPull_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_b5.hex_e8.Thm_GlobalTheory_UT_SmallPoint_main
import Theorems.hex_f3.hex_7e.Thm_GlobalTheory_UT_SmallZero_main
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_e8.hex_92.Thm_GlobalTheory_UT_ThetaConstVal_main
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_UT_TxVal_main
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_UU_BoxSec_main
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_UU_Eqv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_ca.hex_e3.Thm_GlobalTheory_UU_FESection_main
import Theorems.hex_93.hex_43.Thm_GlobalTheory_UU_IntGen_main
import Theorems.hex_0b.hex_e5.Thm_GlobalTheory_UU_PointImage_main
import Theorems.hex_76.hex_92.Thm_GlobalTheory_UU_RedAdd_main
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_UU_RedOnto_main
import Theorems.hex_e0.hex_e2.Thm_GlobalTheory_UU_SchurConst_main
import Theorems.hex_87.hex_e1.Thm_GlobalTheory_UU_TorPtEx_main
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_UU_Transl_main
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_UU_Weight_main
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_6d.hex_3a.Thm_GlobalTheory_UnitBallVal_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2a.hex_48.Thm_GlobalTheory_WeightTwo_main
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bc.hex_d3.Thm_GlobalTheory_ZH_LabelKernel_main
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_ZH_SeriesAtPoint_main
import Theorems.hex_81.hex_d9.Thm_GlobalTheory_ZH_SeriesProd_main
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_ZH_Shift_main
import Theorems.hex_be.hex_75.Thm_GlobalTheory_ZH_TestVal_main
import Theorems.hex_9a.hex_9c.Thm_GlobalTheory_ZH_TorusVal_main
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_34.Thm_GlobalTheory_ZH_ValLat_main
import Theorems.hex_65.hex_6f.Thm_GlobalTheory_ZH_WeightBound_main
import Theorems.hex_90.hex_9f.Thm_GlobalTheory_ZH_WeightZeroUnit_main
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_8c.hex_c8.Thm_PI_HtGenericPt_Pf_main
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSUniq
variable {K : Type} [Field K]
namespace GlobalTheory.KSUniq
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)), 1 ≤ Dw.p + Dw.q → SmoothOfRelativeDimension Dw.dim (genStr Y) → ReciprocityTheory.AnForm.R.FinalTheorems.Snc (genBdIdeal Y) → (∀ x ∈ genBd Y, IsClosed ({x} : Set (gen Y)) → HasRigidChart Y x) → ∀ (U : Y.X.affineOpens) (n : ℕ) (v : Fin n → (Sp (DualNumber Γ(Y.X, U.1)) ⟶ Y.t.G.left)) (A : 𝓞 E → Matrix (Fin n) (Fin n) Γ(Y.X, U.1)), (∀ i, IsTanAtG Y.t (chart U) (v i)) → (∀ w, IsTanAtG Y.t (chart U) w → ∃! cf : Fin n → Γ(Y.X, U.1), IsCombAtG Y.t (chart U) v cf w) → (∀ a i, IsCombAtG Y.t (chart U) v (A a i) (v i ≫ (Y.t.act.act a).left)) → ∀ (D : logDer Y.s (Scheme.IdealSheafData.vanishingIdeal (interior Y).compl) U) (Θ Θ' : Matrix (Fin n) (Fin n) Γ(Y.X, U.1)), IsKS Y.t (interior Y) U v D.1 Θ → IsKS Y.t (interior Y) U v D.1 Θ' → Θ = Θ' := by
  intro E _ _ _ H Dw l Xo c Y _ _ _ _ U n v A hv hb hA D Θ Θ' hK hK'
  haveI : IsReduced Y.X := GlobalTheory.Coisotropic.isReduced_of_isNormalScheme Y.normal
  have key : ∀ {K : Type} [Field K] (x0 : Sp K ⟶ Y.X) (hU : ⊤ ≤ x0 ⁻¹ᵁ U.1), ⊤ ≤ x0 ⁻¹ᵁ interior Y →
      ∀ a b, GlobalTheory.FlagMod.ev x0 U.1 hU (Θ a b) = GlobalTheory.FlagMod.ev x0 U.1 hU (Θ' a b) := by
    intro K _ x0 hU hV a b
    obtain ⟨P₀, θm, hpb, hiso⟩ := exists_polAV_interior Y x0 hV
    haveI : IsCommMonObj P₀.A := P₀.isAb.comm
    have hx : spMap (GlobalTheory.FlagMod.ev x0 U.1 hU) ≫ chart U = x0 := GlobalTheory.FlagMod.spMap_ev x0 U.2 hU
    have hv' := fun i => GlobalTheory.LieMet.isTan_map (GlobalTheory.FlagMod.ev x0 U.1 hU) hx (hv i)
    have hb' := GlobalTheory.GradedPieces.basis_map (GlobalTheory.FlagMod.ev x0 U.1 hU) hx hv hb
    obtain ⟨u, hu, hu'⟩ := GlobalTheory.LiePull.lieBasis_of_tanBasis Y.t x0 P₀.A θm hpb _ hv' hb'
    choose dd hdd using fun a => (GlobalTheory.KS.InvField.main K P₀.A (u a) (hu.1 a)).1
    obtain ⟨⟨φ, hφ⟩, -⟩ := GlobalTheory.KS.DlogPol.dlog_independent K P₀ n u dd hu hdd _ θm Y.t.PP.L Y.t.PP.isLB hiso
    obtain ⟨J, W, j, d, hcov, hWj, hf, hl, hdiff⟩ := hK
    obtain ⟨J', W', j', d', hcov', hWj', hf', hl', hdiff'⟩ := hK'
    have hP := pull_diff Y.t (interior Y) U v hv Θ W j d hWj hdiff x0 hU P₀.A θm hpb u hu' dd hdd φ hφ
    have hP' := pull_diff Y.t (interior Y) U v hv Θ' W' j' d' hWj' hdiff' x0 hU P₀.A θm hpb u hu' dd hdd φ hφ
    have hWU : ∀ i, W i ≤ Y.t.G.hom ⁻¹ᵁ U.1 := fun i p hp => by
      have : p ∈ Y.t.G.hom ⁻¹ᵁ (U.1 ⊓ interior Y) := hcov ▸ (le_iSup W i) hp
      exact this.1
    have hWU' : ∀ i, W' i ≤ Y.t.G.hom ⁻¹ᵁ U.1 := fun i p hp => by
      have : p ∈ Y.t.G.hom ⁻¹ᵁ (U.1 ⊓ interior Y) := hcov' ▸ (le_iSup W' i) hp
      exact this.1
    have hfib : ∀ z, Y.t.G.hom (θm z) ∈ U.1 ⊓ interior Y := fun z => by
      rw [← Scheme.Hom.comp_apply, hpb.1.w, Scheme.Hom.comp_apply]
      exact ⟨hU (Set.mem_univ _), hV (Set.mem_univ _)⟩
    have hcv : ∀ z, ∃ i, θm z ∈ W i := fun z => by
      have h2 : θm z ∈ ⨆ i, W i := by rw [hcov]; exact hfib z
      exact TopologicalSpace.Opens.mem_iSup.1 h2
    have hcv' : ∀ z, ∃ i, θm z ∈ W' i := fun z => by
      have h2 : θm z ∈ ⨆ i, W' i := by rw [hcov']; exact hfib z
      exact TopologicalSpace.Opens.mem_iSup.1 h2
    have := theta_eq_fibre P₀ u hu dd hdd Y.t.G.hom x0 θm hpb.1 U.2 Y.t.PP.L Y.t.PP.isLB hiso _
      (Matrix.of fun a b => GlobalTheory.FlagMod.ev x0 U.1 hU (Θ a b)) (Matrix.of fun a b => GlobalTheory.FlagMod.ev x0 U.1 hU (Θ' a b))
      W W' j j' d d' hWU hWU' hWj hWj' hcv hcv' hf hf' hl hl' φ hφ hP hP'
    exact congrFun (congrFun this a) b
  refine Matrix.ext fun a b => eq_of_resG_eq_of_dense (V := interior Y) (dense_interior Y) _ _ ?_
  refine GlobalTheory.GenericExtend.eq_of_valR_eq fun x hx => ⟨Y.X.residueField x, inferInstance,
    Y.X.fromSpecResidueField x, fun o => Scheme.fromSpecResidueField_apply x o, ?_⟩
  have ho : ∀ o, (Y.X.fromSpecResidueField x : Sp (Y.X.residueField x) ⟶ Y.X) o = x :=
    fun o => Scheme.fromSpecResidueField_apply x o
  generalize (Y.X.fromSpecResidueField x : Sp (Y.X.residueField x) ⟶ Y.X) = h at ho
  have hU : ⊤ ≤ h ⁻¹ᵁ U.1 := fun o _ => show h o ∈ U.1 by rw [ho]; exact hx.1
  have hV : ⊤ ≤ h ⁻¹ᵁ interior Y := fun o _ => show h o ∈ interior Y by rw [ho]; exact hx.2
  have hUV : ⊤ ≤ h ⁻¹ᵁ (U.1 ⊓ interior Y) := fun o _ => show h o ∈ U.1 ⊓ interior Y by rw [ho]; exact hx
  exact (GlobalTheory.CechKS.valR_resG h _ hUV _).trans ((GlobalTheory.CechKS.valR_eq_ev _ _ hU _).trans ((key h hU hV a b).trans
    ((GlobalTheory.CechKS.valR_eq_ev _ _ hU _).symm.trans (GlobalTheory.CechKS.valR_resG h _ hUV _).symm)))
end GlobalTheory.KSUniq
