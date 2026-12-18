-- Prove2me | solution 1 for UpperTheory.Cb.exists_chart_lift_of_finite_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:57:17.969243+00:00
-- url     : https://prove2.me/submissions/ff2c8ad3-637d-455a-8bde-34a9d34f6a82

import Mathlib
import Definitions.hex_b0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Edge1
import Definitions.hex_0b.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PActsLin
import Definitions.hex_76.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ChineseRemainderFiniteCover
import Definitions.hex_af.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulActionInclusion
import Definitions.hex_67.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PColQEx
import Definitions.hex_ba.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_SmRangeCongr
import Definitions.hex_bf.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeSignEmb
import Definitions.hex_33.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDtBasic
import Definitions.hex_89.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDtPull
import Definitions.hex_9c.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDualForm
import Definitions.hex_a7.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeB
import Definitions.hex_1e.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeInj
import Definitions.hex_8e.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeRel
import Definitions.hex_01.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceEqZeroOfBot
import Definitions.hex_43.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PFieldLe
import Definitions.hex_95.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PFixLoc
import Definitions.hex_f4.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FixZOf
import Definitions.hex_00.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FiltrationBoundaryCriterionOfWdBasic
import Definitions.hex_33.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FiltrationCocycleLiftCriterionOfWdBasic
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PullbackKahlerOmegaBounded
import Definitions.hex_84.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PGoodZ
import Definitions.hex_3f.hex_77.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdApply
import Definitions.hex_41.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RatioMemRB
import Definitions.hex_f2.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IdJCriterion
import Definitions.hex_ae.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PIdVal
import Definitions.hex_87.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_EuclideanHeightMul
import Definitions.hex_dd.hex_de.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulExactWeaklyRegular
import Definitions.hex_b7.hex_10.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulTwoExactOfGl2
import Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulTwoInjectiveOfGl1
import Definitions.hex_76.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WeightInverseContinuity
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KSubOf
import Definitions.hex_d8.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKapInd
import Definitions.hex_12.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TmulMemTensorRing
import Definitions.hex_93.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKunDec
import Definitions.hex_c2.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PoincareLelong
import Definitions.hex_44.hex_da.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProjectiveLineTwo
import Definitions.hex_ca.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLCupRel
import Definitions.hex_60.hex_34.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ExistsPt
import Definitions.hex_0c.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MemOmAIff
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLatOm
import Definitions.hex_f3.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MapUnitEq
import Definitions.hex_2f.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocEq
import Definitions.hex_d8.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocForms
import Definitions.hex_32.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocMax
import Definitions.hex_d0.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocOne
import Definitions.hex_0b.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocReg
import Definitions.hex_b4.hex_91.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdUniImpliesMJ
import Definitions.hex_5f.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PMinorSum
import Definitions.hex_ca.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PMuSpan
import Definitions.hex_4b.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_POmLoc
import Definitions.hex_4f.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeDifferentialIdentityApply
import Definitions.hex_e6.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProductCupOfSystem
import Definitions.hex_97.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdOneApply
import Definitions.hex_1a.hex_be.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPLift
import Definitions.hex_67.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPTheta
import Definitions.hex_39.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PrBOf
import Definitions.hex_92.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IntegralClosureMonoSubset
import Definitions.hex_a9.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ValuationMulBis
import Definitions.hex_7c.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RCupOf
import Definitions.hex_39.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRCupTop
import Definitions.hex_e1.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_UnscUnscInv
import Definitions.hex_27.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRestrictionTraceDegreeOne
import Definitions.hex_ea.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRYBasic
import Definitions.hex_31.hex_41.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IntegralClosureFiniteGenerated
import Definitions.hex_f2.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceMemRB
import Definitions.hex_96.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRegulatorTrivialCase
import Definitions.hex_66.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRegLat
import Definitions.hex_0a.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PResVal
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRowEx
import Definitions.hex_b3.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSubQEx
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSysBasic
import Definitions.hex_c7.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CoordinateSystemDegreeOneOfUniversalDerivation
import Definitions.hex_eb.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CoordinateSystemDegreeTwoOfUniversalDerivation
import Definitions.hex_69.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSysOk
import Definitions.hex_bc.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RowMuNull
import Definitions.hex_fe.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PThMuLat
import Definitions.hex_84.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MemUniInr
import Definitions.hex_a7.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrLin
import Definitions.hex_1f.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrTop
import Definitions.hex_19.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrVal
import Definitions.hex_01.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PValBasic
import Definitions.hex_d1.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PullbackKahlerDegree
import Definitions.hex_64.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdBasic
import Definitions.hex_1e.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdUni
import Definitions.hex_13.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_YbValTensor
import Definitions.hex_91.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCmpG
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCmpT
import Definitions.hex_75.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCols
import Definitions.hex_00.hex_87.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ExistsInv
import Definitions.hex_ec.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYMain
import Definitions.hex_46.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeltaConst
import Definitions.hex_0e.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ZActionCriterion
import Definitions.hex_42.hex_0a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MinorsCocycle
import Definitions.hex_0c.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ImgTransInlE
import Definitions.hex_bf.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PowMulMem
import Definitions.hex_7c.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CechZero
import Definitions.hex_96.hex_39.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsChartLiftOfFiniteCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_eb.hex_9a.Thm_UpperTheory_Gal_productCup_of_system_actsLin_of
import Theorems.hex_92.hex_d9.Thm_UpperTheory_Gal_productCup_of_system_cRT_of
import Theorems.hex_98.hex_0d.Thm_UpperTheory_Gal_productCup_of_system_colP_of
import Theorems.hex_94.hex_62.Thm_UpperTheory_Gal_productCup_of_system_colQEx_of
import Theorems.hex_c4.hex_63.Thm_UpperTheory_Gal_productCup_of_system_colZ_of
import Theorems.hex_00.hex_7b.Thm_UpperTheory_Gal_productCup_of_system_coordinateSystem_degree_one_of_universalDerivation
import Theorems.hex_f0.hex_99.Thm_UpperTheory_Gal_productCup_of_system_coordinateSystem_degree_two_of_universalDerivation
import Theorems.hex_41.hex_5b.Thm_UpperTheory_Gal_productCup_of_system_deRhamRegulator_trivial_case
import Theorems.hex_5a.hex_4e.Thm_UpperTheory_Gal_productCup_of_system_deRham_restriction_trace_degree_one
import Theorems.hex_86.hex_dc.Thm_UpperTheory_Gal_productCup_of_system_det_of
import Theorems.hex_d3.hex_84.Thm_UpperTheory_Gal_productCup_of_system_dtBasic_of
import Theorems.hex_c5.hex_80.Thm_UpperTheory_Gal_productCup_of_system_dtPull_of
import Theorems.hex_50.hex_37.Thm_UpperTheory_Gal_productCup_of_system_dualForm_of
import Theorems.hex_41.hex_5a.Thm_UpperTheory_Gal_productCup_of_system_edgeB_of
import Theorems.hex_35.hex_c2.Thm_UpperTheory_Gal_productCup_of_system_edgeInj_of
import Theorems.hex_44.hex_70.Thm_UpperTheory_Gal_productCup_of_system_edgeRel_of
import Theorems.hex_8b.hex_f7.Thm_UpperTheory_Gal_productCup_of_system_field0_of
import Theorems.hex_69.hex_12.Thm_UpperTheory_Gal_productCup_of_system_fieldLe_of
import Theorems.hex_f5.hex_65.Thm_UpperTheory_Gal_productCup_of_system_filtrationBoundaryCriterion_of_wdBasic
import Theorems.hex_19.hex_67.Thm_UpperTheory_Gal_productCup_of_system_filtrationCocycleLiftCriterion_of_wdBasic
import Theorems.hex_bd.hex_98.Thm_UpperTheory_Gal_productCup_of_system_firstCohomologyBound_of_boundaryBound
import Theorems.hex_f6.hex_0a.Thm_UpperTheory_Gal_productCup_of_system_fixLoc_of
import Theorems.hex_af.hex_02.Thm_UpperTheory_Gal_productCup_of_system_fixZ_of
import Theorems.hex_17.hex_a0.Thm_UpperTheory_Gal_productCup_of_system_gMap_of
import Theorems.hex_95.hex_e2.Thm_UpperTheory_Gal_productCup_of_system_goodZ_of
import Theorems.hex_13.hex_a5.Thm_UpperTheory_Gal_productCup_of_system_htpy_of
import Theorems.hex_dc.hex_62.Thm_UpperTheory_Gal_productCup_of_system_idIJ_of
import Theorems.hex_d1.hex_3b.Thm_UpperTheory_Gal_productCup_of_system_idJ_of
import Theorems.hex_2d.hex_c5.Thm_UpperTheory_Gal_productCup_of_system_idVal_of
import Theorems.hex_91.hex_e3.Thm_UpperTheory_Gal_productCup_of_system_kSub_of
import Theorems.hex_6f.hex_38.Thm_UpperTheory_Gal_productCup_of_system_kapInd_of
import Theorems.hex_e2.hex_2d.Thm_UpperTheory_Gal_productCup_of_system_kernelZero_holds
import Theorems.hex_ff.hex_fe.Thm_UpperTheory_Gal_productCup_of_system_koszulExactBelowLengthOfWeaklyRegular_of_htpy
import Theorems.hex_89.hex_c4.Thm_UpperTheory_Gal_productCup_of_system_koszulThree_of_det
import Theorems.hex_9c.hex_df.Thm_UpperTheory_Gal_productCup_of_system_koszulTwoExact_of_gl2
import Theorems.hex_5f.hex_7c.Thm_UpperTheory_Gal_productCup_of_system_koszulTwoInjective_of_gl1
import Theorems.hex_c1.hex_63.Thm_UpperTheory_Gal_productCup_of_system_kunDec_of
import Theorems.hex_4d.hex_35.Thm_UpperTheory_Gal_productCup_of_system_lCupRel_of
import Theorems.hex_5b.hex_f0.Thm_UpperTheory_Gal_productCup_of_system_lG_of
import Theorems.hex_0a.hex_77.Thm_UpperTheory_Gal_productCup_of_system_latA_of
import Theorems.hex_90.hex_6d.Thm_UpperTheory_Gal_productCup_of_system_latOm_of
import Theorems.hex_1a.hex_7c.Thm_UpperTheory_Gal_productCup_of_system_locD_of
import Theorems.hex_76.hex_d0.Thm_UpperTheory_Gal_productCup_of_system_locEq_of
import Theorems.hex_00.hex_86.Thm_UpperTheory_Gal_productCup_of_system_locForms_of
import Theorems.hex_7e.hex_cb.Thm_UpperTheory_Gal_productCup_of_system_locMax_of
import Theorems.hex_55.hex_32.Thm_UpperTheory_Gal_productCup_of_system_locOne_of
import Theorems.hex_6b.hex_4e.Thm_UpperTheory_Gal_productCup_of_system_locReg_of
import Theorems.hex_a5.hex_e9.Thm_UpperTheory_Gal_productCup_of_system_localOne_of_gl1
import Theorems.hex_ea.hex_42.Thm_UpperTheory_Gal_productCup_of_system_localTwo_of_gl2
import Theorems.hex_f3.hex_e8.Thm_UpperTheory_Gal_productCup_of_system_mJ_of
import Theorems.hex_7b.hex_6a.Thm_UpperTheory_Gal_productCup_of_system_minorSum_of
import Theorems.hex_40.hex_57.Thm_UpperTheory_Gal_productCup_of_system_muSpan_of
import Theorems.hex_52.hex_8b.Thm_UpperTheory_Gal_productCup_of_system_omLoc_of
import Theorems.hex_6c.hex_5e.Thm_UpperTheory_Gal_productCup_of_system_pCmp_of
import Theorems.hex_28.hex_2d.Thm_UpperTheory_Gal_productCup_of_system_pCup_of
import Theorems.hex_59.hex_65.Thm_UpperTheory_Gal_productCup_of_system_pInt_of
import Theorems.hex_06.hex_49.Thm_UpperTheory_Gal_productCup_of_system_pLift_of
import Theorems.hex_09.hex_96.Thm_UpperTheory_Gal_productCup_of_system_pTheta_of
import Theorems.hex_47.hex_15.Thm_UpperTheory_Gal_productCup_of_system_prB_of
import Theorems.hex_b7.hex_7b.Thm_UpperTheory_Gal_productCup_of_system_ptG_of
import Theorems.hex_27.hex_e5.Thm_UpperTheory_Gal_productCup_of_system_ptT_of
import Theorems.hex_a1.hex_ff.Thm_UpperTheory_Gal_productCup_of_system_rCupTop_of
import Theorems.hex_e9.hex_fe.Thm_UpperTheory_Gal_productCup_of_system_rCup_of
import Theorems.hex_c6.hex_4a.Thm_UpperTheory_Gal_productCup_of_system_rS_of
import Theorems.hex_59.hex_a9.Thm_UpperTheory_Gal_productCup_of_system_rYBasic_of
import Theorems.hex_1a.hex_e9.Thm_UpperTheory_Gal_productCup_of_system_rYFT_of
import Theorems.hex_e0.hex_c6.Thm_UpperTheory_Gal_productCup_of_system_redK_of
import Theorems.hex_12.hex_51.Thm_UpperTheory_Gal_productCup_of_system_regLat_of
import Theorems.hex_5d.hex_5e.Thm_UpperTheory_Gal_productCup_of_system_resVal_of
import Theorems.hex_ba.hex_06.Thm_UpperTheory_Gal_productCup_of_system_rowEx_of
import Theorems.hex_e9.hex_16.Thm_UpperTheory_Gal_productCup_of_system_subQEx_of
import Theorems.hex_45.hex_ac.Thm_UpperTheory_Gal_productCup_of_system_sysBasic_of
import Theorems.hex_87.hex_8b.Thm_UpperTheory_Gal_productCup_of_system_sysOk_of
import Theorems.hex_b2.hex_b2.Thm_UpperTheory_Gal_productCup_of_system_thMuLat_of
import Theorems.hex_41.hex_79.Thm_UpperTheory_Gal_productCup_of_system_thMu_of
import Theorems.hex_2d.hex_dc.Thm_UpperTheory_Gal_productCup_of_system_thT_of
import Theorems.hex_d4.hex_ad.Thm_UpperTheory_Gal_productCup_of_system_trLin_of
import Theorems.hex_f2.hex_d2.Thm_UpperTheory_Gal_productCup_of_system_trTop_of
import Theorems.hex_8a.hex_53.Thm_UpperTheory_Gal_productCup_of_system_trVal_of
import Theorems.hex_87.hex_2d.Thm_UpperTheory_Gal_productCup_of_system_valBasic_of
import Theorems.hex_db.hex_68.Thm_UpperTheory_Gal_productCup_of_system_valG_of
import Theorems.hex_0c.hex_68.Thm_UpperTheory_Gal_productCup_of_system_wdBasic_of
import Theorems.hex_68.hex_fd.Thm_UpperTheory_Gal_productCup_of_system_wdUni_of
import Theorems.hex_36.hex_f7.Thm_UpperTheory_Gal_productCup_of_system_yBig_of
import Theorems.hex_12.hex_a3.Thm_UpperTheory_Gal_productCup_of_system_yCmpG_of
import Theorems.hex_93.hex_69.Thm_UpperTheory_Gal_productCup_of_system_yCmpT_of
import Theorems.hex_cd.hex_1b.Thm_UpperTheory_Gal_productCup_of_system_yCols_of
import Theorems.hex_30.hex_10.Thm_UpperTheory_Gal_productCup_of_system_yKE_of
import Theorems.hex_a0.hex_3e.Thm_UpperTheory_Gal_productCup_of_system_yMain_of
import Theorems.hex_ed.hex_14.Thm_UpperTheory_Gal_productCup_of_system_yXi_of
import Theorems.hex_d7.hex_db.Thm_UpperTheory_Gal_productCup_of_system_zAct_of
import Theorems.hex_3f.hex_59.Thm_UpperTheory_Gal_productCup_of_system_zCol_of
import Theorems.hex_1a.hex_6c.Thm_UpperTheory_Gal_productCup_of_system_zEx_of
import Theorems.hex_ab.hex_7e.Thm_UpperTheory_Gal_productCup_of_system_zFam_of
import Theorems.hex_f0.hex_f8.Thm_UpperTheory_Gal_productCup_of_system_zId_of
import Theorems.hex_34.hex_c8.Thm_UpperTheory_Reformulated_B_KoszulComplexHomotopy_koszulExactBelowLengthOfWeaklyRegular_of_htpy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
private theorem field0 : UpperTheory.Gal.productCup_of_system.Field0 := by
  have hZFam : UpperTheory.Gal.productCup_of_system.ZFam := UpperTheory.Gal.productCup_of_system.zFam_of
  have hLatOm : UpperTheory.Gal.productCup_of_system.LatOm := UpperTheory.Gal.productCup_of_system.latOm_of
  have hLatA : UpperTheory.Gal.productCup_of_system.LatA := UpperTheory.Gal.productCup_of_system.latA_of
  have hDualForm : UpperTheory.Gal.productCup_of_system.DualForm := UpperTheory.Gal.productCup_of_system.dualForm_of
  have hIdJ : UpperTheory.Gal.productCup_of_system.IdJ := UpperTheory.Gal.productCup_of_system.idJ_of hLatOm hLatA hDualForm
  have hActsLin : UpperTheory.Gal.productCup_of_system.ActsLin := UpperTheory.Gal.productCup_of_system.actsLin_of
  have hGoodZ : UpperTheory.Gal.productCup_of_system.GoodZ := UpperTheory.Gal.productCup_of_system.goodZ_of
  have hIdIJ : UpperTheory.Gal.productCup_of_system.IdIJ := UpperTheory.Gal.productCup_of_system.idIJ_of hIdJ hActsLin hGoodZ
  have hReg0 : UpperTheory.Gal.productCup_of_system.Reg0 := UpperTheory.Gal.productCup_of_system.deRhamRegulator_trivial_case
  have hKer0 : UpperTheory.Gal.productCup_of_system.Ker0 := UpperTheory.Gal.productCup_of_system.kernelZero_holds
  have hRegLat : UpperTheory.Gal.productCup_of_system.RegLat := UpperTheory.Gal.productCup_of_system.regLat_of hReg0 hKer0
  have hHtpy : UpperTheory.Gal.productCup_of_system.Htpy := UpperTheory.Gal.productCup_of_system.htpy_of
  have hK1Mod : UpperTheory.Gal.productCup_of_system.KoszulExactBelowLengthOfWeaklyRegular := UpperTheory.Gal.productCup_of_system.koszulExactBelowLengthOfWeaklyRegular_of_htpy hHtpy
  have hK1 : UpperTheory.Gal.productCup_of_system.K1 := UpperTheory.Gal.productCup_of_system.firstCohomologyBound_of_boundaryBound hK1Mod
  have hRS : UpperTheory.Gal.productCup_of_system.RS := UpperTheory.Gal.productCup_of_system.rS_of
  have hLocD : UpperTheory.Gal.productCup_of_system.LocD := UpperTheory.Gal.productCup_of_system.locD_of hRS hHtpy
  have hColZ : UpperTheory.Gal.productCup_of_system.ColZ := UpperTheory.Gal.productCup_of_system.colZ_of hRegLat hLatOm hDualForm hK1 hLocD hGoodZ
  have hWdBasic : UpperTheory.Gal.productCup_of_system.WdBasic := UpperTheory.Gal.productCup_of_system.wdBasic_of
  have hGL2 : UpperTheory.Gal.productCup_of_system.FiltrationCocycleLiftCriterion := UpperTheory.Gal.productCup_of_system.filtrationCocycleLiftCriterion_of_wdBasic hWdBasic
  have hSubQEx : UpperTheory.Gal.productCup_of_system.SubQEx := UpperTheory.Gal.productCup_of_system.subQEx_of hRS hWdBasic
  have hK2Ex : UpperTheory.Gal.productCup_of_system.KoszulCocycleExistsWithPrescribedComponent := UpperTheory.Gal.productCup_of_system.koszulTwoExact_of_gl2 hGL2 hSubQEx
  have hGL1 : UpperTheory.Gal.productCup_of_system.FiltrationBoundaryCriterion := UpperTheory.Gal.productCup_of_system.filtrationBoundaryCriterion_of_wdBasic hWdBasic
  have hK2Inj : UpperTheory.Gal.productCup_of_system.KoszulBoundaryOfComponentMemIdeal := UpperTheory.Gal.productCup_of_system.koszulTwoInjective_of_gl1 hGL1 hSubQEx
  have hKSub : UpperTheory.Gal.productCup_of_system.KSub := UpperTheory.Gal.productCup_of_system.kSub_of hGL1 hSubQEx
  have hDet : UpperTheory.Gal.productCup_of_system.Det := UpperTheory.Gal.productCup_of_system.det_of
  have hThMu : UpperTheory.Gal.productCup_of_system.ThMu := UpperTheory.Gal.productCup_of_system.thMu_of hDet
  have hThMuLat : UpperTheory.Gal.productCup_of_system.ThMuLat := UpperTheory.Gal.productCup_of_system.thMuLat_of
  have hMuSpan : UpperTheory.Gal.productCup_of_system.MuSpan := UpperTheory.Gal.productCup_of_system.muSpan_of
  have hWdUni : UpperTheory.Gal.productCup_of_system.WdUni := UpperTheory.Gal.productCup_of_system.wdUni_of
  have hKapInd : UpperTheory.Gal.productCup_of_system.KapInd := UpperTheory.Gal.productCup_of_system.kapInd_of hThMu hWdUni
  have hSysOk : UpperTheory.Gal.productCup_of_system.SysOk := UpperTheory.Gal.productCup_of_system.sysOk_of hWdUni
  have hZCol : UpperTheory.Gal.productCup_of_system.ZCol := UpperTheory.Gal.productCup_of_system.zCol_of hIdIJ hColZ hK2Ex hK2Inj hKSub hRS hThMu hThMuLat hMuSpan hKapInd hActsLin hSysOk hGoodZ hWdBasic hWdUni
  have hColQEx : UpperTheory.Gal.productCup_of_system.ColQEx := UpperTheory.Gal.productCup_of_system.colQEx_of hWdUni
  have hL2 : UpperTheory.Gal.productCup_of_system.L2 := UpperTheory.Gal.productCup_of_system.localTwo_of_gl2 hGL2 hColQEx hWdUni
  have hSysL2 : UpperTheory.Gal.productCup_of_system.CechKoszulSystemCocycleGluing := UpperTheory.Gal.productCup_of_system.coordinateSystem_degree_two_of_universalDerivation hL2 hSysOk hWdUni
  have hZEx : UpperTheory.Gal.productCup_of_system.ZEx := UpperTheory.Gal.productCup_of_system.zEx_of hZCol hColZ hSysL2 hK2Inj hKSub hRS hActsLin hSysOk hGoodZ hThMuLat
  have hRCup : UpperTheory.Gal.productCup_of_system.RCup := UpperTheory.Gal.productCup_of_system.rCup_of hWdUni
  have hSysBasic : UpperTheory.Gal.productCup_of_system.SysBasic := UpperTheory.Gal.productCup_of_system.sysBasic_of hWdUni hWdBasic
  have hPCup : UpperTheory.Gal.productCup_of_system.PCup := UpperTheory.Gal.productCup_of_system.pCup_of hRCup hSysBasic hSysOk hActsLin hGoodZ
  have hMJ : UpperTheory.Gal.productCup_of_system.MJ := UpperTheory.Gal.productCup_of_system.mJ_of hWdUni
  have hPTheta : UpperTheory.Gal.productCup_of_system.PTheta := UpperTheory.Gal.productCup_of_system.pTheta_of hMJ hThMu hThMuLat hKapInd hLatA hActsLin hGoodZ hSysBasic hSysOk
  have hPLift : UpperTheory.Gal.productCup_of_system.PLift := UpperTheory.Gal.productCup_of_system.pLift_of hThMu hThMuLat hKapInd hActsLin hLatA hGoodZ hSysOk hWdUni
  have hColP : UpperTheory.Gal.productCup_of_system.ColP := UpperTheory.Gal.productCup_of_system.colP_of hRegLat hLatOm hLatA hK1 hLocD hGoodZ
  have hL1 : UpperTheory.Gal.productCup_of_system.L1 := UpperTheory.Gal.productCup_of_system.localOne_of_gl1 hGL1 hColQEx hWdUni
  have hSysL1 : UpperTheory.Gal.productCup_of_system.CechKoszulSystemBoundaryCriterion := UpperTheory.Gal.productCup_of_system.coordinateSystem_degree_one_of_universalDerivation hL1 hSysOk hWdUni
  have hPCmp : UpperTheory.Gal.productCup_of_system.PCmp := UpperTheory.Gal.productCup_of_system.pCmp_of hPLift hColP hSysL1 hSysBasic hSysOk hK2Inj hKSub hRS hGoodZ hThMuLat hMuSpan hActsLin hWdUni
  have hPInt : UpperTheory.Gal.productCup_of_system.PInt := UpperTheory.Gal.productCup_of_system.pInt_of hWdUni hGoodZ
  have hEdgeRel : UpperTheory.Gal.productCup_of_system.EdgeRel := UpperTheory.Gal.productCup_of_system.edgeRel_of hWdUni
  have hZAct : UpperTheory.Gal.productCup_of_system.ZAct := UpperTheory.Gal.productCup_of_system.zAct_of hPCup hPTheta hPCmp hPInt hEdgeRel hSysBasic hGoodZ
  have hRCupTop : UpperTheory.Gal.productCup_of_system.RCupTop := UpperTheory.Gal.productCup_of_system.rCupTop_of hWdUni hGoodZ
  have hKunDec : UpperTheory.Gal.productCup_of_system.KunDec := UpperTheory.Gal.productCup_of_system.kunDec_of hWdUni
  have hZId : UpperTheory.Gal.productCup_of_system.ZId := UpperTheory.Gal.productCup_of_system.zId_of hZAct hRCupTop hKunDec hSysBasic hGoodZ
  have hPrB : UpperTheory.Gal.productCup_of_system.PrB := UpperTheory.Gal.productCup_of_system.prB_of hGoodZ
  have hValBasic : UpperTheory.Gal.productCup_of_system.ValBasic := UpperTheory.Gal.productCup_of_system.valBasic_of
  have hLocMax : UpperTheory.Gal.productCup_of_system.LocMax := UpperTheory.Gal.productCup_of_system.locMax_of hValBasic
  have hLocOne : UpperTheory.Gal.productCup_of_system.LocOne := UpperTheory.Gal.productCup_of_system.locOne_of hLocMax hValBasic
  have hLocForms : UpperTheory.Gal.productCup_of_system.LocForms := UpperTheory.Gal.productCup_of_system.locForms_of hLocOne
  have hDtBasic : UpperTheory.Gal.productCup_of_system.DtBasic := UpperTheory.Gal.productCup_of_system.dtBasic_of
  have hCRT : UpperTheory.Gal.productCup_of_system.CRT := UpperTheory.Gal.productCup_of_system.cRT_of
  have hRT1 : UpperTheory.Gal.productCup_of_system.ResidueOfTraceIsFiberSum := UpperTheory.Gal.productCup_of_system.deRham_restriction_trace_degree_one
  have hResVal : UpperTheory.Gal.productCup_of_system.ResVal := UpperTheory.Gal.productCup_of_system.resVal_of hValBasic
  have hTrVal : UpperTheory.Gal.productCup_of_system.TrVal := UpperTheory.Gal.productCup_of_system.trVal_of hRT1 hResVal hCRT hValBasic
  have hOmLoc : UpperTheory.Gal.productCup_of_system.OmLoc := UpperTheory.Gal.productCup_of_system.omLoc_of
  have hIdVal : UpperTheory.Gal.productCup_of_system.IdVal := UpperTheory.Gal.productCup_of_system.idVal_of hLocForms hDtBasic hCRT hTrVal hResVal hLatA hValBasic hOmLoc
  have hRedK : UpperTheory.Gal.productCup_of_system.RedK := UpperTheory.Gal.productCup_of_system.redK_of
  have hRYBasic : UpperTheory.Gal.productCup_of_system.RYBasic := UpperTheory.Gal.productCup_of_system.rYBasic_of
  have hFixZ : UpperTheory.Gal.productCup_of_system.FixZ := UpperTheory.Gal.productCup_of_system.fixZ_of hValBasic hRYBasic
  have hDtPull : UpperTheory.Gal.productCup_of_system.DtPull := UpperTheory.Gal.productCup_of_system.dtPull_of hLocOne hValBasic
  have hMinorSum : UpperTheory.Gal.productCup_of_system.MinorSum := UpperTheory.Gal.productCup_of_system.minorSum_of
  have hValG : UpperTheory.Gal.productCup_of_system.ValG := UpperTheory.Gal.productCup_of_system.valG_of hIdVal hRedK hFixZ hDtPull hMinorSum hDtBasic hValBasic
  have hLG : UpperTheory.Gal.productCup_of_system.LG := UpperTheory.Gal.productCup_of_system.lG_of
  have hRYFT : UpperTheory.Gal.productCup_of_system.RYFT := UpperTheory.Gal.productCup_of_system.rYFT_of
  have hLocReg : UpperTheory.Gal.productCup_of_system.LocReg := UpperTheory.Gal.productCup_of_system.locReg_of hLocForms hDtBasic hValBasic
  have hYKE : UpperTheory.Gal.productCup_of_system.YKE := UpperTheory.Gal.productCup_of_system.yKE_of hLG hOmLoc hRYFT hHtpy hK1 hLocReg hValBasic hRYBasic
  have hLocEq : UpperTheory.Gal.productCup_of_system.LocEq := UpperTheory.Gal.productCup_of_system.locEq_of hValBasic hRYBasic
  have hPtT : UpperTheory.Gal.productCup_of_system.PtT := UpperTheory.Gal.productCup_of_system.ptT_of hLocEq hValBasic hRYBasic
  have hPtG : UpperTheory.Gal.productCup_of_system.PtG := UpperTheory.Gal.productCup_of_system.ptG_of hLocEq hValBasic hRYBasic hPtT
  have hFixLoc : UpperTheory.Gal.productCup_of_system.FixLoc := UpperTheory.Gal.productCup_of_system.fixLoc_of hValBasic
  have hGMap : UpperTheory.Gal.productCup_of_system.GMap := UpperTheory.Gal.productCup_of_system.gMap_of hRYBasic hWdUni
  have hYCols : UpperTheory.Gal.productCup_of_system.YCols := UpperTheory.Gal.productCup_of_system.yCols_of hYKE hPtG hPtT hFixLoc hGMap hThMuLat hSysOk hRS hRYBasic
  have hYBig : UpperTheory.Gal.productCup_of_system.YBig := UpperTheory.Gal.productCup_of_system.yBig_of hYCols hYKE hK2Ex hSysL2 hSysOk hRS hPtT hLocMax hFixZ hGMap hDtBasic hValBasic hRYBasic hOmLoc
  have hThT : UpperTheory.Gal.productCup_of_system.ThT := UpperTheory.Gal.productCup_of_system.thT_of hDet
  have hYXi : UpperTheory.Gal.productCup_of_system.YXi := UpperTheory.Gal.productCup_of_system.yXi_of hMJ hThT hDtBasic hSysBasic hRYBasic hOmLoc
  have hYCmpT : UpperTheory.Gal.productCup_of_system.YCmpT := UpperTheory.Gal.productCup_of_system.yCmpT_of hYXi hYCols hYKE hPtT hSysL1 hSysBasic hSysOk hK2Inj hRS hLocMax hFixZ hValBasic hRYBasic hDtBasic hOmLoc
  have hK3 : UpperTheory.Gal.productCup_of_system.K3 := UpperTheory.Gal.productCup_of_system.koszulThree_of_det hDet hK2Inj hKSub hWdBasic
  have hYCmpG : UpperTheory.Gal.productCup_of_system.YCmpG := UpperTheory.Gal.productCup_of_system.yCmpG_of hYCols hYKE hPtG hFixLoc hK1 hK2Inj hK3 hLocReg hLocMax hLocForms hSysL1 hSysBasic hSysOk hRS hValBasic hRYBasic hOmLoc hWdUni
  have hYMain : UpperTheory.Gal.productCup_of_system.YMain := UpperTheory.Gal.productCup_of_system.yMain_of hValG hYBig hYCmpT hYCmpG hGMap hCRT hThMu hKapInd hActsLin hDtBasic hSysBasic hRYBasic hOmLoc hWdUni
  have hLCupRel : UpperTheory.Gal.productCup_of_system.LCupRel := UpperTheory.Gal.productCup_of_system.lCupRel_of hWdUni
  have hEdgeInj : UpperTheory.Gal.productCup_of_system.EdgeInj := UpperTheory.Gal.productCup_of_system.edgeInj_of hWdUni
  have hRowEx : UpperTheory.Gal.productCup_of_system.RowEx := UpperTheory.Gal.productCup_of_system.rowEx_of hLG hOmLoc hRYBasic hRYFT hValBasic hWdBasic
  have hEdgeB : UpperTheory.Gal.productCup_of_system.EdgeB := UpperTheory.Gal.productCup_of_system.edgeB_of hEdgeInj hRowEx hL1 hRYBasic hWdUni hWdBasic
  have hTrTop : UpperTheory.Gal.productCup_of_system.TrTop := UpperTheory.Gal.productCup_of_system.trTop_of
  have hTrLin : UpperTheory.Gal.productCup_of_system.TrLin := UpperTheory.Gal.productCup_of_system.trLin_of
  have hFieldLe : UpperTheory.Gal.productCup_of_system.FieldLe := UpperTheory.Gal.productCup_of_system.fieldLe_of hZFam hZEx hZId hPrB hYMain hGMap hLCupRel hEdgeB hTrTop hRT1 hTrLin hSysBasic hRYBasic hOmLoc
  have hField0 : UpperTheory.Gal.productCup_of_system.Field0 := UpperTheory.Gal.productCup_of_system.field0_of hFieldLe hValBasic
  exact hField0
end

set_option autoImplicit false
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
namespace UpperTheory.Cb
theorem _root_.solution :
    ∀ (d a : ℕ) (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K] [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K'] (x : Fin (d + 1) → F) (j2 : K →ₐ[ℂ] K'),
      IsFinCover ℂ K x → IsFinCover ℂ K' x →
      (∀ (i : Fin (d + 1)) (e : rB ℂ K' x {i} →ₐ[ℂ] ℂ), ∃ j : Fin (d + 1), ∀ v ∈ R2 x j2 {j}, ∃ (b : K') (hb : b ∈ rB ℂ K' x {i}), e ⟨b, hb⟩ ≠ 0 ∧ b * v ∈ rB ℂ K' x {i}) →
      IsReduced ((rB ℂ K' x {0}) ⧸ (Ideal.span (Set.range fun j : Fin d => (⟨_, tco_mem ℂ K' x j⟩ : rB ℂ K' x {0})))) →
      (∀ (i : Fin (d + 1)), i ≠ 0 → ∀ e : rB ℂ K' x {i} →ₐ[ℂ] ℂ, ¬ IsFix (rB ℂ K' x {i}) e j2 (rB ℂ K x {i})) →
      (∀ e : rB ℂ K' x {0} →ₐ[ℂ] ℂ, IsFix (rB ℂ K' x {0}) e j2 (rB ℂ K x {0}) → ∀ j : Fin d, e ⟨_, tco_mem ℂ K' x j⟩ = 0) →
      ∀ (Fx : Finset (fib ℂ K' x)), (∀ e : fib ℂ K' x, e ∈ Fx ↔ IsFix (rB ℂ K' x {0}) e.1 j2 (rB ℂ K x {0})) →
      (∀ e ∈ Fx, ∀ (b : K) (hb1 : algebraMap K K' b ∈ rB ℂ K' x {0}), b ∈ rB ℂ K x {0} → e.1 ⟨_, hb1⟩ = 0 →
        ∃ (c : K) (hc1 : algebraMap K K' c ∈ rB ℂ K' x {0}), c ∈ rB ℂ K x {0} ∧ e.1 ⟨_, hc1⟩ ≠ 0 ∧
          ∃ g : Fin d → K, (∀ l, g l ∈ rB ℂ K x {0}) ∧ c * b = ∑ l, g l * algebraMap F K (x l.succ / x 0)) →
      ∀ A : fib ℂ K' x → Matrix (Fin d) (Fin d) ℂ,
      (∀ e ∈ Fx, ∀ m : Fin d, ∃ (c : K') (hc : c ∈ rB ℂ K' x {0}) (g : Fin d → K') (hg : ∀ l, g l ∈ rB ℂ K' x {0}), e.1 ⟨c, hc⟩ ≠ 0 ∧
        c * j2 (algebraMap F K (x m.succ / x 0)) = ∑ l, g l * algebraMap F K' (x l.succ / x 0) ∧ ∀ l, e.1 ⟨g l, hg l⟩ = e.1 ⟨c, hc⟩ * A e m l) →
      (∀ e ∈ Fx, (1 - A e).det ≠ 0) →
      ∀ u : ∀ p : ℕ, (cech fun I => omB ℂ K (rB ℂ K x I) a).H p →ₗ[ℂ] (cech fun I => omB ℂ K (rB ℂ K x I) a).H p,
      (∀ (p : ℕ) (b : Finset (Fin (d + 1)) → DR ℂ K) (hb : b ∈ (cech fun I => omB ℂ K (rB ℂ K x I) a).Z p),
        ∃ bt ∈ (cech fun s : Finset (Fin (d + 1) ⊕ₗ Fin (d + 1)) => omB ℂ K' (RY x j2 (lft s) (rgt s)) a).Z p,
          (∀ J, bt (uni ∅ J) = pr2L j2 (b J)) ∧
          ∃ h : trC (k := ℂ) (K := K) (L := K') (fun I => bt (uni I ∅)) ∈ (cech fun I => omB ℂ K (rB ℂ K x I) a).Z p,
            u p (Submodule.Quotient.mk ⟨b, hb⟩) = Submodule.Quotient.mk ⟨_, h⟩) →
      (∀ p : ℕ, FiniteDimensional ℂ ((cech fun I => omB ℂ K (rB ℂ K x I) a).H p)) →
      ∑ p ∈ Finset.range (d + 1), (-1 : ℂ) ^ p * LinearMap.trace ℂ _ (u p) =
        ∑ e ∈ Fx, (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • (A e).map Polynomial.C)).coeff a / (1 - A e).det :=
  field0
end UpperTheory.Cb
