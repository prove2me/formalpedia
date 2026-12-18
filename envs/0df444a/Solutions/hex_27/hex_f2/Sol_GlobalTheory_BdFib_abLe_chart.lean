-- Prove2me | solution 1 for GlobalTheory.BdFib.abLe_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:05.60086+00:00
-- url     : https://prove2.me/submissions/18e83c0d-07cc-4189-a346-66ed8ccfe9ec

import Mathlib
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramPosSemidef
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_6a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordLat
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Definitions.hex_dd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBasisSmoothCommGroupSchemeField
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointTangentBaseChange
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegralChangeStatement
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamily
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubicalWeilPairingTorsionConstHolomorphicFamily
import Definitions.hex_d8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRiemannFormPeriodChartGenericFibre
import Definitions.hex_ff.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointDefinedOverNumberFieldStatement
import Definitions.hex_2a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointFibreOverNumberFieldStatement
import Definitions.hex_99.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibreOfNumberFieldPointStatement
import Definitions.hex_ac.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreChangeOfPolarizedFieldStatement
import Definitions.hex_8a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCharacterRankEqTorusRankStatement
import Definitions.hex_d5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelAfterExtensionStatement
import Definitions.hex_a7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelLocalizationTransferStatement
import Definitions.hex_04.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartTangentSurjectionStatement
import Definitions.hex_f6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependenceStatement
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianIntegralModelTangentStatement
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainFrameExtendsIntegrallyStatement
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralTangentCoefficientsIntegralStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLieBasisComparisonStatement
import Definitions.hex_83.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCoverTorusSplitStatement
import Definitions.hex_86.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEmbeddingClosedAllFibresStatement
import Definitions.hex_60.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionOpenLocusStatement
import Definitions.hex_fd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointLiftsAlongFiniteStatement
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundTorusPointsStatement
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormConjugatePointsStatement
import Definitions.hex_6a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizationAtPointStatement
import Definitions.hex_0a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBoundStatement
import Definitions.hex_05.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialMapHolomorphicUniformizationStatement
import Definitions.hex_99.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartDerivativeBoundStatement
import Definitions.hex_41.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeFieldUniformBase
import Theorems.hex_41.hex_ff.Thm_GlobalTheory_BdFib_eq_of_exp_eq
import Theorems.hex_45.hex_aa.Thm_GlobalTheory_BdFib_limit_mem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4b.hex_e0.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_ball_zero_iff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_83.hex_ed.Thm_GlobalTheory_AbDual_IsCorrForm_unique
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_ee.hex_63.Thm_GlobalTheory_AutFin_Acts_unique
import Theorems.hex_08.hex_6d.Thm_GlobalTheory_BdFib_AbLe_mono
import Theorems.hex_ba.hex_1a.Thm_GlobalTheory_BdFib_Large_and
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_d2.hex_6e.Thm_GlobalTheory_CatCoh_Desc_Glue_mono
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_CatCoh_Desc_Sep_mono
import Theorems.hex_4f.hex_f9.Thm_GlobalTheory_CatCoh_Desc_Van1_mono
import Theorems.hex_06.hex_67.Thm_GlobalTheory_CatCoh_Desc_Van2_mono
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_ClsVal_Cmp_ReadsAlg_mono
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ClsVal_Cmp_ValuesAlg_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_d8.hex_03.Thm_GlobalTheory_CompHt_IsImageDeg_unique
import Theorems.hex_41.hex_f5.Thm_GlobalTheory_CompHt_IsLimSlope_unique
import Theorems.hex_bf.hex_97.Thm_GlobalTheory_CompHt_LieTie_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_5e.hex_e5.Thm_GlobalTheory_ConstLie_Tr_smul
import Theorems.hex_41.hex_99.Thm_GlobalTheory_CovTop_Deep_Good_mono
import Theorems.hex_88.hex_57.Thm_GlobalTheory_CrysConn_IsConn_smul
import Theorems.hex_ba.hex_9e.Thm_GlobalTheory_CubeFib_CubeSer_unique
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_98.hex_88.Thm_GlobalTheory_EtaVal_Fib_SecTie_unique
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_40.hex_f0.Thm_GlobalTheory_ExtendLineBundle_eventually_mem
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_FibreUnif_unitOn_injective
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_e7.hex_9a.Thm_GlobalTheory_FlagTan_IsShift_unique
import Theorems.hex_1f.hex_36.Thm_GlobalTheory_FlagTan_IsVert_unique
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_c6.hex_9f.Thm_GlobalTheory_FullSiegel_unitOn_injective
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_72.hex_bf.Thm_GlobalTheory_GeomConn_ReadOn_eventually
import Theorems.hex_06.hex_8e.Thm_GlobalTheory_GeomConn_ReadOn_unique
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_GradedPieces_Diag_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_da.hex_eb.Thm_GlobalTheory_HermAdjoint_unitOn_injective
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_d0.hex_29.Thm_GlobalTheory_HolFibre_isHolTo_comp
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_e4.hex_62.Thm_GlobalTheory_HolPeriods_isHolTo_comp
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_HolTorsion_isHolTo_comp
import Theorems.hex_3e.hex_f7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DegreeAdditiveFrobenius_IsFiniteOfDegree_unique
import Theorems.hex_1f.hex_ac.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EqualVolumeMeanCorrection_IsSlope_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_0e.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_isHolTo_comp
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_20.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RamifiedCoverPairIsomorphism_IsShortRule_unique
import Theorems.hex_80.hex_fd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RamifiedPlacesSplitEigen_IsDetSection_smul
import Theorems.hex_4a.hex_31.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ReadingWithSpecialisation_IsModulus_unique
import Theorems.hex_98.hex_86.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TorusGraphMaps_PsiGenOn_mono
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_5d.hex_3d.Thm_GlobalTheory_IsSmoothBlowupSeq_mono
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f6.hex_01.Thm_GlobalTheory_KeyFam_SameLam_IsProd_unique
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_b1.hex_94.Thm_GlobalTheory_LevelFibre_unitOn_injective
import Theorems.hex_ce.hex_6f.Thm_GlobalTheory_LocLift_isHolTo_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4f.hex_a4.Thm_GlobalTheory_LocM_SameFlag_mono
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_LogDR_IsNabla_smul
import Theorems.hex_db.hex_cb.Thm_GlobalTheory_LogDR_IsNabla_unique
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_LogDescent_key
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_Mean4O_ObjOf_mono
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PointUnif_isHolTo_comp
import Theorems.hex_60.hex_08.Thm_GlobalTheory_PolFan_IsFine_smul
import Theorems.hex_92.hex_c7.Thm_GlobalTheory_PolFan_IsPolFan_mono
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_PolFan_NoSelfInt_mono
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_58.hex_21.Thm_GlobalTheory_ProjVar_Var_HasVal_unique
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_f1.hex_d0.Thm_GlobalTheory_RelExp_HolAt_eventually_mem
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_ShFam_Descent_BM_unique
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_9a.hex_21.Thm_GlobalTheory_ShFam_Hor_LogCh_Core_eq_of_exp_eq
import Theorems.hex_44.hex_1b.Thm_GlobalTheory_ShFam_Hor_LogCh_isLatFam_ker
import Theorems.hex_8c.hex_ca.Thm_GlobalTheory_ShFam_Hor_LogCh_pow_eq_one_of_map
import Theorems.hex_f9.hex_d4.Thm_GlobalTheory_ShFam_Hor_LogCh_unitOn_injective
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_a7.hex_fe.Thm_GlobalTheory_ShFam_Pad_IsBetti_unique
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9d.hex_0c.Thm_GlobalTheory_T_exponential_map_holomorphic_uniformization
import Theorems.hex_03.hex_c8.Thm_GlobalTheory_T_polydisc_uniform_hermitian_bound
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_TorsionGenerators_unitOn_injective
import Theorems.hex_98.hex_b3.Thm_GlobalTheory_TorsionGenus_unitOn_injective
import Theorems.hex_97.hex_4e.Thm_GlobalTheory_TorsionPairFam_cubWeil_const_of_isHolTo
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3b.hex_e2.Thm_GlobalTheory_TorusPart_IsSpec_unique
import Theorems.hex_44.hex_3c.Thm_GlobalTheory_TorusSpread_Near_and
import Theorems.hex_7c.hex_d3.Thm_GlobalTheory_TorusSpread_Near_mono
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_4d.hex_35.Thm_GlobalTheory_TrueCx_IsFlatSec_unique
import Theorems.hex_57.hex_73.Thm_GlobalTheory_TrueGeo_IsCutHerm_unique
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_VB_IsMaxSubDeg_unique
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_04.hex_6f.Thm_GlobalTheory_WeightScale_AddsByLaws_unique
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ZH_TorusPerp_unitOn_injective
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1f.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_unitOn_injective
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_1e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_comp
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BdFib
open GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram Filter
namespace GlobalTheory.BdFib
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
    {σ : c.F →+* ℂ} {y₀ : CxPts (genStr Z) σ} {n a : ℕ} (ha : a ≤ n) {g rk : ℕ}
    {τ₀ : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ} {B : Fin a → Matrix (Fin g) (Fin g) ℤ}
    {e : OpenPartialHomeomorph (CxPts (genStr Z) σ) (Fin n → ℂ)} {ex : ExpMaps Z σ g} {d : ℝ} {Dn : ℕ}
    (hP : IsPeriodChart rk τ₀ B) (hE : IsExpChart e ex) (hx₀ : y₀ ∈ e.source) (h0 : e y₀ = 0) (hd : 0 < d) (hD : 0 < Dn)
    (hin : ∀ x ∈ e.source, Inner x ↔ ∀ i : Fin a, e x (Fin.castLE ha i) ≠ 0)
    (hcl : ∀ x ∈ e.source, Inner x → (∀ (k : ℕ) (v w : Fin g → ℂ) (ζ : ℂˣ), 0 < k → ex x v = 1 → ex x w = 1 →
      (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * ((hermForm (((d : ℝ) : ℂ) • (hodgeGram ha τ₀ B (e x))⁻¹) v w).im : ℂ) / k) →
      GlobalTheory.UU.CubWeil Z.t.cub k (ex x ((k : ℂ)⁻¹ • v)) (ex x ((k : ℂ)⁻¹ • w)) (unitOn ζ)) ∧
      ∀ large₂ : Fin a → ℂ, (∀ i, Complex.exp (large₂ i) = e x (Fin.castLE ha i)) → ∀ m m' : Fin g → ℤ,
        ex x ((Dn : ℂ) • ((fun i => (m i : ℂ)) + period τ₀ B (e x) large₂ *ᵥ fun i => (m' i : ℂ))) = 1)
    (met : ∀ y : CxPts (genStr Z) σ, TanM (y.1 ≫ genι Z) Z.t.G →ₗ[ℂ] TanM (y.1 ≫ genι Z) Z.t.G →ₗ⋆[ℂ] ℂ)
    {U₁ : Set (CxPts (genStr Z) σ)} (hU₁ : U₁ ∈ 𝓝 y₀) {C₂ : ℝ}
    (hm : ∀ y ∈ U₁, ∀ (v : TanM (y.1 ≫ genι Z) Z.t.G) (w : Fin g → ℂ),
      IsDerivAt0 (fun u => (ex y u).left) w (tv v).left → ‖w‖ ^ 2 ≤ C₂ * (met y v v).re) :
    ∃ U ∈ 𝓝 y₀, ∃ C : ℝ, ∀ y ∈ U, AbLe (met y) C := by
  obtain ⟨ρ, C₁, hρ, hρ1, hC₁, hpure⟩ := GlobalTheory.T.polydisc_uniform_hermitian_bound n a g rk ha τ₀ B d Dn hP hd hD
  obtain ⟨htarget, -, -, hadd, hjoint, htan⟩ := hE
  have hsymm : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, e.symm z ∈ e.source := fun z hz => e.map_target (htarget ▸ hz)
  have hri : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, e (e.symm z) = z := fun z hz => e.right_inv (htarget ▸ hz)
  have hExpAt : ∀ y ∈ e.source, IsExpAt Z.t (y.1 ≫ genι Z) (ex y) := fun y hy =>
    ⟨hadd y hy, (htan y hy).1, (htan y hy).2⟩
  have hzero : ∀ y ∈ e.source, ex y 0 = 1 := fun y hy => by
    have := hadd y hy 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  have hHol : IsHolTo (Metric.ball (0 : Fin n → ℂ) 1 ×ˢ Set.univ)
      (fun zw : (Fin n → ℂ) × (Fin g → ℂ) => (ex (e.symm zw.1) zw.2).left) := htarget ▸ hjoint
  let K : (Fin n → ℂ) → Set (Fin g → ℂ) := fun z => {w | ex (e.symm z) w = 1}
  have hLF : IsLatFam (Metric.ball 0 1) K :=
    isLatFam_ker _ _ _ Z.t n g (Metric.ball 0 1) (fun z => (e.symm z).1 ≫ genι Z) (fun z => ex (e.symm z))
      Metric.isOpen_ball hHol fun z hz => hExpAt _ (hsymm z hz)
  have hinner : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, (∀ i, z (Fin.castLE ha i) ≠ 0) → Inner (e.symm z) :=
    fun z hz hnz => (hin _ (hsymm z hz)).2 fun i => by rw [hri z hz]; exact hnz i
  refine ⟨U₁ ∩ (e.source ∩ e ⁻¹' Metric.ball 0 ρ), inter_mem hU₁ (inter_mem (e.open_source.mem_nhds hx₀)
    ((e.continuousAt hx₀).preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hρ))), Real.pi * (C₁ * C₂), ?_⟩
  rintro y ⟨hy₁, hy₂, hy₃⟩
  obtain ⟨z₀, hz₀, rfl⟩ : ∃ z₀ ∈ Metric.ball (0 : Fin n → ℂ) ρ, e.symm z₀ = y := ⟨_, hy₃, e.left_inv hy₂⟩
  have hz₁ : z₀ ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.ball_subset_ball hρ1 hz₀
  intro φ m hφ n' hn' u Hm χ hA v v' W h₁ h₂
  have hslice : IsHolTo Set.univ (fun w => (ex (e.symm z₀) w).left) := by
    have := GlobalTheory.HolPeriods.isHolTo_comp (φ := fun w : Fin g → ℂ => (z₀, w)) hHol isOpen_univ
      ((differentiableOn_const z₀).prodMk differentiableOn_id) fun w _ => Set.mk_mem_prod hz₁ (Set.mem_univ w)
    exact this
  obtain ⟨π, p₁, p₂, p₃, p₄⟩ := GlobalTheory.T.exponential_map_holomorphic_uniformization _ _ _ Z.t _ g (ex (e.symm z₀)) (hExpAt _ hy₂) hslice φ m hφ n' hn' u Hm χ hA
  obtain ⟨w, hw, -⟩ := (htan _ hy₂).2 _ (isTan_tv v)
  obtain rfl := p₁ w v' W (h₁ ▸ hw) h₂
  have key := hpure z₀ (fun k => (pi_norm_lt_iff hρ).1 (mem_ball_zero_iff.1 hz₀) k) (K z₀) n' π Hm hA.1 hA.2.1 p₂ p₃ ?_ ?_ w
  · rw [_root_.mul_assoc, _root_.mul_assoc]
    exact mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left (hm _ hy₁ v w hw) hC₁)) Real.pi_pos.le
  · intro v₁ hv₁ v₂ hv₂
    obtain ⟨ζ₁, rfl, a₁, b₁⟩ := hLF.2.2.2 z₀ hz₁ v₁ hv₁
    obtain ⟨ζ₂, rfl, a₂, b₂⟩ := hLF.2.2.2 z₀ hz₁ v₂ hv₂
    refine ⟨ζ₁, ζ₂, a₁.continuousAt, a₂.continuousAt, rfl, rfl, ?_⟩
    have c₁ : ∀ᶠ z in 𝓝 z₀, ζ₁ z ∈ K z :=
      ((continuousAt_id.prodMk a₁.continuousAt).eventually b₁).mono fun z h => h.2 rfl
    have c₂ : ∀ᶠ z in 𝓝 z₀, ζ₂ z ∈ K z :=
      ((continuousAt_id.prodMk a₂.continuousAt).eventually b₂).mono fun z h => h.2 rfl
    obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.1 (((Metric.isOpen_ball.eventually_mem hz₁).and (c₁.and c₂)).and
      (a₁.eventually_analyticAt.and a₂.eventually_analyticAt))
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz hnz
    have hz' := (hB z hz).1.1
    refine eq_of_exp_eq fun k hk => ?_
    have hol : ∀ ζ : (Fin n → ℂ) → Fin g → ℂ, (∀ b ∈ Metric.ball z₀ δ, AnalyticAt ℂ ζ b) →
        IsHolTo (Metric.ball z₀ δ) fun b => (ex (e.symm b) ((k : ℂ)⁻¹ • ζ b)).left := fun ζ hζ => by
      have := GlobalTheory.HolPeriods.isHolTo_comp (φ := fun b => (b, (k : ℂ)⁻¹ • ζ b)) hHol Metric.isOpen_ball
        (differentiableOn_id.prodMk ((differentiableOn_const ((k : ℂ)⁻¹)).smul
          fun b hb => (hζ b hb).differentiableAt.differentiableWithinAt))
        fun b hb => Set.mk_mem_prod (hB b hb).1.1 (Set.mem_univ _)
      exact this
    have q₁ := GlobalTheory.TorsionPairFam.cubWeil_const_of_isHolTo Z.X Z.t.G Z.t.PP Z.t.cub n k (Metric.ball z₀ δ)
      (fun b => (e.symm b).1 ≫ genι Z) (fun b => ex (e.symm b) ((k : ℂ)⁻¹ • ζ₁ b))
      (fun b => ex (e.symm b) ((k : ℂ)⁻¹ • ζ₂ b)) (Units.mk0 _ (Complex.exp_ne_zero _)) z₀ z hk Metric.isOpen_ball
      (convex_ball z₀ δ).isPreconnected (hol ζ₁ fun b hb => (hB b hb).2.1) (hol ζ₂ fun b hb => (hB b hb).2.2)
      (fun b hb => ⟨pow_eq_one_of_map _ (hadd _ (hsymm _ (hB b hb).1.1)) (hzero _ (hsymm _ (hB b hb).1.1)) hk (hB b hb).1.2.1,
        pow_eq_one_of_map _ (hadd _ (hsymm _ (hB b hb).1.1)) (hzero _ (hsymm _ (hB b hb).1.1)) hk (hB b hb).1.2.2⟩)
      (Metric.mem_ball_self hδ) hz (p₄ k _ _ _ hk hv₁ hv₂ rfl)
    have q₂ := (hcl _ (hsymm z hz') (hinner z hz' hnz)).1 k _ _ (Units.mk0 _ (Complex.exp_ne_zero _)) hk
      (hB z hz).1.2.1 (hB z hz).1.2.2 rfl
    have q₃ := congrArg Units.val (unitOn_injective (q₂.unique q₁))
    rw [hri z hz'] at q₃
    exact q₃
  · refine ⟨fun i => Complex.log (z₀ (Fin.castLE ha i)), fun i hi => Complex.exp_log hi, fun m₁ m₂ hm₂ => ?_⟩
    refine limit_mem ha hP hLF Dn (fun z hz hnz large₂ hL m₁ m₂ => ?_) hz₁ m₁ m₂ hm₂
    have := (hcl _ (hsymm z hz) (hinner z hz hnz)).2 large₂ (by rw [hri z hz]; exact hL) m₁ m₂
    rwa [hri z hz] at this
end GlobalTheory.BdFib
