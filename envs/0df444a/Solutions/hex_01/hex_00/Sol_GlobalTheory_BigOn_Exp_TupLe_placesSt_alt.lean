-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TupLe.placesSt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:06:49.661211+00:00
-- url     : https://prove2.me/submissions/5cfe7ef8-960c-4c17-a7f5-c74ef58ee874

import Definitions.hex_e2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionGlobal
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_8e.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RealTwLe
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_f9.hex_13.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Links2OfRows
import Definitions.hex_c6.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PlacesSt
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_95.Thm_Formalism_CountingSumsFrames_ParamsIProof_half
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_df.hex_59.Thm_Formalism_ELL_CubeThreeAlt_pair
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a4.hex_46.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_half
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_ac.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_half
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_2d.hex_24.Thm_Formalism_GM_GammaExpansion_IsPD_mono
import Theorems.hex_ba.hex_18.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mono
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_73.hex_85.Thm_Formalism_HC_HasWindows_mono
import Theorems.hex_ea.hex_54.Thm_Formalism_HC_Level_FormBAt_mono
import Theorems.hex_f2.hex_59.Thm_Formalism_IndefR_CxPass_Sand_IsPr_mono
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_70.hex_df.Thm_Formalism_L2_DIV_conjPl_conjPl
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_7a.hex_d4.Thm_Formalism_L2_NChoiceTied_mono
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_20.hex_1f.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_4c.hex_f9.Thm_Formalism_MainNotions_FamU_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_b1.hex_60.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ShortG_mono
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_8b.hex_d9.Thm_Formalism_MainNotions_JumpSetsAlt_S2_mono
import Theorems.hex_80.hex_ca.Thm_Formalism_MainNotions_LatticeVariant_chain
import Theorems.hex_f1.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1c.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_KGe_mono
import Theorems.hex_31.hex_be.Thm_Formalism_MainNotions_OrbitPlaces_VGe_mono
import Theorems.hex_65.hex_c9.Thm_Formalism_MainNotions_PDVN_IntAfter_mono
import Theorems.hex_cd.hex_fc.Thm_Formalism_MainNotions_Pk_EvD_mono
import Theorems.hex_a7.hex_b6.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_37.hex_9a.Thm_Formalism_MainNotions_WeightDegreeSizes_OrthoNormProductBound_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5c.hex_44.Thm_GlobalTheory_BigOn_Exp_TupLe_disjoint_conj
import Theorems.hex_e1.hex_20.Thm_GlobalTheory_BigOn_Exp_TupLe_idem_add_cA_eq
import Theorems.hex_fb.hex_31.Thm_GlobalTheory_BigOn_Exp_TupLe_lev_isConjPl_iff
import Theorems.hex_fd.hex_3c.Thm_GlobalTheory_BigOn_Exp_TupLe_mem_half_closure
import Theorems.hex_ce.hex_a8.Thm_GlobalTheory_BigOn_Exp_TupLe_not_mem_of_coprime
import Theorems.hex_a7.hex_2f.Thm_GlobalTheory_BigOn_Exp_placesAt
import Theorems.hex_5c.hex_ac.Thm_GlobalTheory_BigOn_PageNum_mono
import Theorems.hex_a1.hex_bf.Thm_GlobalTheory_BigOn_links2_of_rows_alt
import Theorems.hex_01.hex_2b.Thm_GlobalTheory_BlockComplement_AE_mono
import Theorems.hex_be.hex_83.Thm_GlobalTheory_CanonGaugeAssembly_Cob_chain
import Theorems.hex_56.hex_22.Thm_GlobalTheory_ChainOnto_TransferOn_mono
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_ClsVal_Cmp_ReadsAlg_mono
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ClsVal_Cmp_ValuesAlg_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_CompHS_JacFinAt_mono
import Theorems.hex_2f.hex_74.Thm_GlobalTheory_CompHS_JacFin_mono
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_CompHS_SupBdWt_mono
import Theorems.hex_22.hex_77.Thm_GlobalTheory_CompHS_SupBd_mono
import Theorems.hex_62.hex_26.Thm_GlobalTheory_CompHS_TauPtAt_mono
import Theorems.hex_41.hex_db.Thm_GlobalTheory_CompHS_TauPt_mono
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_41.hex_99.Thm_GlobalTheory_CovTop_Deep_Good_mono
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_CoverHalf_not_mem_of_coprime
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_ExportSeries_Base_admitted_mono
import Theorems.hex_77.hex_00.Thm_GlobalTheory_ExportSeries_PlacesOK_mono
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_ExportSeries_SplitSet_mono
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_ExportSeries_UnivTwist_Good_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_86.hex_62.Thm_GlobalTheory_FlatTw_UnramPts_mono
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_8c.hex_f8.Thm_GlobalTheory_GLq_LabelModel_chain
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_HalfCompare_not_mem_of_coprime
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_03.hex_84.Thm_GlobalTheory_IsLogBoundedScalar_mono
import Theorems.hex_95.hex_d9.Thm_GlobalTheory_IsLogBounded_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_5d.hex_3d.Thm_GlobalTheory_IsSmoothBlowupSeq_mono
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_10.hex_8c.Thm_GlobalTheory_NabUniqCompare_UniqueOn_mono
import Theorems.hex_e7.hex_f8.Thm_GlobalTheory_ObjDescent_exists_congr
import Theorems.hex_3d.hex_74.Thm_GlobalTheory_PosOneData_not_mem_of_coprime
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_07.hex_32.Thm_GlobalTheory_RefSum_OscLe_mono
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_fb.hex_16.Thm_GlobalTheory_SS_Dil_chain
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_b0.hex_8f.Thm_GlobalTheory_SW_EisBdd_pair
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_SingleDatum_IsInert_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a8.hex_25.Thm_GlobalTheory_SpanFrame_IsComb_mono
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3a.hex_17.Thm_GlobalTheory_TwistGood_tw_good
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_22.hex_32.Thm_GlobalTheory_UU_TowerEx_exists_congr
import Theorems.hex_7d.hex_05.Thm_GlobalTheory_UnRep_Compare_RepStatement_mono
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_UnitarySwap_SelfDual_pair
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_Up_FreeBall_mono
import Theorems.hex_64.hex_f7.Thm_GlobalTheory_Up_IsPole_mono
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_89.hex_61.Thm_PI_WAU_B_half
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_db.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_split
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TupLe
variable {D : D7}
open Classical
namespace GlobalTheory.BigOn.Exp.TupLe
theorem _root_.solution : _root_.GlobalTheory.BigOn.Exp.TupLe.PlacesCondition := by
  intro D L hT Gi Gl Kc Y cX ex Csz p j hr hm w hw hok ρ hρ hpin _ _
  have hPA := placesAt (j := j) hw hρ hpin
  have hL := _root_.GlobalTheory.BigOn.links2_of_rows_alt _ _ _ _ _ _ _ _ _ _ p hr hm.1
  have hC : GlobalTheory.Hk3.Core (R2 p) (F2 p) := ⟨hL.1.lev, hL.1.grp, hL.1.fam, hL.1.models, hL.1.chain, hL.1.thP⟩
  have hXs : SplitSet (p.R.Q (p.R.mu (D.plEq w))) := by
    obtain ⟨-, e, he, -⟩ := hC.thP.vP j (p.R.mu (D.plEq w))
    exact SplitSet.mono ⟨e, he⟩ Finset.subset_union_right
  have hl : ∀ P ∈ p.R.Q (p.R.mu (D.plEq w)), ((D.ntw.l (ex.nch.twI w) : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
    intro P hP
    rcases (hPA.2 P).1 (Or.inl hP) with hD | hQ
    · have h1 : P ∈ (↑(D.ntw.pD (ex.nch.twI w)) : Set (Pl D.host.E)) := hD
      rw [D.ntw.pD_eq] at h1
      have hlp := (D.ntw.lPrime (ex.nch.twI w)).out
      refine not_mem_of_coprime h1 ?_
      split_ifs with h
      · exact (Nat.coprime_primes hlp D.host.pde'_prime).2 (by rw [h]; exact D.host.pde_ne)
      · exact (Nat.coprime_primes hlp D.host.pde_prime).2 h
    · exact fun hlP => Finset.disjoint_left.1 hok.2.1 hQ (D.ntw.twistExcludedPlaces_contains_residueChar _ hlP)
  refine ⟨hXs, hl, ?_⟩
  obtain ⟨-, hadm, -⟩ := GlobalTheory.TwistGood.tw_good D _ D.ntw ρ hρ _ j (ex.nch.sd w) _ _ _ hok
  obtain ⟨R, -, hR, hRs⟩ := hadm.1.split
  have hYs := hRs.mono hR
  have hXC : ∀ P, P ∈ p.R.Q (p.R.mu (D.plEq w)) ∪ (p.R.Q (p.R.mu (D.plEq w))).image Formalism.L2.DIV.conjPl ↔
      (P ∈ D.ntw.pD (ex.nch.twI w) ∨ P ∈ ex.nch.Q w) := fun P => by
    rw [← hPA.2 P, Finset.mem_union, Finset.mem_image]
    refine or_congr Iff.rfl (exists_congr fun P' => and_congr Iff.rfl ?_)
    rw [lev_isConjPl_iff, eq_comm]
  have hne : ∀ P, P ∈ D.ntw.pD (ex.nch.twI w) ∨ P ∈ ex.nch.Q w → Formalism.L2.DIV.conjPl P ≠ P := fun P hP e => by
    rcases Finset.mem_union.1 ((hXC P).2 hP) with h | h
    · exact Finset.disjoint_left.1 (disjoint_conj hXs) h (Finset.mem_image.2 ⟨P, h, e⟩)
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 h
      rw [Formalism.L2.DIV.conjPl_conjPl] at e
      exact Finset.disjoint_left.1 (disjoint_conj hXs) hP' (Finset.mem_image.2 ⟨P', hP', e.symm⟩)
  have hcl : ∀ P, P ∈ D.ntw.pD (ex.nch.twI w) ∨ P ∈ ex.nch.Q w →
      Formalism.L2.DIV.conjPl P ∈ D.ntw.pD (ex.nch.twI w) ∨ Formalism.L2.DIV.conjPl P ∈ ex.nch.Q w := fun P hP => by
    rw [← hXC] at hP ⊢
    rcases Finset.mem_union.1 hP with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 h
      rw [Formalism.L2.DIV.conjPl_conjPl]
      exact Finset.mem_union_left _ hP'
  have hY : (ρ.B (ex.nch.twI w) j (ex.nch.sd w)).de.Q ∪
      (ρ.tw (ex.nch.twI w) (ex.nch.sd w) (ex.nch.k' w) (ex.nch.Q w) (GlobalTheory.TwistIndex.chosenChar ex.nch w)).Q =
      half (ρ.ch (ex.nch.twI w)) (D.ntw.pD (ex.nch.twI w)) ∪ half (ρ.ch (ex.nch.twI w)) (ex.nch.Q w) := by
    rw [hρ.delta]
    rfl
  rw [hY] at hYs ⊢
  exact idem_add_cA_eq hXs hYs fun P =>
    (hXC P).trans (mem_half_closure ((hρ.ch _).pair) hcl hne P).symm
end GlobalTheory.BigOn.Exp.TupLe
