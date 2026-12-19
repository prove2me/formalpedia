-- Prove2me | solution 1 for UpperTheory.V.Z.Ord.partPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:27:43.245694+00:00
-- url     : https://prove2.me/submissions/9b0d7ac5-ac12-4494-bece-85aed92cef60

import Definitions.hex_54.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_CoreOrdAlt
import Definitions.hex_c1.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_PartAct0
import Batteries.Tactic.OpenPrivate
import Definitions.hex_9e.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_PartPt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_41.hex_2a.Thm_Formalism_GM_GammaExpansion_IsPD_add
import Theorems.hex_d1.hex_a5.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_add
import Theorems.hex_84.hex_2e.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_add
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_da.hex_ae.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_add
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_04.hex_49.Thm_Formalism_IndefR_CxPass_Sand_IsPr_smul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e6.hex_77.Thm_Formalism_L2_Col_DecoSet_SameOn_smul
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_c5.hex_21.Thm_Formalism_L2_G_ServJoint_VGeq_add
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_da.hex_08.Thm_Formalism_L2_SG_Pf_Cnt_R3_indep
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_dc.hex_bc.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGA_InJ_add
import Theorems.hex_78.hex_10.Thm_Formalism_L2_SG_Pf_LatDictZ_Z2_IdealLike_add
import Theorems.hex_61.hex_3a.Thm_Formalism_L2_SG_Pf_RedConj0Pf_indep
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_SG_Pf_admitted_c0
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_0b.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_add
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_e0.hex_c6.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_add
import Theorems.hex_82.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_add
import Theorems.hex_23.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_smul
import Theorems.hex_5d.hex_c3.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_add
import Theorems.hex_f1.hex_2a.Thm_Formalism_MainNotions_LemmaBAlt_HomD_add
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_08.hex_6c.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_smul
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_ee.hex_b8.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_add
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_12.hex_49.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_add
import Theorems.hex_17.hex_5c.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_add
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_43.hex_01.Thm_GlobalTheory_Adelic_projSys_indep
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_5e.hex_e5.Thm_GlobalTheory_ConstLie_Tr_smul
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_88.hex_57.Thm_GlobalTheory_CrysConn_IsConn_smul
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_d9.hex_a3.Thm_GlobalTheory_Doubling_AlmostOne_finite
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_a6.hex_a5.Thm_GlobalTheory_HCParam_Transposable_add
import Theorems.hex_45.hex_5b.Thm_GlobalTheory_HCParam_Transposable_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_LeviHC_IsLineOf_smul
import Theorems.hex_d7.hex_ca.Thm_GlobalTheory_LocGL_SupportRing_Pos_add
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Mem_Top_LayOfCore_fin
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_c1.hex_ae.Thm_GlobalTheory_OnCoord_indep
import Theorems.hex_c2.hex_e7.Thm_GlobalTheory_OneRep_Repr_add
import Theorems.hex_c4.hex_fc.Thm_GlobalTheory_OneRep_Repr_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_d6.hex_dc.Thm_GlobalTheory_Pst_NoLog_IsLogP_add
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_08.hex_d3.Thm_GlobalTheory_QNormal_IntV_smul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_TateTop_IsCoc_add
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_ThetaConj_CjF_add
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_d9.hex_71.Thm_GlobalTheory_ThetaTrace_IsThetaTrace_smul
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_6c.hex_27.Thm_GlobalTheory_UAut_IsCentral_add
import Theorems.hex_54.hex_ed.Thm_GlobalTheory_UAut_IsCentral_smul
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_64.hex_3a.Thm_GlobalTheory_UnitarySwap_SelfDual_smul
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9a.hex_26.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_add
import Theorems.hex_7c.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_smul
import Theorems.hex_f7.hex_ba.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_add
import Theorems.hex_c7.hex_e0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_add
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_1d.hex_a4.Thm_GroundTheory_LocalField_CongrData_smul
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_9f.hex_72.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_smul_2b8e29e4d5bc
import Theorems.hex_3c.hex_76.Thm_PI_InLieN_add
import Theorems.hex_5d.hex_cd.Thm_PI_InLieN_smul
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_78.hex_4a.Thm_PI_ScRefExists_Id_locIdem
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg
import Theorems.hex_5a.hex_ce.Thm_PI_TermsAtPtFiniteW_IntE_add
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_79.hex_3a.Thm_PI_VolStabSW_HasDens_add
import Theorems.hex_73.hex_db.Thm_PI_VolStabS_HasDens_add
import Theorems.hex_ce.hex_6f.Thm_PI_VolStabW_HasDens_add
import Theorems.hex_ae.hex_64.Thm_PI_WUN_InLieN_add
import Theorems.hex_f8.hex_17.Thm_PI_WUN_InLieN_smul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_4a.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_add
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_smul
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_ad.hex_6b.Thm_UpperTheory_GalN_V_AutCsd0_c0
import Theorems.hex_fc.hex_4f.Thm_UpperTheory_GalN_V_AutPol_c0
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_3b.hex_ed.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_locIdem
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_4e.hex_3f.Thm_UpperTheory_V_Hi_IsCNL_ofCO
import Theorems.hex_6c.hex_e2.Thm_UpperTheory_V_Hi_hiComm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_70.hex_9a.Thm_UpperTheory_V_Z_Bc_IndWeakQ_d
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_SmGL_iwahori_le_KO
import Theorems.hex_cc.hex_c8.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_eigOfQuot
import Theorems.hex_1c.hex_b2.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_pointEig
import Theorems.hex_32.hex_61.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_quotOfEig
import Theorems.hex_bb.hex_08.Thm_UpperTheory_V_Hi_glBridge
import Theorems.hex_31.hex_84.Thm_UpperTheory_V_Hi_uOpLevel
import Theorems.hex_62.hex_ed.Thm_UpperTheory_V_Hi_uOpMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

section Abstract

variable {M : Type} [AddCommGroup M] [Module ℂ M]

private theorem clE_stab {G : Type} [Group G] (ρ : Representation ℂ G M) (K : Subgroup G) (F : M) (φ : M →ₗ[ℂ] M)
    (hφ : ∀ k y, ρ k (φ y) = φ (ρ k y)) {y : M} (hy : y ∈ clE ρ K F) : φ y ∈ clE ρ K F := fun k hk a h => by
  rw [hφ, hy k hk a h, map_smul]

private theorem cl_proj {S : Type} [Group S] (ρ : Representation ℂ S M) (U : Subgroup S) [U.FiniteIndex] :
    ∃ P : M →ₗ[ℂ] M, (∀ y ∈ fixd ρ U, ∀ s, ρ s (P y) = P y) ∧ (∀ y, (∀ s, ρ s y = y) → P y = y) ∧
      ∀ Y : Submodule ℂ M, (∀ s, ∀ y ∈ Y, ρ s y ∈ Y) → ∀ y ∈ Y, P y ∈ Y := by
  classical
  haveI : Fintype (S ⧸ U) := Fintype.ofFinite _
  have hc : (Fintype.card (S ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card (S ⧸ U) : ℂ)⁻¹ • ∑ q : S ⧸ U, ρ q.out, fun y hy s => ?_, fun y hy => ?_, fun Y hY y hy => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm s) _ _ fun q => ?_
    have h1 : (((s • q : S ⧸ U).out : S) : S ⧸ U) = ((s * q.out : S) : S ⧸ U) := by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h2 := hy _ (QuotientGroup.eq.1 h1)
    change ρ s (ρ q.out y) = ρ (s • q : S ⧸ U).out y
    conv_rhs => rw [← h2]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, hy, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    exact Y.smul_mem _ (Y.sum_mem fun q _ => hY _ y hy)

private theorem cl_avg {G : Type} [Group G] (ρ : Representation ℂ G M) (K : Subgroup G) {κ : Type*} (Y : κ → Submodule ℂ M)
    (hst : ∀ i, ∀ k ∈ K, ∀ y ∈ Y i, ρ k y ∈ Y i)
    (hfin : ∀ i, ∀ y ∈ Y i, ∃ U : Subgroup G, U.relIndex K ≠ 0 ∧ y ∈ fixd ρ U) {F : M} (hF : F ∈ ⨆ i, Y i) :
    F ∈ ⨆ i, Y i ⊓ clE ρ K F := by
  classical
  by_cases h0 : F = 0
  · rw [h0]; exact zero_mem _
  have hinj : ∀ a b : ℂ, a • F = b • F → a = b := fun a b h => smul_left_injective ℂ h0 h
  have hne : ∀ (g : G) (a : ℂ), ρ g F = a • F → a ≠ 0 := fun g a h ha => h0 (by
    have : ρ g⁻¹ (ρ g F) = F := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [← this, h, ha, zero_smul, map_zero])
  let S : Subgroup G :=
    { carrier := {k | k ∈ K ∧ ∃ a : ℂ, ρ k F = a • F}
      one_mem' := ⟨K.one_mem, 1, by simp⟩
      mul_mem' := by
        rintro g h ⟨hg, a, ha⟩ ⟨hh, b, hb⟩
        exact ⟨K.mul_mem hg hh, b * a, by rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul]⟩
      inv_mem' := by
        rintro g ⟨hg, a, ha⟩
        refine ⟨K.inv_mem hg, a⁻¹, ?_⟩
        have : ρ g⁻¹ (ρ g F) = F := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rw [ha, map_smul] at this
        conv_rhs => rw [← this, smul_smul, inv_mul_cancel₀ (hne g a ha), one_smul] }
  have hS : ∀ s : S, ∃ a : ℂ, ρ s F = a • F := fun s => s.2.2
  choose χ hχ using hS
  let ρ' : Representation ℂ S M :=
    { toFun := fun s => (χ s)⁻¹ • ρ s
      map_one' := by
        have : χ 1 = 1 := hinj _ _ (by rw [← hχ]; simp)
        simp [this]
      map_mul' := fun s t => by
        have : χ (s * t) = χ t * χ s := hinj _ _ (by
          rw [← hχ, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hχ, map_smul, hχ, smul_smul])
        simp [this, smul_smul, mul_comm] }
  have hρ' : ∀ s y, ρ' s y = (χ s)⁻¹ • ρ s y := fun _ _ => rfl
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp Y F).1 hF
  choose U hU hfix using fun i => hfin i (f i) (hf i)
  have hrel : (⨅ i : f.support, U i).relIndex K ≠ 0 := Subgroup.relIndex_iInf_ne_zero fun i => hU i
  have hrel' : (⨅ i : f.support, U i).relIndex S ≠ 0 :=
    fun h => hrel (Subgroup.relIndex_eq_zero_of_le_right (show S ≤ K from fun s hs => hs.1) h)
  haveI : ((⨅ i : f.support, U i).subgroupOf S).FiniteIndex := ⟨hrel'⟩
  obtain ⟨P, hP1, hP2, hP3⟩ := cl_proj ρ' ((⨅ i : f.support, U i).subgroupOf S)
  have hfi : ∀ s ∈ (⨅ i : f.support, U i).subgroupOf S, ∀ i ∈ f.support, ρ s (f i) = f i := fun s hs i hi =>
    hfix i _ (Subgroup.mem_iInf.1 (Subgroup.mem_subgroupOf.1 hs) ⟨i, hi⟩)
  have hχ1 : ∀ s ∈ (⨅ i : f.support, U i).subgroupOf S, χ s = 1 := fun s hs => hinj _ _ (by
    rw [← hχ, one_smul, ← hsum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl (hfi s hs))
  have hPF : P F = F := hP2 F fun s => by
    rw [hρ', hχ, smul_smul, inv_mul_cancel₀ (hne _ _ (hχ s)), one_smul]
  have : F = ∑ i ∈ f.support, P (f i) := by
    rw [← map_sum, ← hPF, ← hsum]; rfl
  have key : ∀ i ∈ f.support, P (f i) ∈ ⨆ i, Y i ⊓ clE ρ K F := fun i hi => by
    refine Submodule.mem_iSup_of_mem i ⟨hP3 _ (fun s y hy => ?_) _ (hf i), fun k hk a ha => ?_⟩
    · exact (Y i).smul_mem _ (hst i s s.2.1 y hy)
    · have h1 := hP1 (f i) (fun s hs => by rw [hρ', hχ1 s hs, hfi s hs i hi]; simp) ⟨k, hk, a, ha⟩
      have h2 : χ ⟨k, hk, a, ha⟩ = a := hinj _ _ (by rw [← hχ, ← ha])
      rw [hρ', h2] at h1
      conv_rhs => rw [← h1, smul_smul, mul_inv_cancel₀ (hne k a ha), one_smul]
  have h3 := Submodule.sum_mem _ key
  rwa [← this] at h3

private theorem cl_multi {J : Type} [Fintype J] {G : J → Type} [∀ j, Group (G j)] (ρ : ∀ j, Representation ℂ (G j) M)
    (K : ∀ j, Subgroup (G j)) (hc : ∀ j j', j ≠ j' → ∀ g g' y, ρ j g (ρ j' g' y) = ρ j' g' (ρ j g y))
    {κ : Type*} (Y : κ → Submodule ℂ M)
    (hst : ∀ j i, ∀ k ∈ K j, ∀ y ∈ Y i, ρ j k y ∈ Y i)
    (hfin : ∀ j i, ∀ y ∈ Y i, ∃ U : Subgroup (G j), U.relIndex (K j) ≠ 0 ∧ y ∈ fixd (ρ j) U) {F : M} (hF : F ∈ ⨆ i, Y i) :
    F ∈ ⨆ i, Y i ⊓ ⨅ j, clE (ρ j) (K j) F := by
  classical
  have key : ∀ s : Finset J, F ∈ ⨆ i, Y i ⊓ ⨅ j ∈ s, clE (ρ j) (K j) F := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hF
    | insert j s hj ih =>
      have := cl_avg (ρ j) (K j) (fun i => Y i ⊓ ⨅ j ∈ s, clE (ρ j) (K j) F) (fun i k hk y hy => ⟨hst j i k hk y hy.1, ?_⟩)
        (fun i y hy => hfin j i y hy.1) ih
      · refine SetLike.le_def.1 (iSup_mono fun i => le_of_eq ?_) this
        rw [Finset.iInf_insert, inf_assoc, inf_comm (clE (ρ j) (K j) F)]
      · have h2 := hy.2
        simp only [SetLike.mem_coe, Submodule.mem_iInf] at h2 ⊢
        intro j' hj'
        exact clE_stab _ _ _ _ (fun g y => hc j' j (fun h => hj (h ▸ hj')) g k y) (h2 j' hj')
  simpa using key Finset.univ

private theorem cl_iso {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : Representation ℂ G M}
    {Y : Submodule ℂ M} {σ : SmIrr G} (h : IsoSum ρ Y σ) {y : M} (hy : y ∈ Y) :
    (∀ g, ρ g y ∈ Y) ∧ ∀ K : Subgroup G, IsCompact (K : Set G) → ∃ U : Subgroup G, U.relIndex K ≠ 0 ∧ y ∈ fixd ρ U := by
  refine Submodule.iSup_induction _ (motive := fun y => (∀ g, ρ g y ∈ Y) ∧
    ∀ K : Subgroup G, IsCompact (K : Set G) → ∃ U : Subgroup G, U.relIndex K ≠ 0 ∧ y ∈ fixd ρ U) (h hy) ?_ ?_ ?_
  · rintro ⟨f, hf, hle⟩ _ ⟨v, rfl⟩
    refine ⟨fun g => hle ⟨_, hf g v⟩, fun K hK => ?_⟩
    let T : Subgroup G :=
      { carrier := {g | σ.ρ g v = v}
        one_mem' := by simp
        mul_mem' := fun {a b} (ha : σ.ρ a v = v) (hb : σ.ρ b v = v) => by
          change σ.ρ (a * b) v = v
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} (ha : σ.ρ a v = v) => by
          change σ.ρ a⁻¹ v = v
          conv_lhs => rw [← ha]
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl }
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have ho : IsOpen (T.subgroupOf K : Set K) := (σ.smooth v).preimage continuous_subtype_val
    haveI := Subgroup.quotient_finite_of_isOpen _ ho
    refine ⟨T, Subgroup.index_ne_zero_of_finite, fun u (hu : σ.ρ u v = v) => ?_⟩
    change ρ u (f v) = f v
    rw [← hf, hu]
  · exact ⟨fun g => by simp, fun K _ => ⟨⊤, by simp, zero_mem _⟩⟩
  · intro a b ha hb
    refine ⟨fun g => by rw [map_add]; exact add_mem (ha.1 g) (hb.1 g), fun K hK => ?_⟩
    obtain ⟨U, hU, h1⟩ := ha.2 K hK
    obtain ⟨U', hU', h2⟩ := hb.2 K hK
    exact ⟨U ⊓ U', Subgroup.relIndex_inf_ne_zero hU hU', add_mem (fun u hu => h1 u hu.1) (fun u hu => h2 u hu.2)⟩

private theorem cl_gen {κ : Type*} (Y : κ → Submodule ℂ M) (W : Submodule ℂ M) [FiniteDimensional ℂ W] (T : Module.End ℂ M)
    (hW : ∀ y ∈ W, T y ∈ W) (hY : ∀ i, ∀ y ∈ Y i, T y ∈ Y i) (h : W ≤ ⨆ i, Y i ⊓ W) (μ : ℂ) :
    W ⊓ T.maxGenEigenspace μ ≤ ⨆ i, Y i ⊓ (W ⊓ T.maxGenEigenspace μ) := by
  have h1 : ∀ i, Y i ⊓ W ≤ ⨆ ν, (Y i ⊓ W) ⊓ T.maxGenEigenspace ν := fun i => by
    haveI : FiniteDimensional ℂ (Y i ⊓ W : Submodule ℂ M) := Submodule.finiteDimensional_of_le inf_le_right
    have hm : ∀ y ∈ Y i ⊓ W, T y ∈ Y i ⊓ W := fun y hy => ⟨hY i y hy.1, hW y hy.2⟩
    have h0 := congrArg (Submodule.map (Y i ⊓ W).subtype) (Module.End.iSup_maxGenEigenspace_eq_top (T.restrict hm))
    rw [Submodule.map_iSup, Submodule.map_subtype_top] at h0
    refine h0.ge.trans (iSup_mono fun ν => ?_)
    exact (Submodule.inf_genEigenspace T (Y i ⊓ W) hm).ge
  have h2 : W ≤ (⨆ i, Y i ⊓ (W ⊓ T.maxGenEigenspace μ)) ⊔ ⨆ ν ≠ μ, T.maxGenEigenspace ν := by
    refine h.trans (iSup_le fun i => (h1 i).trans (iSup_le fun ν => ?_))
    by_cases hν : ν = μ
    · subst hν
      rw [inf_assoc]
      exact le_sup_of_le_left (le_iSup (fun i => Y i ⊓ (W ⊓ T.maxGenEigenspace ν)) i)
    · exact le_sup_of_le_right (inf_le_right.trans (le_iSup₂ (f := fun ν (_ : ν ≠ μ) => T.maxGenEigenspace ν) ν hν))
  have h3 : (⨆ i, Y i ⊓ (W ⊓ T.maxGenEigenspace μ)) ≤ T.maxGenEigenspace μ :=
    iSup_le fun i => inf_le_right.trans inf_le_right
  refine (inf_le_inf_right _ h2).trans ?_
  rw [sup_inf_assoc_of_le _ h3, (T.independent_maxGenEigenspace μ).symm.eq_bot, sup_bot_eq]

private theorem cl_uOp {G : Type} [Group G] (I : Iwa G) (π : Representation ℂ G M) (a : G) (Y : Submodule ℂ M)
    (hY : ∀ g, ∀ y ∈ Y, π g y ∈ Y) : ∀ y ∈ Y, I.uOp π a y ∈ Y := by
  unfold Iwa.uOp
  refine finsum_induction (fun φ : Module.End ℂ M => ∀ y ∈ Y, φ y ∈ Y) (fun y _ => by simp)
    (fun φ ψ h h' y hy => add_mem (h y hy) (h' y hy)) fun q => hY _

end Abstract

private theorem cl_fixd {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G M) (y : M) (U : Subgroup G) :
    y ∈ fixd π U ↔ U ≤ clSub π y := Iff.rfl

private theorem cl_pi {J M : Type} [Fintype J] [DecidableEq J] {G : J → Type} [∀ j, Group (G j)] [AddCommGroup M] [Module ℂ M]
    (π : Representation ℂ (∀ j, G j) M) (Y : Submodule ℂ M) (h : ∀ j g, ∀ y ∈ Y, π (Pi.mulSingle j g) y ∈ Y) :
    ∀ g, ∀ y ∈ Y, π g y ∈ Y := by
  let S : Subgroup (∀ j, G j) :=
    { carrier := {g | (∀ y ∈ Y, π g y ∈ Y) ∧ ∀ y ∈ Y, π g⁻¹ y ∈ Y}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => ⟨fun y hy => by rw [map_mul]; exact ha.1 _ (hb.1 y hy),
        fun y hy => by rw [mul_inv_rev, map_mul]; exact hb.2 _ (ha.2 y hy)⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
  intro g
  have : g ∈ S := Subgroup.pi_mem_of_mulSingle_mem g fun j => ⟨h j _, by rw [← Pi.mulSingle_inv]; exact h j _⟩
  exact this.1

section Concrete

variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
  {c : Coef l} (H : HSet L Ω l n c) (ι : Qbar l ≃+* ℂ) {d : ℕ}

private theorem cl_comm (u : H.X.Ub) (b : GV n H.Sl) (F : Fin H.m → H.X.Fn ℂ d) :
    H.X.raF d (H.τC ι) u (H.X.rpF ℂ d H.m b F) = H.X.rpF ℂ d H.m b (H.X.raF d (H.τC ι) u F) := by
  ext i g k
  change ((H.τC ι u : Matrix (Fin H.m) (Fin H.m) ℂ).mulVec fun j => F j (g * ((u : H.Ga), 1) * (1, b)) k) i =
    ((H.τC ι u : Matrix (Fin H.m) (Fin H.m) ℂ).mulVec fun j => F j (g * (1, b) * ((u : H.Ga), 1)) k) i
  simp [mul_assoc]

private theorem cl_fix_rp (U : Subgroup H.X.Ub) (b : GV n H.Sl) :
    ∀ F ∈ fixd (H.X.raF d (H.τC ι)) U, H.X.rpF ℂ d H.m b F ∈ fixd (H.X.raF d (H.τC ι)) U := fun F hF u hu => by
  rw [cl_comm, hF u hu]

private theorem cl_big_rp (ξ : GV n H.Sl →* GL (Fin d) ℂ) (b : GV n H.Sl) :
    ∀ F ∈ H.Big ι ξ, H.X.rpF ℂ d H.m b F ∈ H.Big ι ξ := fun F hF => by
  refine ⟨fun i hi γ g => ?_, cl_fix_rp H ι _ b F hF.2⟩
  have := hF.1 i hi γ (g * (1, b))
  rw [← mul_assoc] at this
  exact this

variable {A : Type} [CommRing A] [Algebra c.O A] (θ : H.X.I.T →* Aˣ) (x : A →+* Qbar l) (lam : Wt L l n)
  (ξ : GV n H.Sl →* GL (Fin d) ℂ) (K : H.Lev) (e : ℕ)

private theorem cl_mem (F : Fin H.m → H.X.Fn ℂ d) : F ∈ H.ClAt θ ι x lam ξ K e ↔
    F ∈ H.Big ι ξ ∧ F ∈ fixd (H.X.raF d (H.τC ι)) (H.lev K) ∧ F ∈ fixd (H.X.rpF ℂ d H.m) H.X.I.N ∧
      F ∈ fixd (H.X.rpF ℂ d H.m) (H.X.I.Nm e) ∧ ∀ v i y,
      H.X.rpF ℂ d H.m (eV n H.Sl v i y : H.X.I.T) F = (ι (H.finPart θ x lam v i y))⁻¹ • F := by
  simp only [HSet.ClAt, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, and_assoc]

private theorem classical_fixed_by_iwahori (c0 : ℕ) (he : c0 ≤ e)
    (triv : ∀ v i (y : Uo ((H.Sl v).adicCompletion L)), (y : ((H.Sl v).adicCompletion L)ˣ) ∈ Uc _ (c0 + 1) →
      H.finPart θ x lam v i y = 1) (F : Fin H.m → H.X.Fn ℂ d) (hF : F ∈ H.ClAt θ ι x lam ξ K e) :
    F ∈ fixd (H.X.rpF ℂ d H.m) (H.X.I.I1 e) := by
  classical
  obtain ⟨-, -, h1, h2, h3⟩ := (cl_mem H ι θ x lam ξ K e F).1 hF
  rw [cl_fixd] at h1 h2 ⊢
  refine sup_le (sup_le h1 fun t ht => ?_) h2
  refine Subgroup.pi_mem_of_mulSingle_mem t fun v => ?_
  have htv : t v ∈ (glIwa ((H.Sl v).adicCompletion L) n).Tc c0 :=
    (glIwa ((H.Sl v).adicCompletion L) n).Tc_anti he (ht v trivial)
  obtain ⟨y, hy, hy'⟩ := (glBridge ((H.Sl v).adicCompletion L) n ℂ (Representation.trivial ℂ _ ℂ)).2.2.2.2.2.2.2.2.2
    ⟨t v, (glIwa _ n).Tc_le c0 htv⟩
  have hy1 : t v = _ := hy
  rw [hy1]
  change MonoidHom.mulSingle (fun v : H.V => GLw n (H.Sl v)) v _ ∈ _
  rw [map_list_prod, List.map_ofFn]
  refine Subgroup.list_prod_mem _ fun g hg => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
  have := h3 v i (y i)
  rw [triv v i (y i) (hy' c0 htv i), map_one, inv_one, one_smul] at this
  exact this

private theorem cl_stab (c0 : ℕ) (he : c0 ≤ e)
    (triv : ∀ v i (y : Uo ((H.Sl v).adicCompletion L)), (y : ((H.Sl v).adicCompletion L)ˣ) ∈ Uc _ (c0 + 1) →
      H.finPart θ x lam v i y = 1) (F : Fin H.m → H.X.Fn ℂ d) (hF : F ∈ H.ClAt θ ι x lam ξ K e) :
    H.uzC ι lam d F ∈ H.ClAt θ ι x lam ξ K e := by
  refine Submodule.smul_mem _ _ ?_
  have h0 := (uOpLevel _ H.X.I ℂ _ (H.X.rpF ℂ d H.m) e).1 _ H.X.I.z_mem F (classical_fixed_by_iwahori H ι θ x lam ξ K e c0 he triv F hF)
  obtain ⟨hb, hl, h1, h2, h3⟩ := (cl_mem H ι θ x lam ξ K e F).1 hF
  refine (cl_mem H ι θ x lam ξ K e _).2 ⟨cl_uOp _ _ _ _ (cl_big_rp H ι ξ) F hb, cl_uOp _ _ _ _ (cl_fix_rp H ι _) F hl,
    fun u hu => h0 u (Subgroup.mem_sup_left (Subgroup.mem_sup_left hu)), fun u hu => h0 u (Subgroup.mem_sup_right hu),
    fun v i y => ?_⟩
  rw [(uOpMul _ H.X.I ℂ _ (H.X.rpF ℂ d H.m) _ _ H.X.I.z_mem H.X.I.z_mem F h1).2.2.2.1 _ (eV n H.Sl v i y).2, h3, map_smul]

private theorem cl_KO (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n e : ℕ) :
    (glIwa k n).N ≤ KO k (Fin n) ∧ (glIwa k n).Nm e ≤ KO k (Fin n) ∧ (glIwa k n).T ≤ KO k (Fin n) := by
  refine ⟨inf_le_right, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨h, -, rfl⟩ := hg.2
    exact ⟨h, rfl⟩
  · have h1 : g ∈ (glIwa k n).Iw 0 := Subgroup.mem_sup_left (Subgroup.mem_sup_right hg)
    rw [(glBridge k n ℂ (Representation.trivial ℂ _ ℂ)).2.2.2.2.2.1] at h1
    exact iwahori_le_KO k _ h1

private theorem cl_back (F y : Fin H.m → H.X.Fn ℂ d) (hF : F ∈ H.ClAt θ ι x lam ξ K e) (hy : y ∈ H.Big ι ξ)
    (hq : ∀ q, y ∈ clE (H.atW ι d (H.wq q)) (K.1 q) F)
    (hv : ∀ v, y ∈ clE (H.atV d v) (KO ((H.Sl v).adicCompletion L) (Fin n)) F) : y ∈ H.ClAt θ ι x lam ξ K e := by
  classical
  obtain ⟨hb, hl, h1, h2, h3⟩ := (cl_mem H ι θ x lam ξ K e F).1 hF
  have key : ∀ U : ∀ v, Subgroup (GLw n (H.Sl v)), (∀ v, U v ≤ KO ((H.Sl v).adicCompletion L) (Fin n)) →
      F ∈ fixd (H.X.rpF ℂ d H.m) (Subgroup.pi Set.univ U) → y ∈ fixd (H.X.rpF ℂ d H.m) (Subgroup.pi Set.univ U) := by
    intro U hU h
    rw [cl_fixd, Subgroup.pi_le_iff] at h ⊢
    rintro v _ ⟨g, hg, rfl⟩
    have := hv v g (hU v hg) 1 (by rw [one_smul]; exact h v ⟨g, hg, rfl⟩)
    rw [one_smul] at this
    exact this
  refine (cl_mem H ι θ x lam ξ K e _).2 ⟨hy, ?_, key _ (fun v => (cl_KO _ n e).1) h1, key _ (fun v => (cl_KO _ n e).2.1) h2,
    fun v i z => hv v (eT _ n i z : GLw n (H.Sl v)) ((cl_KO _ n e).2.2 (eT _ n i z).2) _ (h3 v i z)⟩
  rw [cl_fixd] at hl ⊢
  refine sup_le hy.2 (iSup_le fun q => ?_)
  rintro _ ⟨g, hg, rfl⟩
  have := hq q g hg 1 (by
    rw [one_smul]
    exact hl (Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem q ⟨g, hg, rfl⟩)))
  rw [one_smul] at this
  exact this

private theorem cl_Yrp (Y : H.Part ι lam ξ) : ∀ g, ∀ y ∈ Y.Y, H.X.rpF ℂ d H.m g y ∈ Y.Y := by
  classical
  exact cl_pi (G := fun v : H.V => GLw n (H.Sl v)) (H.X.rpF ℂ d H.m) Y.Y fun v g z hz => (cl_iso (Y.isoL v) hz).1 g

private theorem cl_Yuz (Y : H.Part ι lam ξ) : ∀ y ∈ Y.Y, H.uzC ι lam d y ∈ Y.Y := fun y hy =>
  Submodule.smul_mem _ _ (cl_uOp H.X.I (H.X.rpF ℂ d H.m) H.X.I.z Y.Y (cl_Yrp H ι lam ξ Y) y hy)

private theorem cl_QQ (hH : H.Ax) (q q' : H.Q) (hq : q ≠ q') (g : GLw n (H.wq q)) (g' : GLw n (H.wq q'))
    (y : Fin H.m → H.X.Fn ℂ d) :
    H.atW ι d (H.wq q) g (H.atW ι d (H.wq q') g' y) = H.atW ι d (H.wq q') g' (H.atW ι d (H.wq q) g y) := by
  change H.X.raF d (H.τC ι) _ (H.X.raF d (H.τC ι) _ y) = H.X.raF d (H.τC ι) _ (H.X.raF d (H.τC ι) _ y)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  exact congrArg (fun z : H.X.Ub => H.X.raF d (H.τC ι) z y) (hH.Q_Q q q' hq g g').eq

private theorem cl_VV (v v' : H.V) (hv : v ≠ v') (g : GLw n (H.Sl v)) (g' : GLw n (H.Sl v'))
    (y : Fin H.m → H.X.Fn ℂ d) : H.atV d v g (H.atV d v' g' y) = H.atV d v' g' (H.atV d v g y) := by
  classical
  change H.X.rpF ℂ d H.m _ (H.X.rpF ℂ d H.m _ y) = H.X.rpF ℂ d H.m _ (H.X.rpF ℂ d H.m _ y)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  exact congrArg (fun z => H.X.rpF ℂ d H.m z y) (Pi.mulSingle_commute (f := fun v : H.V => GLw n (H.Sl v)) hv g g').eq

private theorem cl_QV (q : H.Q) (v : H.V) (g : GLw n (H.wq q)) (g' : GLw n (H.Sl v))
    (y : Fin H.m → H.X.Fn ℂ d) : H.atW ι d (H.wq q) g (H.atV d v g' y) = H.atV d v g' (H.atW ι d (H.wq q) g y) :=
  cl_comm H ι (H.sec (H.wq q) g) _ y

private theorem cl_one (hH : H.Ax) {κ : Type 1} (Y : κ → H.Part ι lam ξ) (F : Fin H.m → H.X.Fn ℂ d)
    (hF : F ∈ H.ClAt θ ι x lam ξ K e) (h0 : F ∈ ⨆ i, (Y i).Y) : F ∈ ⨆ i, (Y i).Y ⊓ H.ClAt θ ι x lam ξ K e := by
  have hQ := cl_multi (fun q : H.Q => H.atW ι d (H.wq q)) K.1 (cl_QQ H ι hH)
    (fun i => (Y i).Y) (fun q i k _ y hy => (cl_iso ((Y i).isoQ q) hy).1 k)
    (fun q i y hy => (cl_iso ((Y i).isoQ q) hy).2 _ (K.2 q).2) h0
  have hV := cl_multi (fun v : H.V => H.atV d v) (fun v => KO ((H.Sl v).adicCompletion L) (Fin n)) (cl_VV H)
    (fun i => (Y i).Y ⊓ ⨅ q : H.Q, clE (H.atW ι d (H.wq q)) (K.1 q) F)
    (fun v i k _ y hy => ⟨(cl_iso ((Y i).isoL v) hy.1).1 k, (Submodule.mem_iInf _).2 fun q =>
      clE_stab (H.atW ι d (H.wq q)) (K.1 q) F (H.atV d v k) (fun g z => cl_QV H ι q v g k z)
        ((Submodule.mem_iInf _).1 hy.2 q)⟩)
    (fun v i y hy => (cl_iso ((Y i).isoL v) hy.1).2 _ GlobalTheory.SplitFlip.isCompact_KO) hQ
  refine SetLike.le_def.1 (iSup_mono fun i y hy => ?_) hV
  exact ⟨hy.1.1, cl_back H ι θ x lam ξ K e F y hF ((Y i).le hy.1.1) ((Submodule.mem_iInf _).1 hy.1.2)
    ((Submodule.mem_iInf _).1 hy.2)⟩

end Concrete
end

section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

section Abs

open TensorProduct

universe u

variable {A K M W ι : Type} [CommRing A] [Field K] [Algebra A K] [AddCommGroup M] [Module A M]
  [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower A K W]

private theorem pa_rho {N : Type} [AddCommGroup N] [Module A N] (s : N →ₗ[A] W)
    (hs : Function.Injective (s.liftBaseChange K)) (E : Submodule K W) (hE : E = Submodule.span K (Set.range s)) :
    ∃ (ρ : Module.End A N →+* Module.End K E) (Ψ : K ⊗[A] N ≃ₗ[K] E),
      (∀ φ v, ρ φ (Ψ v) = Ψ (φ.baseChange K v)) ∧
      (∀ φ f (F : E), (F : W) = s f → (ρ φ F : W) = s (φ f)) ∧
      (∀ (b : A) F, ρ (algebraMap A _ b) F = algebraMap A K b • F) := by
  have hr : LinearMap.range (s.liftBaseChange K) = E := by
    rw [LinearMap.range_liftBaseChange, hE]; rfl
  let Ψ : K ⊗[A] N ≃ₗ[K] E := (LinearEquiv.ofInjective _ hs).trans (LinearEquiv.ofEq _ _ hr)
  have hΨ : ∀ v, (Ψ v : W) = s.liftBaseChange K v := fun v => rfl
  let ρ : Module.End A N →+* Module.End K E :=
    (Ψ.conjRingEquiv : Module.End K (K ⊗[A] N) →+* Module.End K E).comp (Module.End.baseChangeHom A K N).toRingHom
  have h1 : ∀ φ v, ρ φ (Ψ v) = Ψ (φ.baseChange K v) := fun φ v => by
    change Ψ (φ.baseChange K (Ψ.symm (Ψ v))) = _
    rw [Ψ.symm_apply_apply]
  refine ⟨ρ, Ψ, h1, fun φ f F hF => ?_, fun b F => ?_⟩
  · have : F = Ψ (1 ⊗ₜ f) := Subtype.ext (by rw [hF, hΨ]; simp)
    rw [this, h1, hΨ]; simp
  · obtain ⟨v, rfl⟩ := Ψ.surjective F
    rw [h1, ← map_smul, Algebra.algebraMap_eq_smul_one b, LinearMap.baseChange_smul, LinearMap.baseChange_one]
    simp

private theorem pa_ext {N W' : Type} [AddCommGroup N] [Module A N] [AddCommGroup W'] [Module K W'] (s : N →ₗ[A] W)
    (E : Submodule K W) (hE : E = Submodule.span K (Set.range s)) (α β : E →ₗ[K] W')
    (h : ∀ f (F : E), (F : W) = s f → α F = β F) (F : E) : α F = β F := by
  obtain ⟨F, hF⟩ := F
  subst hE
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨f, rfl⟩ := hx; exact h f _ rfl
  | zero => exact (map_zero α).trans (map_zero β).symm
  | add x y hx hy h1 h2 => exact ((map_add α ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [h1, h2])).trans (map_add β ⟨x, hx⟩ ⟨y, hy⟩).symm
  | smul c x hx h1 => exact ((map_smul α c ⟨x, hx⟩).trans (by rw [h1])).trans (map_smul β c ⟨x, hx⟩).symm

private theorem pa_op (Y : Submodule A M) (op : ι → Module.End A M) (s : Y →ₗ[A] W) (opC : ι → Module.End K W)
    (hop : ∀ i (f g : Y), (g : M) = op i f → s g = opC i (s f))
    (E : Submodule K W) (hE : E = Submodule.span K (Set.range s)) (ρ : Module.End A Y →+* Module.End K E)
    (h1 : ∀ φ f (F : E), (F : W) = s f → (ρ φ F : W) = s (φ f)) (i : ι) (t : Module.End A Y) (ht : Restr t (op i))
    (F : E) : (ρ t F : W) = opC i F :=
  pa_ext s E hE (E.subtype ∘ₗ ρ t) (opC i ∘ₗ E.subtype) (fun f F hF => by
    change (ρ t F : W) = opC i F
    rw [h1 t f F hF, hF, hop i f _ (ht f)]) F

private theorem pa_stab (Y : Submodule A M) (op : ι → Module.End A M) (opC : ι → Module.End K W)
    (E : Submodule K W) (ρ : Module.End A Y →+* Module.End K E)
    (h2 : ∀ i t, Restr t (op i) → ∀ F : E, (ρ t F : W) = opC i F)
    (h3 : ∀ (b : A) F, ρ (algebraMap A _ b) F = algebraMap A K b • F)
    (Z : Submodule K W) (hZ : ∀ i, ∀ F ∈ Z ⊓ E, opC i F ∈ Z) (t : Module.End A Y) (ht : t ∈ heckeAlg Y op) :
    ∀ F : E, (F : W) ∈ Z → (ρ t F : W) ∈ Z := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, hi⟩ := hx; intro F hF; rw [h2 i x hi]; exact hZ i _ ⟨hF, F.2⟩
  | algebraMap b => intro F hF; rw [h3]; exact Z.smul_mem _ hF
  | add x y _ _ hx hy => intro F hF; rw [map_add]; exact Z.add_mem (hx F hF) (hy F hF)
  | mul x y _ _ hx hy => intro F hF; rw [map_mul]; exact hx _ (hy F hF)

private theorem pa_eig {T E : Type} {J : Type u} [CommRing T] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (act : T →+* Module.End K E) (z : T → K) (Z : J → Submodule K E) (hZ : ⨆ j, Z j = ⊤)
    (hst : ∀ j t, ∀ F ∈ Z j, act t F ∈ Z j) (v : E) (hv : v ≠ 0) (he : ∀ t, act t v = z t • v) :
    ∃ j, ∃ F ∈ Z j, F ≠ 0 ∧ ∀ t, act t F = z t • F := by
  have hc : ∀ s t, Commute (act s) (act t) := fun s t => (Commute.all s t).map act
  obtain ⟨φ, hφ, h⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.quotOfEig (fun t => act t) hc z v hv he
  obtain ⟨j, hj⟩ : ∃ j, φ ∘ₗ (Z j).subtype ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hφ (LinearMap.ker_eq_top.1 (top_le_iff.1 (hZ ▸ iSup_le fun j F hF => ?_)))
    exact LinearMap.congr_fun (hn j) ⟨F, hF⟩
  obtain ⟨F, hF, h'⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.eigOfQuot (fun t => (act t).restrict (hst j t))
    (fun s t => LinearMap.ext fun F => Subtype.ext (LinearMap.congr_fun (hc s t).eq F)) z _ hj (fun t F => h t F)
  exact ⟨j, F, F.2, fun h0 => hF (Subtype.ext h0), fun t => congrArg Subtype.val (h' t)⟩

private theorem pa_chr {T E : Type} [CommRing T] [AddCommGroup E] [Module K E]
    (act : T →+* Module.End K E) (Z : Submodule K E) (hZ : Z ≠ ⊥) (h : ∀ t, ∃ μ : K, ∀ F ∈ Z, act t F = μ • F) :
    ∃ z : T →+* K, ∀ t, ∀ F ∈ Z, act t F = z t • F := by
  choose z hz using h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hZ
  have inj : ∀ a b : K, a • v = b • v → a = b := fun a b h => smul_left_injective K hv0 h
  refine ⟨⟨⟨⟨z, inj _ _ ?_⟩, fun s t => inj _ _ ?_⟩, inj _ _ ?_, fun s t => inj _ _ ?_⟩, hz⟩
  · rw [← hz _ v hv]; simp
  · change z (s * t) • v = (z s * z t) • v
    rw [← hz _ v hv, map_mul, Module.End.mul_apply, hz t v hv, map_smul, hz s v hv, smul_smul, mul_comm]
  · change z 0 • v = _
    rw [← hz _ v hv]; simp
  · change z (s + t) • v = (z s + z t) • v
    rw [← hz _ v hv, map_add, LinearMap.add_apply, hz t v hv, hz s v hv, add_smul]

private theorem pa_inst {J : Type u} (Y0 Y : Submodule A M) [Module.Finite A Y] (hle : Y ≤ Y0) (op : ι → Module.End A M)
    [hc : Fact (CommOn Y op)] (e : Module.End A Y0) (he : e ∈ heckeAlg Y0 op)
    (hi : IsIdempotentElem e) (hY : ∀ y : Y0, (y : M) ∈ Y ↔ e y = y)
    (s : Y0 →ₗ[A] W) (hs : Function.Injective (s.liftBaseChange K)) (opC : ι → Module.End K W)
    (hop : ∀ i (f g : Y0), (g : M) = op i f → s g = opC i (s f))
    (O E : Submodule K W) (hO : O = Submodule.span K (Set.range s))
    (hE : E = Submodule.span K (Set.range (s ∘ₗ Submodule.inclusion hle)))
    (Z : J → Submodule K W) (hZ : ∀ j i, ∀ F ∈ Z j, opC i F ∈ Z j) (hOZ : O = ⨆ j, Z j ⊓ O) :
    E = ⨆ j, Z j ⊓ E ∧ ∃ act : heckeAlg Y op →+* Module.End K E,
      (∀ (t : heckeAlg Y op) (f : Y) (F : E), (F : W) = s (Submodule.inclusion hle f) →
        (act t F : W) = s (Submodule.inclusion hle ((t : Module.End A Y) f))) ∧
      (∀ i (F : E), (act (heckeGen Y op i) F : W) = opC i F) ∧
      (∀ (b : A) (F : E), act (algebraMap A _ b) F = algebraMap A K b • F) ∧
      (∀ z : heckeAlg Y op →+* K, z.comp (algebraMap A _) = algebraMap A K →
        ∃ j F, F ≠ 0 ∧ F ∈ Z j ⊓ E ∧ ∀ i, opC i F = z (heckeGen Y op i) • F) ∧
      (∀ Z' : Submodule K W, Z' ⊓ E ≠ ⊥ → (∀ i, ∃ μ : K, ∀ F ∈ Z' ⊓ E, opC i F = μ • F) →
        ∃ z : heckeAlg Y op →+* K, z.comp (algebraMap A _) = algebraMap A K ∧
          ∀ t (F : E), (F : W) ∈ Z' → act t F = z t • F) := by
  have heY : ∀ y : Y0, (e y : M) ∈ Y := fun y => (hY _).2 (LinearMap.congr_fun hi.eq y)
  let r : Y0 →ₗ[A] Y := LinearMap.codRestrict _ (Y0.subtype ∘ₗ e) heY
  have hr : r ∘ₗ Submodule.inclusion hle = LinearMap.id :=
    LinearMap.ext fun y => Subtype.ext (congrArg (fun z : Y0 => (z : M)) ((hY (Submodule.inclusion hle y)).1 y.2))
  have hs' : Function.Injective ((s ∘ₗ Submodule.inclusion hle).liftBaseChange K) := by
    have h1 : (s ∘ₗ Submodule.inclusion hle).liftBaseChange K =
        s.liftBaseChange K ∘ₗ (Submodule.inclusion hle).baseChange K := by
      ext y; simp
    rw [h1, LinearMap.coe_comp]
    refine hs.comp (Function.LeftInverse.injective (g := r.baseChange K) fun v => ?_)
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id, LinearMap.id_apply]
  obtain ⟨ρ0, -, -, a1, a3⟩ := pa_rho s hs O hO
  obtain ⟨ρ, Ψ, b0, b1, b3⟩ := pa_rho _ hs' E hE
  have a2 := pa_op Y0 op s opC hop O hO ρ0 a1
  have b2 := pa_op Y op (s ∘ₗ Submodule.inclusion hle) opC (fun i f g h => hop i _ _ h) E hE ρ b1
  have hEO : E ≤ O := by
    rw [hE, hO]; exact Submodule.span_mono (by rintro _ ⟨f, rfl⟩; exact ⟨_, rfl⟩)
  have hfix : ∀ F : E, (ρ0 e ⟨F, hEO F.2⟩ : W) = F :=
    pa_ext _ E hE (O.subtype ∘ₗ ρ0 e ∘ₗ Submodule.inclusion hEO) E.subtype fun f F hF => by
      change (ρ0 e ⟨F, hEO F.2⟩ : W) = F
      rw [a1 e (Submodule.inclusion hle f) _ hF, hF, (hY (Submodule.inclusion hle f)).1 f.2]
      rfl
  have hin : ∀ F : O, (ρ0 e F : W) ∈ E := fun F =>
    (Submodule.Quotient.mk_eq_zero E).1 (pa_ext s O hO (E.mkQ ∘ₗ O.subtype ∘ₗ ρ0 e) 0 (fun f F hF => by
      change E.mkQ (ρ0 e F : W) = 0
      rw [a1 e f _ hF, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hE]
      exact Submodule.subset_span ⟨r f, rfl⟩) F)
  have hsum : E = ⨆ j, Z j ⊓ E := by
    refine le_antisymm (fun F hF => ?_) (iSup_le fun j => inf_le_right)
    have key : ∀ G ∈ ⨆ j, Z j ⊓ O, ∃ h : G ∈ O, (ρ0 e ⟨G, h⟩ : W) ∈ ⨆ j, Z j ⊓ E := by
      intro G hG
      induction hG using Submodule.iSup_induction' with
      | mem j G hG =>
        exact ⟨hG.2, Submodule.mem_iSup_of_mem j
          ⟨pa_stab Y0 op opC O ρ0 a2 a3 (Z j) (fun i F hF => hZ j i F hF.1) e he _ hG.1, hin _⟩⟩
      | zero => exact ⟨zero_mem _, by rw [show (⟨0, zero_mem _⟩ : O) = 0 from rfl, map_zero]; exact zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx, hx'⟩ := hx
        obtain ⟨hy, hy'⟩ := hy
        exact ⟨add_mem hx hy, by
          rw [show (⟨x + y, add_mem hx hy⟩ : O) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]; exact add_mem hx' hy'⟩
    obtain ⟨h, h'⟩ := key F (hOZ ▸ hEO hF)
    rwa [show (ρ0 e ⟨F, h⟩ : W) = F from hfix ⟨F, hF⟩] at h'
  let act : heckeAlg Y op →+* Module.End K E := ρ.comp (heckeAlg Y op).val.toRingHom
  have c2 : ∀ i (F : E), (act (heckeGen Y op i) F : W) = opC i F := fun i F => b2 i _ (fun _ => rfl) F
  refine ⟨hsum, act, fun t f F hF => b1 t f F hF, c2, b3, fun z hz => ?_, fun Z' h0 hsc => ?_⟩
  · haveI : FiniteDimensional K E := Module.Finite.equiv Ψ
    obtain ⟨v, hv, hv'⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.pointEig (M := Y)
      ({ z with commutes' := fun b => RingHom.congr_fun hz b } : heckeAlg Y op →ₐ[A] K)
    have htop : ⨆ j, (Z j).comap E.subtype = ⊤ := by
      apply Submodule.map_injective_of_injective E.subtype_injective
      rw [Submodule.map_iSup, Submodule.map_subtype_top]
      simp_rw [Submodule.map_comap_subtype, inf_comm E]
      exact hsum.symm
    obtain ⟨j, F, hF, hF0, hF'⟩ := pa_eig act z (fun j => (Z j).comap E.subtype) htop
      (fun j t F hF => pa_stab Y op opC E ρ b2 b3 (Z j) (fun i F hF => hZ j i F hF.1) t t.2 F hF) (Ψ v)
      (fun h => hv (Ψ.map_eq_zero_iff.1 h)) (fun t => (b0 t v).trans (by rw [← map_smul]; exact congrArg Ψ (hv' t)))
    exact ⟨j, F, fun h => hF0 (Subtype.ext h), ⟨hF, F.2⟩, fun i => by rw [← c2, hF']; rfl⟩
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h0
    obtain ⟨z, hz⟩ := pa_chr act (Z'.comap E.subtype)
      ((Submodule.ne_bot_iff _).2 ⟨⟨v, hv.2⟩, hv.1, fun h => hv0 (congrArg Subtype.val h)⟩) (by
        rintro ⟨t, ht⟩
        change ∃ μ : K, ∀ F ∈ Z'.comap E.subtype, ρ t F = μ • F
        induction ht using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨i, hi⟩ := hx
          obtain ⟨μ, hμ⟩ := hsc i
          exact ⟨μ, fun F hF => Subtype.ext ((b2 i x hi F).trans (hμ F ⟨hF, F.2⟩))⟩
        | algebraMap b => exact ⟨_, fun F _ => b3 b F⟩
        | add x y _ _ hx hy =>
          obtain ⟨μ, hμ⟩ := hx
          obtain ⟨ν, hν⟩ := hy
          exact ⟨μ + ν, fun F hF => by rw [map_add, LinearMap.add_apply, hμ F hF, hν F hF, add_smul]⟩
        | mul x y _ _ hx hy =>
          obtain ⟨μ, hμ⟩ := hx
          obtain ⟨ν, hν⟩ := hy
          exact ⟨ν * μ, fun F hF => by rw [map_mul, Module.End.mul_apply, hν F hF, map_smul, hμ F hF, smul_smul]⟩)
    refine ⟨z, RingHom.ext fun b => ?_, fun t F hF => hz t F hF⟩
    refine smul_left_injective K (m := (⟨v, hv.2⟩ : E)) (fun h => hv0 (congrArg Subtype.val h)) ?_
    exact (hz _ ⟨v, hv.2⟩ hv.1).symm.trans (b3 b _)

end Abs

universe u in
private theorem pa_main {A K M W ι : Type} [CommRing A] [Field K] [AddCommGroup M] [Module A M]
    [AddCommGroup W] [Module K W] {J : Type u} (Y0 Y : Submodule A M) [Module.Free A Y0] [Module.Finite A Y] (hle : Y ≤ Y0)
    (op : ι → Module.End A M)
    [hc : Fact (CommOn Y op)] (e : Module.End A Y0) (he : e ∈ heckeAlg Y0 op)
    (hi : IsIdempotentElem e) (hY : ∀ y : Y0, (y : M) ∈ Y ↔ e y = y) (χ : A →+* K) (sp : M → W)
    (hadd : ∀ f ∈ Y0, ∀ f' ∈ Y0, sp (f + f') = sp f + sp f') (hsmul : ∀ f ∈ Y0, ∀ b : A, sp (b • f) = χ b • sp f)
    (hind : ∀ (κ : Type) (b : Module.Basis κ A Y0), LinearIndependent K fun i => sp (b i))
    (opC : ι → Module.End K W) (hop : ∀ i, ∀ f ∈ Y0, sp (op i f) = opC i (sp f))
    (O E : Submodule K W) (hO : Submodule.span K (sp '' Y0) = O) (hE : E = Submodule.span K (sp '' Y))
    (Z : J → Submodule K W) (hZ : ∀ j i, ∀ F ∈ Z j, opC i F ∈ Z j) (hOZ : O = ⨆ j, Z j ⊓ O) :
    E ≤ O ∧ E = ⨆ j, Z j ⊓ E ∧ ∃ act : heckeAlg Y op →+* Module.End K E,
      (∀ (t : heckeAlg Y op) (f : Y) (F : E), (F : W) = sp f → (act t F : W) = sp ((t : Module.End A Y) f : Y)) ∧
      (∀ i (F : E), (act (heckeGen Y op i) F : W) = opC i F) ∧
      (∀ (b : A) (F : E), act (algebraMap A _ b) F = χ b • F) ∧
      (∀ z : heckeAlg Y op →+* K, z.comp (algebraMap A _) = χ →
        ∃ j F, F ≠ 0 ∧ F ∈ Z j ⊓ E ∧ ∀ i, opC i F = z (heckeGen Y op i) • F) ∧
      (∀ Z' : Submodule K W, Z' ⊓ E ≠ ⊥ → (∀ i, ∃ μ : K, ∀ F ∈ Z' ⊓ E, opC i F = μ • F) →
        ∃ z : heckeAlg Y op →+* K, z.comp (algebraMap A _) = χ ∧
          ∀ t (F : E), (F : W) ∈ Z' → act t F = z t • F) := by
  letI : Algebra A K := χ.toAlgebra
  letI : Module A W := Module.compHom W χ
  haveI : IsScalarTower A K W := ⟨fun a k w => mul_smul (χ a) k w⟩
  let s : Y0 →ₗ[A] W :=
    { toFun := fun f => sp f
      map_add' := fun f g => hadd _ f.2 _ g.2
      map_smul' := fun b f => hsmul _ f.2 b }
  refine ⟨hE ▸ hO ▸ Submodule.span_mono (Set.image_mono hle),
    pa_inst Y0 Y hle op e he hi hY s ?_ opC (fun i f g h => ?_) O E ?_ ?_ Z hZ hOZ⟩
  · let b := Module.Free.chooseBasis A Y0
    have h1 : s.liftBaseChange K = Finsupp.linearCombination K (fun i => sp (b i)) ∘ₗ (b.baseChange K).repr.toLinearMap :=
      (b.baseChange K).ext fun i => by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single,
          Module.Basis.baseChange_apply, LinearMap.liftBaseChange_tmul]
        rfl
    rw [h1, LinearMap.coe_comp]
    exact Function.Injective.comp (hind _ b) (b.baseChange K).repr.injective
  · change sp g = opC i (sp f)
    rw [h, hop i _ f.2]
  · rw [← hO, Set.image_eq_range]; rfl
  · rw [hE, Set.image_eq_range]; rfl

private theorem pa_pt {O A T K K' : Type} [CommRing O] [CommRing A] [CommRing T] [Field K] [Field K'] [Algebra O A]
    [Algebra O T] [Algebra A T] [IsScalarTower O A T] [Algebra O K] (ι : K ≃+* K') (x : A →ₐ[O] K) (z : T →+* K')
    (hz : z.comp (algebraMap A T) = ι.toRingHom.comp x.toRingHom) :
    ∃ y : T →ₐ[O] K, y.toRingHom.comp (algebraMap A T) = x.toRingHom ∧ ∀ t, ι (y t) = z t := by
  have hz' : ∀ b, ι.symm (z (algebraMap A T b)) = x b := fun b => ι.symm_apply_eq.2 (RingHom.congr_fun hz b)
  refine ⟨{ ι.symm.toRingHom.comp z with commutes' := fun b => ?_ }, RingHom.ext hz', fun t => ι.apply_symm_apply _⟩
  exact (congrArg (fun t => ι.symm (z t)) (IsScalarTower.algebraMap_apply O A T b)).trans ((hz' _).trans (x.commutes b))

universe u in
private theorem pa_fin {R A K K' M W ι : Type} [CommRing R] [CommRing A] [Algebra R A] [Field K] [Field K'] [Algebra R K']
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup W] [Module K W] {J : Type u} (Y0 Y : Submodule A M) [Module.Free A Y0] [Module.Finite A Y] (hle : Y ≤ Y0)
    (op : ι → Module.End A M)
    [hc : Fact (CommOn Y op)] (e : Module.End A Y0) (he : e ∈ heckeAlg Y0 op)
    (hi : IsIdempotentElem e) (hY : ∀ y : Y0, (y : M) ∈ Y ↔ e y = y) (φ : K' ≃+* K) (x : A →ₐ[R] K') (sp : M → W)
    (hadd : ∀ f ∈ Y0, ∀ f' ∈ Y0, sp (f + f') = sp f + sp f') (hsmul : ∀ f ∈ Y0, ∀ b : A, sp (b • f) = φ (x b) • sp f)
    (hind : ∀ (κ : Type) (b : Module.Basis κ A Y0), LinearIndependent K fun i => sp (b i))
    (opC : ι → Module.End K W) (hop : ∀ i, ∀ f ∈ Y0, sp (op i f) = opC i (sp f))
    (O E : Submodule K W) (hO : Submodule.span K (sp '' Y0) = O) (hE : E = Submodule.span K (sp '' Y))
    (Z : J → Submodule K W) (hZ : ∀ j i, ∀ F ∈ Z j, opC i F ∈ Z j) (hOZ : O = ⨆ j, Z j ⊓ O) :
    E ≤ O ∧ E = ⨆ j, Z j ⊓ E ∧ ∃ act : heckeAlg Y op →+* Module.End K E,
      (∀ (t : heckeAlg Y op) (f : Y) (F : E), (F : W) = sp f → (act t F : W) = sp ((t : Module.End A Y) f : Y)) ∧
      (∀ i (F : E), (act (heckeGen Y op i) F : W) = opC i F) ∧
      (∀ (b : A) (F : E), act (algebraMap A _ b) F = φ (x b) • F) ∧
      (∀ y : heckeAlg Y op →ₐ[R] K', y.toRingHom.comp (algebraMap A _) = x.toRingHom →
        ∃ j F, F ≠ 0 ∧ F ∈ Z j ⊓ O ∧ ∀ i, opC i F = φ (y (heckeGen Y op i)) • F) ∧
      (∀ Z' : Submodule K W, Z' ⊓ E ≠ ⊥ → (∀ i, ∃ μ : K, ∀ F ∈ Z' ⊓ O, opC i F = μ • F) →
        ∃ y : heckeAlg Y op →ₐ[R] K', y.toRingHom.comp (algebraMap A _) = x.toRingHom ∧
          ∀ t (F : E), (F : W) ∈ Z' → act t F = φ (y t) • F) := by
  obtain ⟨hEO, hsum, act, h1, h2, h3, h4, h5⟩ := pa_main Y0 Y hle op e he hi hY (φ.toRingHom.comp x.toRingHom) sp hadd
    hsmul hind opC hop O E hO hE Z hZ hOZ
  refine ⟨hEO, hsum, act, h1, h2, h3, fun y hy => ?_, fun Z' hne hsc => ?_⟩
  · obtain ⟨j, F, hF0, hF, h⟩ := h4 (φ.toRingHom.comp y.toRingHom) (by rw [RingHom.comp_assoc, hy])
    exact ⟨j, F, hF0, ⟨hF.1, hEO hF.2⟩, h⟩
  · obtain ⟨z, hz, h⟩ := h5 Z' hne fun i => (hsc i).imp fun μ hμ F hF => hμ F ⟨hF.1, hEO hF.2⟩
    obtain ⟨y, hy, hy'⟩ := pa_pt φ x z hz
    exact ⟨y, hy, fun t F hF => by rw [hy', h t F hF]⟩

private theorem pa_iso {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ H M} {Y : Submodule ℂ M} {σ : SmIrr H} (h : IsoSum ρ Y σ) (g : H) : ∀ F ∈ Y, ρ g F ∈ Y := by
  intro F hF
  refine (iSup_le (a := Y.comap (ρ g)) ?_) (h hF)
  rintro f _ ⟨v, rfl⟩
  change ρ g (f.1 v) ∈ Y
  rw [← f.2.1]
  exact f.2.2 ⟨_, rfl⟩

private theorem pa_pi {V M : Type} [Finite V] [DecidableEq V] {G : V → Type} [∀ v, Group (G v)] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ (∀ v, G v) M) (Y : Submodule ℂ M) (h : ∀ v g, ∀ F ∈ Y, ρ (Pi.mulSingle v g) F ∈ Y)
    (g : ∀ v, G v) : ∀ F ∈ Y, ρ g F ∈ Y := by
  let S : Subgroup (∀ v, G v) :=
    { carrier := {g | (∀ F ∈ Y, ρ g F ∈ Y) ∧ ∀ F ∈ Y, ρ g⁻¹ F ∈ Y}
      mul_mem' := fun {a b} ha hb => ⟨fun F hF => by rw [map_mul]; exact ha.1 _ (hb.1 F hF),
        fun F hF => by rw [mul_inv_rev, map_mul]; exact hb.2 _ (ha.2 F hF)⟩
      one_mem' := ⟨fun F hF => by rw [map_one]; exact hF, fun F hF => by rw [inv_one, map_one]; exact hF⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  exact (Subgroup.pi_mem_of_mulSingle_mem (H := S) g fun v =>
    ⟨h v _, by rw [← Pi.mulSingle_inv]; exact h v _⟩).1

private theorem pa_part {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {l : ℕ}
    [Fact l.Prime] {n : ℕ} {c : Coef l} (H : HSet L Ω l n c) (ι : Qbar l ≃+* ℂ) (lam : Wt L l n) {d : ℕ}
    (ξ : GV n H.Sl →* GL (Fin d) ℂ) (Y : H.Part ι lam ξ) (i : H.Op) : ∀ F ∈ Y.Y, H.opC ι lam d i F ∈ Y.Y := by
  classical
  have h1 : ∀ g : GV n H.Sl, ∀ F ∈ Y.Y, H.X.rpF ℂ d H.m g F ∈ Y.Y := by
    exact pa_pi _ _ fun v g => pa_iso (Y.isoL v) g
  intro F hF
  rcases i with x | x
  · change sphOp (H.atW ι d x.1.1) (x.2 + 1) F ∈ _
    rw [Y.sph x.1 _ F hF]
    exact Y.Y.smul_mem _ hF
  · refine Y.Y.smul_mem _ ?_
    exact finsum_induction (p := fun φ : Module.End ℂ (Fin H.m → H.X.Fn ℂ d) => φ F ∈ Y.Y) (zero_mem _)
      (fun _ _ => add_mem) fun q => h1 _ F hF
end

section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Ord
private theorem ord_parts {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {l : ℕ} [Fact l.Prime]
    {n : ℕ} {c : Coef l} (H : HSet L Ω l n c) (hH : H.Ax) {A : Type} [CommRing A] [Algebra c.O A] [Alg.IsCO c.O A]
    (θ : H.X.I.T →* Aˣ) (ι : Qbar l ≃+* ℂ) {P : ∀ (lam : Wt L l n) (d : ℕ) (ξ : GV n H.Sl →* GL (Fin d) ℂ), H.Part ι lam ξ → Prop}
    (hP : AutY H ι P) (x : A →ₐ[c.O] Qbar l) (lam : Wt L l n) (d : ℕ) (ξ : GV n H.Sl →* GL (Fin d) ℂ) (c0 : ℕ)
    (sp : H.X.Fn A H.m → Fin H.m → H.X.Fn ℂ d) (hs : H.IsSpec θ ι x.toRingHom lam ξ c0 sp) (hlam : lam ∈ H.admitted) (K : H.Lev) :
    H.OrdAt θ ι x.toRingHom lam ξ K c0 =
      ⨆ Y : {Y : H.Part ι lam ξ // P lam d ξ Y}, Y.1.Y ⊓ H.OrdAt θ ι x.toRingHom lam ξ K c0 := by
  have h1 : H.ClAt θ ι x.toRingHom lam ξ K c0 ≤
      ⨆ Y : {Y : H.Part ι lam ξ // P lam d ξ Y}, Y.1.Y ⊓ H.ClAt θ ι x.toRingHom lam ξ K c0 := by
    intro F hF
    have hF' := (cl_mem H ι θ _ lam ξ K c0 F).1 hF
    exact cl_one H ι θ _ lam ξ K c0 hH (fun Y : {Y : H.Part ι lam ξ // P lam d ξ Y} => Y.1) F hF
      (hP lam hlam d ξ hs.alg F hF'.1 ⟨K, hF'.2.1⟩ ⟨c0, classical_fixed_by_iwahori H ι θ _ lam ξ K c0 c0 le_rfl hs.triv F hF⟩)
  refine le_antisymm (iSup_le fun μ => ?_) (iSup_le fun _ => inf_le_right)
  haveI := hs.fin K c0 le_rfl
  have h2 := cl_gen (fun Y : {Y : H.Part ι lam ξ // P lam d ξ Y} => Y.1.Y) (H.ClAt θ ι x.toRingHom lam ξ K c0) (H.uzC ι lam d)
    (cl_stab H ι θ _ lam ξ K c0 c0 le_rfl hs.triv) (fun Y => cl_Yuz H ι lam ξ Y.1) h1 μ.1
  have h3 : H.ClAt θ ι x.toRingHom lam ξ K c0 ⊓ (H.uzC ι lam d).maxGenEigenspace μ.1 ≤ H.OrdAt θ ι x.toRingHom lam ξ K c0 :=
    le_iSup (fun μ : {μ : ℂ // ‖ι.symm μ‖ = 1} =>
      H.ClAt θ ι x.toRingHom lam ξ K c0 ⊓ (H.uzC ι lam d).maxGenEigenspace μ.1) μ
  exact h2.trans (iSup_mono fun Y => inf_le_inf_left _ h3)
end UpperTheory.V.Z.Ord
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Ord
set_option maxHeartbeats 800000
namespace UpperTheory.V.Z.Ord
theorem _root_.solution : GlobalTheory.Mem.LiteralAutomorphy.LitN → PartPt := by
  intro _ L Ω _ _ _ _ _ l _ n c H hH A _ _ _ θ hθ ι P hP x lam d ξ c0 sp hsp hlam a K _ y hy
  haveI : Finite (ResidueField c.O) := by
    haveI : IsLocalHom (algebraMap ℤ_[l] c.O) := (UpperTheory.V.Base.dvrFacts l c.O).2.2.1
    haveI : Finite (ResidueField ℤ_[l]) := IsCNL.finite
    exact Module.finite_of_finite (ResidueField ℤ_[l])
  haveI : IsCNL A := IsCNL.ofCO c.O A
  obtain ⟨h0, hfin, hfree, hK⟩ := hiComm L Ω l n c H hH A θ hθ K
  haveI := (hK a).2.1
  obtain ⟨e, he, hi, hY, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.locIdem A _ _ _ (H.op A) (fun i => algebraMap c.O A (a i)) h0
  obtain ⟨-, -, -, -, -, -, h4, -⟩ := pa_fin (H.X.Ord (H.τA A) θ (H.lev K)) (H.MK θ a K) inf_le_left (H.op A)
    e he hi hY ι x sp (hsp.add K) (hsp.smul K) (hsp.indep K) (H.opC ι lam d) (hsp.op K)
    _ (Submodule.span ℂ (sp '' H.MK θ a K)) (hsp.span K c0 le_rfl) rfl (fun Y : {Y : H.Part ι lam ξ // P lam d ξ Y} => Y.1.Y)
    (fun Y => pa_part H ι lam ξ Y.1) (ord_parts H hH θ ι hP x lam d ξ c0 sp hsp hlam K)
  obtain ⟨Y, F, hF0, hF, h⟩ := h4 y hy
  exact ⟨Y.1, F, Y.2, hF0, hF, h⟩
end UpperTheory.V.Z.Ord
