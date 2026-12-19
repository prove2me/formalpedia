-- Prove2me | Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T23:55:53.248493+00:00
-- url     : https://prove2.me/theorems/d696b5e4-2ec5-555e-811a-f6fb7e46c0f9
-- title:
--   Class Sum Eq
-- statement:
--   Definitions and structural lemmas for Class Sum Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassSumEq.lean

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_53.hex_95.Thm_Formalism_CountingSumsFrames_ParamsIProof_half
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_df.hex_59.Thm_Formalism_ELL_CubeThreeAlt_pair
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_e4.hex_2c.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_supp
import Theorems.hex_a4.hex_46.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_half
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_ac.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_half
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_84.hex_56.Thm_Formalism_GM_GammaExpansion_IsPD_sum
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_4e.hex_6a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sum
import Theorems.hex_42.hex_7b.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_sum
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_9c.hex_6c.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sum
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_6a.hex_36.Thm_Formalism_HC_HostRaw_artin
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_52.hex_97.Thm_Formalism_L2_Forms_TwPTied_latT
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_5b.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_theta_eq
import Theorems.hex_12.hex_79.Thm_Formalism_L2_Host_LevelTied_prime
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_IntIn_sum
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum
import Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqGlue_theta
import Theorems.hex_f9.hex_a7.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_one
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
import Theorems.hex_ad.hex_bd.Thm_Formalism_MainNotions_PlaneGram_CostOK_sum
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_93.hex_7e.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_sum
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_b8.hex_4b.Thm_GlobalTheory_CubeLift_Reduces_even
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_80.hex_bf.Thm_GlobalTheory_EX_SpaceAt_base
import Theorems.hex_0c.hex_12.Thm_GlobalTheory_EX_SpaceAt_real
import Theorems.hex_66.hex_09.Thm_GlobalTheory_EX_TieCore_base
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Ex_FamVal_th_eq
import Theorems.hex_93.hex_5b.Thm_GlobalTheory_Ex_GtValues_theta_eq
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_96.hex_e8.Thm_GlobalTheory_GLm_MirSum_base
import Theorems.hex_75.hex_fe.Thm_GlobalTheory_GLp_Model_theta_eq
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_9c.hex_3a.Thm_GlobalTheory_GeoGraft_Keeps_refl
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_80.hex_1c.Thm_GlobalTheory_LamTie_TeichTriv_one
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_LastSteps_Good_sum
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_20.hex_0f.Thm_GlobalTheory_MatchParts_rank_le
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_Mem_R3_Tr_placeModel_eq
import Theorems.hex_9e.hex_73.Thm_GlobalTheory_Mem_R3_Tr_thetaFun_eq
import Theorems.hex_32.hex_94.Thm_GlobalTheory_Mem_R3_Tr_vacuum_eq
import Theorems.hex_bd.hex_a9.Thm_GlobalTheory_Mem_R3_Tr_weilDatum_imp
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_ca.hex_69.Thm_GlobalTheory_PairWeightArith_lam_eq
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_15.hex_77.Thm_GlobalTheory_PointLawsEdge_rank_le
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_8c.hex_e5.Thm_GlobalTheory_QNormal_rank_le
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_cc.hex_68.Thm_GlobalTheory_SW_Base_classSum_eq
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_68.hex_76.Thm_GlobalTheory_ShFam_UnfFam_U_eq
import Theorems.hex_b1.hex_1e.Thm_GlobalTheory_SimilTheta_theta_eq
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_UT_PrimPull_CoefPull_off
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_UnitarySwap_SelfDual_pair
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_39.hex_d7.Thm_PI_Residue_classSum
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_c5.hex_d6.Thm_PI_TCS_coef
import Theorems.hex_0a.hex_f5.Thm_PI_TermsAtPtFiniteW_IntE_sum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_89.hex_61.Thm_PI_WAU_B_half
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_db.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_split
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d3.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_E_ap
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_25.hex_52.Thm_UpperTheory_GL_unram
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.R3.Tr Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace GlobalTheory.HeightCounting.SerCopy
variable {B : GlobalTheory.Mem.Base} {C : Cols B} {a : Late B C} (b : Late B C)
def twT {A : Type} [CommGroup A] (t : Twist a.D A) : Twist b.D A := ⟨(by with_unfolding_all exact (t.Q :)), (by with_unfolding_all exact (t.chi :)), (by with_unfolding_all exact (t.res :))⟩
def unT {A : Type} [AddCommGroup A] (t : UnivTwist a.D A) : UnivTwist b.D A := ⟨(by with_unfolding_all exact (t.del :)), (by with_unfolding_all exact (t.kap :))⟩
def wtT {n : ℕ} (w : ExportSeries.Weight a.D n) : ExportSeries.Weight b.D n := ⟨(by with_unfolding_all exact (w.p :)), (by with_unfolding_all exact (w.q :)), (by with_unfolding_all exact (w.ap :)), (by with_unfolding_all exact (w.am :)), (by with_unfolding_all exact (w.c :)), (by with_unfolding_all exact (w.lam :))⟩
def tyT {n : ℕ} (g : TypeDat a.D n) : TypeDat b.D n := ⟨(by with_unfolding_all exact (g.Pg :)), (by with_unfolding_all exact (g.P :)), (by with_unfolding_all exact (g.mu :))⟩
variable {S T : HSp a.D}
def frT (F : Frame S T) : @Frame b.D ((S)) ((T)) :=
  ⟨(by with_unfolding_all exact (F.ψ :)), (by with_unfolding_all exact (F.θ :)), (by with_unfolding_all exact (F.sT :)), (by with_unfolding_all exact (F.BS :)), (by with_unfolding_all exact (F.BT :)), (by with_unfolding_all exact (F.ΛS :)), (by with_unfolding_all exact (F.ΛT :)), (by with_unfolding_all exact (F.βS :)), (by with_unfolding_all exact (F.βT :)), (by with_unfolding_all exact (F.f₀ :))⟩
def baT (X : ExportSeries.Base S T) : @ExportSeries.Base b.D ((S)) ((T)) :=
  ⟨(by with_unfolding_all exact (X.hr :)), frT b X.F, (by with_unfolding_all exact ((tyT b X.G) :)), twT b X.de, (by with_unfolding_all exact ((wtT b X.w) :)), (by with_unfolding_all exact (X.mu0 :)), (by with_unfolding_all exact (X.eta :))⟩
theorem twGood {A : Type} [CommGroup A] {t : Twist a.D A} (h : t.Good) : (twT b t).Good :=
  ⟨(by with_unfolding_all exact (h.isOpen :)), (by with_unfolding_all exact (h.rat :)), (by with_unfolding_all exact (h.real :)), (by with_unfolding_all exact (h.split :)), (by with_unfolding_all exact (h.unram :)), (by with_unfolding_all exact (h.res :))⟩
theorem placesOK {Pg Q : Finset (Pl a.D.host.E)} (h : PlacesOK (D := a.D) Pg Q) : PlacesOK (D := b.D) ((by with_unfolding_all exact (Pg :))) ((by with_unfolding_all exact (Q :))) :=
  ⟨(by with_unfolding_all exact (h.split :)), (by with_unfolding_all exact (h.disj :)), (by with_unfolding_all exact (h.prime :))⟩
theorem frGood {F : Frame S T} (h : F.Good) : (frT b F).Good :=
  ⟨(by with_unfolding_all exact (h.rank_le :)), (by with_unfolding_all exact (h.onbS :)), (by with_unfolding_all exact (h.cartT :)), (by with_unfolding_all exact (h.onbT :)), (by with_unfolding_all exact (h.sdS :)), (by with_unfolding_all exact (h.sdT :)), (by with_unfolding_all exact (h.frS :)), (by with_unfolding_all exact (h.frT :)),
    ⟨(by with_unfolding_all exact (h.vac.1 :)), by rewrite [vacuum_eq a b, thetaFun_eq a b]; exact (by with_unfolding_all exact (h.vac.2 :))⟩⟩
theorem baGood {X : ExportSeries.Base S T} (h : X.Good) : (baT b X).Good where
  even := (by with_unfolding_all exact (h.even :))
  odd := (by with_unfolding_all exact (h.odd :))
  frame := frGood b h.frame
  de := twGood b h.de
  places := (by with_unfolding_all exact ((placesOK b h.places) :))
  wt := ⟨(by with_unfolding_all exact (h.wt.le :)), (by with_unfolding_all exact (h.wt.lam_eq :))⟩
  sig := (by with_unfolding_all exact (h.sig :))
  sigOK := (by with_unfolding_all exact (h.sigOK :))
  eta := (by with_unfolding_all exact (h.eta :))
  hecke := (by with_unfolding_all exact (h.hecke :))
  real := (by with_unfolding_all exact (h.real :))
  unram := (by with_unfolding_all exact (h.unram :))
  tame := (by with_unfolding_all exact (h.tame :))
  inf := (by with_unfolding_all exact (h.inf :))
theorem baWeil {X : ExportSeries.Base S T} {ν ω} (h : X.IsWeil ν ω) : (baT b X).IsWeil ((ν)) ((ω)) :=
  (by with_unfolding_all exact ((weilDatum_imp b _ _ _ _ _ _ h) :))
theorem baAdm {X : ExportSeries.Base S T} {Q} (h : X.admitted Q) : (baT b X).admitted ((Q)) :=
  ⟨(by with_unfolding_all exact ((placesOK b h.1) :)), (by with_unfolding_all exact (h.2 :))⟩
theorem classSys {V : HSp a.D} {J} {I : Type} {r : I → GA a.D V} (h : IsClassSystem V J r) :
    @IsClassSystem b.D ((V)) ((J)) I ((r)) := ⟨(h.fin), (h.reps), (h.stab)⟩
theorem placeMap_eq (F : Frame S T) : (frT b F).placeMap = (F.placeMap) := by
  funext e
  delta Frame.placeMap
  rewrite [placeModel_eq a b]
  exact (by with_unfolding_all exact ((Eq.refl (F.placeMap ((by with_unfolding_all exact (e :))))) :))
open Classical in
theorem vecAt_eq (X : ExportSeries.Base S T) : (baT b X).vecAt = (X.vecAt) := by
  delta ExportSeries.Base.vecAt Frame.vec
  rewrite [show (baT b X).F.placeMap = (by with_unfolding_all exact (X.F.placeMap :)) from (by with_unfolding_all exact ((placeMap_eq b X.F) :))]
  exact (by with_unfolding_all exact ((Eq.refl X.vecAt) :))
theorem theta_eq (X : ExportSeries.Base S T) : (baT b X).theta = (X.theta) := by
  delta ExportSeries.Base.theta ExportSeries.Base.vecBase
  rewrite [vecAt_eq b X]
  exact (by with_unfolding_all exact ((Eq.refl X.theta) :))
theorem genSet_eq (X : ExportSeries.Base S T) (ω) (t : Twist a.D Circle) :
    (baT b X).genSet (((ω : PairRep S T))) (twT b t) = ((X.genSet ω t : GA b.D S → PolF b.D T.rank S.rank → Set (GA b.D T → ℂ))) := by
  delta ExportSeries.Base.genSet ExportSeries.Base.gen ExportSeries.Base.vecFlat
  rewrite [vecAt_eq b X]
  exact (by with_unfolding_all exact ((Eq.refl (X.genSet ω t)) :))
theorem xiCoef_eq {A : Type} [AddCommGroup A] [Fintype A] (X : ExportSeries.Base S T) (ω) (u : UnivTwist a.D A) :
    (baT b X).xiCoef (((ω : PairRep S T))) (unT b u) = ((X.xiCoef ω u : (Q : Finset (Pl b.D.host.E)) → ((PP : Pl b.D.host.E) → A → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ) → GA b.D S → PolF b.D T.rank S.rank → (↥Q → A) → GA b.D T → ℂ)) := by
  delta ExportSeries.Base.xiCoef ExportSeries.Base.xi ExportSeries.Base.vecFam
  rewrite [vecAt_eq b X]
  exact (by with_unfolding_all exact ((Eq.refl (X.xiCoef ω u)) :))
theorem classSum_eq (X : ExportSeries.Base S T) (ω) (t : Twist a.D Circle) {I : Type} [Fintype I] (r : I → GA a.D S) :
    (baT b X).classSum (((ω : PairRep S T))) (twT b t) (I := I) (((r : I → GA b.D S))) = ((X.classSum ω t r : (↥(Bridge.Gf S) → PolF b.D T.rank S.rank) →ₗ[ℂ] GA b.D T → ℂ)) := by
  delta ExportSeries.Base.classSum ExportSeries.Base.vecFlat
  rewrite [vecAt_eq b X]
  exact (by with_unfolding_all exact ((Eq.refl (X.classSum ω t r)) :))
def rcT {Ω : Type} [Field Ω] [i : Algebra a.D.host.E Ω] (r : Recip a.D Ω) : @Recip b.D Ω _ ((i)) :=
  @Recip.mk b.D Ω _ ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (r.κ :))) ((by with_unfolding_all exact (r.art :)))
theorem rcGood {Ω : Type} [Field Ω] [i : Algebra a.D.host.E Ω] {r : Recip a.D Ω} (h : r.Good) :
    @Recip.Good b.D Ω _ ((i)) (@rcT B C a b Ω _ i r) := @Recip.Good.mk b.D Ω _ ((i)) _ ((by with_unfolding_all exact (h.cont :))) ((by with_unfolding_all exact (h.rat :))) ((by with_unfolding_all exact (h.loc :))) ((by with_unfolding_all exact (h.artin :)))
theorem choiceT {ch : Set (Pl a.D.host.E)} (h : IsChoice (D := a.D) ch) : IsChoice (D := b.D) ((by with_unfolding_all exact (ch :))) :=
  ⟨(by with_unfolding_all exact (h.pair :)), (by with_unfolding_all exact (h.one :))⟩
section Setup
structure Oth {B : GlobalTheory.Mem.Base} {C : Cols B} (W : RowsRest B C) where
  V : DivStage B C W
  S : SStage B C W
  N : NStage B C W
  G : GJStage B C
variable {B : GlobalTheory.Mem.Base} {C : Cols B} {W : RowsRest B C}
def Oth.L (o : Oth W) : Late B C := ⟨W, o.V, o.S, o.N, o.G⟩
def Oth.of (a : Late B C) : Oth a.W := ⟨a.V, a.S, a.N, a.G⟩
variable {o : Oth W} (o' : Oth W) {N : NData o.L.D.R o.L.D.host o.L.D.what₂} {X : NTw o.L.D.R o.L.D.host o.L.D.what₂ o.L.D.LL0 N}
def seT (ρ : Setup X) : @Setup o'.L.D ((N)) ((X)) :=
  @Setup.mk o'.L.D ((by with_unfolding_all exact (N :))) ((by with_unfolding_all exact (X :))) ((by with_unfolding_all exact ((rcT o'.L ρ.rc) :))) ((by with_unfolding_all exact (ρ.ch :))) ((by with_unfolding_all exact (ρ.bad :))) ((by with_unfolding_all exact (ρ.e :))) ((by with_unfolding_all exact (ρ.ek :)))
    (fun i j b => (by with_unfolding_all exact ((baT o'.L (ρ.B ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b)) :))) ((by with_unfolding_all exact (ρ.om :)))
    (fun i j b t => ρ.Cl ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b (twT o.L t)) (fun i j b t => ρ.finCl ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b (twT o.L t))
    (fun i j b t => (by with_unfolding_all exact ((ρ.rep ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b (twT o.L t)) :))) ((by with_unfolding_all exact (ρ.β :))) ((by with_unfolding_all exact (ρ.eG :)))
variable {ρ : Setup X}
theorem seGood (h : ρ.Good) : (seT o' ρ).Good where
  rc := (by with_unfolding_all exact ((rcGood o'.L h.rc) :))
  ch := fun i => (by with_unfolding_all exact ((choiceT o'.L (h.ch ((by with_unfolding_all exact (i :))))) :))
  bad_ne := (by with_unfolding_all exact (h.bad_ne :))
  goodSetup_bad_mem_badPlaces := (by with_unfolding_all exact (h.goodSetup_bad_mem_badPlaces :))
  goodSetup_badPlaces_conj := (by with_unfolding_all exact (h.goodSetup_badPlaces_conj :))
  goodSetup_placesOverTwo_subset := (by with_unfolding_all exact (h.goodSetup_placesOverTwo_subset :))
  goodSetup_count_eq_zero_off_badPlaces := (by with_unfolding_all exact (h.goodSetup_count_eq_zero_off_badPlaces :))
  e_LL0 := (by with_unfolding_all exact (h.e_LL0 :))
  ek_e := (by with_unfolding_all exact (h.ek_e :))
  base := fun i j b => (by with_unfolding_all exact ((baGood o'.L (h.base ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b)) :))
  latS := (by with_unfolding_all exact (h.latS :))
  latT := (by with_unfolding_all exact (h.latT :))
  Pg := (by with_unfolding_all exact (h.Pg :))
  delta := fun i j b => (by with_unfolding_all exact ((congrArg (twT o'.L) (h.delta ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b)) :))
  weil := fun i j b t ht => (by with_unfolding_all exact ((baWeil o'.L (h.weil ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b (twT o.L t) (twGood o.L ht))) :))
  classes := fun i j b t ht ha => (by with_unfolding_all exact ((classSys o'.L (h.classes ((by with_unfolding_all exact (i :))) ((by with_unfolding_all exact (j :))) b (twT o.L t) (twGood o.L ht) ((by with_unfolding_all exact ((baAdm o.L ha) :))))) :))
variable (ρ) (i : X.Tw) (j : Fin o.L.D.R.m) (b : Bool)
theorem se_theta : (seT o' ρ).theta ((i)) ((j)) b = (ρ.theta i j b) := by
  funext h P
  have e : @Eq (type_of% (ρ.B i j b).theta) ((by with_unfolding_all exact ((baT o'.L (ρ.B i j b)).theta :))) (ρ.B i j b).theta :=
    (by with_unfolding_all exact ((theta_eq o'.L (ρ.B i j b)) :))
  exact (by with_unfolding_all exact ((congrArg (fun t : type_of% (ρ.B i j b).theta => t (ρ.om i j b 1) ((by with_unfolding_all exact (h :))) ((by with_unfolding_all exact (P :)))) e) :))
theorem se_gens : (seT o' ρ).gens ((i)) ((j)) b = (ρ.gens i j b) := by
  funext k Q ψ
  exact (by with_unfolding_all exact ((genSet_eq o'.L (ρ.B i j b) (ρ.om i j b 1) (ρ.tw i b k ((by with_unfolding_all exact (Q :))) ((by with_unfolding_all exact (ψ :))))) :))
theorem se_sum : (seT o' ρ).sum ((i)) ((j)) b = (ρ.sum i j b) := by
  funext k Q ψ
  exact (by with_unfolding_all exact ((classSum_eq o'.L (ρ.B i j b) (ρ.om i j b (ρ.tw i b k ((by with_unfolding_all exact (Q :))) ((by with_unfolding_all exact (ψ :)))).chi) (ρ.tw i b k ((by with_unfolding_all exact (Q :))) ((by with_unfolding_all exact (ψ :))))
    (ρ.rep i j b (ρ.tw i b k ((by with_unfolding_all exact (Q :))) ((by with_unfolding_all exact (ψ :)))))) :))
theorem se_xi (Y : NExp o.L.D.R o.L.D.host o.L.D.what₂ o.L.D.LL0 N X) :
    (seT o' ρ).xi ((i)) ((j)) b ((Y)) = (ρ.xi i j b Y) := by
  funext Q M
  exact (by with_unfolding_all exact ((congrFun (congrFun (xiCoef_eq o'.L (ρ.B i j b) (ρ.om i j b 1) (univOf Y i (admissibleConjugatePairPlaces X i ((by with_unfolding_all exact (Q :))) M) M ρ.rc))
    ((by with_unfolding_all exact ((half (ρ.ch i) (admissibleConjugatePairPlaces X i ((Q)) M)) : _))))
    ((by with_unfolding_all exact ((ExportSeries.Base.univFam (univOf Y i (admissibleConjugatePairPlaces X i ((Q)) M) M ρ.rc) (ρ.β j)) : _)))) :))
variable {ρ i j b}
theorem se_datum {s h P} (d : ρ.IsDatum i j b s h P) : (seT o' ρ).IsDatum ((i)) ((j)) b ((s)) ((h)) ((P)) :=
  ⟨(by with_unfolding_all exact (d.split :)), (by with_unfolding_all exact (d.off :)), (by with_unfolding_all exact (d.fin :)), (by with_unfolding_all exact (d.supp :)), (by with_unfolding_all exact (d.mem :))⟩
theorem se_datum' {s h P} (d : (seT o' ρ).IsDatum ((i)) ((j)) b s h P) : ρ.IsDatum i j b ((s)) ((h)) ((P)) :=
  ⟨(by with_unfolding_all exact (d.split :)), (by with_unfolding_all exact (d.off :)), (by with_unfolding_all exact (d.fin :)), (by with_unfolding_all exact (d.supp :)), (by with_unfolding_all exact (d.mem :))⟩
variable {Y : NExp o.L.D.R o.L.D.host o.L.D.what₂ o.L.D.LL0 N X}
def rdT (rd : Rd ρ Y i j b) : @Rd o'.L.D ((N)) ((X)) (@seT B C W o o' N X ρ) ((Y)) ((i)) ((j)) b := (rd)
variable {rd : Rd ρ Y i j b}
variable {hρ : ρ.Good}
def cellT (t : CellTie hρ Y rd) : CellTie (@seGood B C W o o' N X ρ hρ) _ (@rdT B C W o o' N X ρ i j b Y rd) where
  supp := (by with_unfolding_all exact (t.supp :))
  cls := (by with_unfolding_all exact (t.cls :))
  coef := (by with_unfolding_all exact (t.coef :))
  rdV := (by with_unfolding_all exact (t.rdV :))
  U_eq := (by with_unfolding_all exact (t.U_eq :))
  psiU_eq := (by with_unfolding_all exact (t.psiU_eq :))
  dat := fun d => (by with_unfolding_all exact ((se_datum o' (t.dat ((by with_unfolding_all exact (d :))))) :))
  dat_onto := fun s g P d => by
    rewrite [se_theta o' ρ i j b]
    exact (by with_unfolding_all exact ((t.dat_onto _ _ _ (se_datum' o' d)) :))
  lev_iff := (by with_unfolding_all exact (t.lev_iff :))
  th_eq := by
    rewrite [se_theta o' ρ i j b]
    exact (by with_unfolding_all exact (t.th_eq :))
  thPsi_iff := by
    rewrite [se_gens o' ρ i j b]
    exact (by with_unfolding_all exact (t.thPsi_iff :))
  thU_eq := by
    rewrite [se_xi o' ρ i j b Y]
    exact (by with_unfolding_all exact (t.thU_eq :))
  thU_off := by
    rewrite [se_xi o' ρ i j b Y]
    exact (by with_unfolding_all exact (t.thU_off :))
  rdV_inj := (by with_unfolding_all exact (t.rdV_inj :))
  mtLat_iff := (by with_unfolding_all exact (t.mtLat_iff :))
  thP_eq := by
    rewrite [se_sum o' ρ i j b]
    exact (by with_unfolding_all exact (t.thP_eq :))
end Setup
end GlobalTheory.HeightCounting.SerCopy
end


