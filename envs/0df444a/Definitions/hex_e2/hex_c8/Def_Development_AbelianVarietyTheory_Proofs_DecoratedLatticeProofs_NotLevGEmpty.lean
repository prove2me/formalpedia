-- Prove2me | Definitions.hex_e2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotLevGEmpty
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotLevGEmpty
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T17:21:07.021919+00:00
-- url     : https://prove2.me/theorems/e2c883de-776b-5b88-907d-0c59b8ab3867
-- title:
--   Not Lev GEmpty
-- statement:
--   Definitions and structural lemmas for Not Lev GEmpty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NotLevGEmpty.lean

import Mathlib
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevChiLift
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitProductRescaleDisjointFinsets
import Definitions.hex_76.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureSecond
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDatOfTower
import Definitions.hex_8b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReadsG
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_21.hex_a0.Thm_Formalism_BasicNotions_Host_MuCond_even_im_hermitian_sub
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_26.hex_d2.Thm_Formalism_G0_WalkSharpP_top_mem
import Theorems.hex_2d.hex_24.Thm_Formalism_GM_GammaExpansion_IsPD_mono
import Theorems.hex_ba.hex_18.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mono
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_73.hex_85.Thm_Formalism_HC_HasWindows_mono
import Theorems.hex_ea.hex_54.Thm_Formalism_HC_Level_FormBAt_mono
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f2.hex_59.Thm_Formalism_IndefR_CxPass_Sand_IsPr_mono
import Theorems.hex_04.hex_49.Thm_Formalism_IndefR_CxPass_Sand_IsPr_smul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7a.hex_d4.Thm_Formalism_L2_NChoiceTied_mono
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_79.hex_b9.Thm_Formalism_MainNotions_DIV_Ev_ge
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_20.hex_1f.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_4c.hex_f9.Thm_Formalism_MainNotions_FamU_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_8b.hex_d9.Thm_Formalism_MainNotions_JumpSetsAlt_S2_mono
import Theorems.hex_f1.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_mono
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_1c.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_KGe_mono
import Theorems.hex_31.hex_be.Thm_Formalism_MainNotions_OrbitPlaces_VGe_mono
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_65.hex_c9.Thm_Formalism_MainNotions_PDVN_IntAfter_mono
import Theorems.hex_a7.hex_b6.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_mono
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_37.hex_9a.Thm_Formalism_MainNotions_WeightDegreeSizes_OrthoNormProductBound_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_4d.hex_2e.Thm_GlobalTheory_ChainEquiv_lifts_chain
import Theorems.hex_8f.hex_d7.Thm_GlobalTheory_ChainEquiv_meas_chain
import Theorems.hex_5e.hex_e6.Thm_GlobalTheory_ChainEquiv_multT_value
import Theorems.hex_b6.hex_29.Thm_GlobalTheory_ChainEquiv_places_sep
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_ChainEquiv_range_left
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_ChainOnto_LevelWithP_mem_multT_withP_iff
import Theorems.hex_28.hex_f1.Thm_GlobalTheory_Chain_IoLift_FockOrbit_CoefCont_smul
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_0d.hex_1e.Thm_GlobalTheory_Fam_Inhab_step_eigen
import Theorems.hex_43.hex_6d.Thm_GlobalTheory_FockAlg_MinFirst_top_mem
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_99.hex_8d.Thm_GlobalTheory_GridWeil_exists_weil
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_5f.hex_81.Thm_GlobalTheory_HalfPeriodTheta_even_im_hermitian_sub
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_StepBound_sq_mono
import Theorems.hex_68.hex_d6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RapidDecayLift_LiftLaws_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_ec.hex_e2.Thm_GlobalTheory_LocMod_Witness_exists_core
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_f3.hex_46.Thm_GlobalTheory_Mem_Col2_LevOk_mono
import Theorems.hex_fa.hex_e3.Thm_GlobalTheory_Mem_ColAd_Sm_mono
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_PlaceDatum_stepVecExists
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_14.hex_68.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_smul
import Theorems.hex_fe.hex_20.Thm_GlobalTheory_StepLaw_TypeDatum_top_mem
import Theorems.hex_74.hex_e0.Thm_GlobalTheory_StepLaw_last_step_law
import Theorems.hex_34.hex_78.Thm_GlobalTheory_StepVecLaw_stepVec_lifts
import Theorems.hex_f8.hex_6a.Thm_GlobalTheory_T_parahoricLevel_liftsExist
import Theorems.hex_3d.hex_41.Thm_GlobalTheory_Unf_Inhab_even_im_hermitian_sub
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_Unf_Inhab_exists_weil
import Theorems.hex_34.hex_55.Thm_GlobalTheory_Unf_Inhab_nonempty_volM
import Theorems.hex_21.hex_fc.Thm_GlobalTheory_Unf_Inhab_nonempty_volU
import Theorems.hex_64.hex_3a.Thm_GlobalTheory_UnitarySwap_SelfDual_smul
import Theorems.hex_d1.hex_15.Thm_GlobalTheory_VacuumMove_even_im_hermitian_sub
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_86.hex_33.Thm_GlobalTheory_WeilTieCompare_exists_core
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fam.FamInhab
open GlobalTheory.Fam.Inhab
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks]
  [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (P : LevelP R.Pg D.R.r ℂ)
theorem cp_iff (t : T) (j : ℕ) (F : SmT (R.MY j) →ₗ[ℂ] (GA D (Yc D j) → ℂ)) : F ∈ CP R P t j ↔ F ∈ R.CC t j ∧
    ∀ (p : P.H) κ, IsLevelLift (Yc D j) (R.βY j) (R.datYt t j R.triv) p.1 κ → ∀ w g,
      (levChi _ (R.βY j) (flagL (R.datYt t j R.triv)) κ)⁻¹ * F w (g * κ) = ((P.chi p : ℂˣ) : ℂ) * F w g :=
  GlobalTheory.ChainOnto.LevelWithP.mem_multT_withP_iff D R.θ (Yc D j) _ (R.MY j) (R.βY j) (R.datYt t j R.triv) P F
theorem cxp_iff (t : T) (F : SmT R.MX →ₗ[ℂ] (GA D D.sp.X' → ℂ)) : F ∈ CXP R P t ↔
    F ∈ MultT R.θ R.MX (levS _ R.βX (R.datXt t)) (levChi _ R.βX (R.datXt t)) ∧
    ∀ (p : P.H) κ, IsLevelLift D.sp.X' R.βX (R.datXt t) p.1 κ → ∀ w g,
      (levChi _ R.βX (flagL (R.datXt t)) κ)⁻¹ * F w (g * κ) = ((P.chi p : ℂˣ) : ℂ) * F w g :=
  GlobalTheory.ChainOnto.LevelWithP.mem_multT_withP_iff D R.θ D.sp.X' _ R.MX R.βX (R.datXt t) P F
theorem ioY_mem (hCR : GlobalTheory.Published.CuspRapidDecay) (hl : R.toLevCh.Is A.μ0) (hm : R.IsModels) (hc : R.IsChain) (t : T) (k : ℕ)
    (hk : k + 1 < D.R.m) (F : R.CC t (k + 1)) (hF : F.1 ∈ CP R P t (k + 1)) : (R.ioY t k F).1 ∈ CP R P t k := by
  have hk' : k < D.R.m := by omega
  refine (cp_iff P t k _).2 ⟨(R.ioY t k F).2, fun p κ hκ w g => ?_⟩
  obtain ⟨κ', hκ'⟩ := GlobalTheory.ChainEquiv.lifts_chain R.toLevCh _ hl t (k + 1) hk p.1
  exact step_eigen (L := R.datYt t k R.triv) (L' := R.datYt t (k + 1) R.triv) (io := R.ioY t k) (It := R.ItY k) hm.inf hCR
    (hc.ωY t k hk) (hc.ptY t k hk) rfl (GlobalTheory.ChainEquiv.meas_chain hm.νY hm.νY' t k hk') (hc.ItY t k hk).ne
    (fun U w => (GlobalTheory.ChainEquiv.multT_value _ _ _ _ _ U.2 w).1) (GlobalTheory.ChainEquiv.meas_chain hm.νY hm.νY' t (k + 1) hk)
    (hc.ioY t k (by omega)) hκ hκ' (GlobalTheory.StepVecLaw.stepVec_lifts R hl hm.inf hc.ωY hc.vY t k hk p.1 κ κ' hκ hκ') F
    (((cp_iff P t (k + 1) _).1 hF).2 p κ' hκ') w g
theorem pred_lt : D.R.m - 1 < D.R.m := by have := D.R.two_le_m; omega
theorem lifts_top (hl : R.toLevCh.Is A.μ0) (t : T) : LiftsExist D.sp.X' R.βX (R.datXt t) := by
  obtain ⟨c, hβ⟩ := hl.βX
  exact GlobalTheory.T.parahoricLevel_liftsExist _ _ _ _ _ hβ (GlobalTheory.ChainEquiv.places_sep R.toLevCh _ hl t).1 (GlobalTheory.ChainEquiv.places_sep R.toLevCh _ hl t).2
theorem ioX_mem (hCR : GlobalTheory.Published.CuspRapidDecay) (hl : R.toLevCh.Is A.μ0) (hm : R.IsModels) (hc : R.IsChain) (t : T)
    (F : LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e)) (hF : F.1 ∈ CXP R P t) : (R.ioX t F).1 ∈ CP R P t (D.R.m - 1) := by
  refine (cp_iff P t _ _).2 ⟨(R.ioX t F).2, fun p κ hκ w g => ?_⟩
  refine (lifts_top hl t p.1).elim fun κ' hκ' => ?_
  have h1 : (R.νX t).IsHaarMeasure ∧ IsFundamentalDomain (GQ D.sp.X') (R.fdX t) (R.νX t) := ⟨(hm.νX t).1.1, (hm.νX t).2⟩
  have h2 := GlobalTheory.ChainEquiv.range_left R.cX R.prX (R.HX t) _ _ (hm.HX t).2.1
  have h3 := ((cxp_iff P t _).1 hF).2 p κ' hκ'
  have h4 := GlobalTheory.StepLaw.last_step_law R hl hm.inf hc.ωX hc.vX t p.1 κ κ' hκ hκ'
  exact step_eigen (L := R.datYt t (D.R.m - 1) R.triv) (L' := R.datXt t) (io := R.ioX t) (It := R.ItX) hm.inf hCR
    (hc.ωX t) (hc.ptX t) rfl (GlobalTheory.ChainEquiv.meas_chain hm.νY hm.νY' t _ pred_lt) (hc.ItX t).ne h2 h1
    (hc.ioX t) hκ hκ' h4 F h3 w g
theorem sd {V : HSp D} {β Λ N} (h : IsSDFrame V β Λ N) : IsSelfDualC V Λ ∧ IsFrame β Λ :=
  ⟨GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ h, h.elim fun _ hc => hc.1⟩
theorem vec_lev (hl : R.toLevCh.Is A.μ0) (t : T) (k : ℕ) (hk : k < D.R.m) {V : HSp D} {sT : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {β : GL (Fin V.rank) (Lev.EAf D)} {N : ℕ} (hβ : IsSDFrame V β Λ N)
    {χ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {f₀ f : WO (Yc D k) V → ℂ}
    (hf : IsStepVecOf R.ψ R.θ (Yc D k) V (cart (R.MY k)) sT (R.ΛY k) Λ (R.βY k) β (R.datYt t k R.triv) χ (R.Q t) (R.xiR t) f₀ f) :
    ∃ f', IsStepVecOf R.ψ R.θ (Yc D k) V (cart (R.MY k)) sT (R.ΛY k) Λ (R.βY k) β (R.datYt t k P) χ (R.Q t) (R.xiR t) f₀ f' :=
  GlobalTheory.PlaceDatum.stepVecExists D R.ψ R.θ _ _ _ _ _ _ _ _ _ _ _ _ (sd (hl.βY k hk)).1 (sd hβ).1 (sd (hl.βY k hk)).2 (sd hβ).2
    (GlobalTheory.ChainEquiv.places_sep R.toLevCh _ hl t).2 (hf.2.imp fun _ h => h.1) f₀ hf.1
def vXT (R : RealDat D A Ks) (t : T) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) : WO (Yc D (j + 1)) D.sp.X' → ℂ :=
  Eq.rec (motive := fun n _ => WO (Yc D n) D.sp.X' → ℂ) (R.vX t) (idx_top h)
def itXT (R : RealDat D A Ks) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) :
    PolF D D.sp.X'.rank (Yc D (j + 1)).rank →ₗ[ℂ] SmT R.MX →ₗ[ℂ] SmT (R.MY (j + 1)) :=
  Eq.rec (motive := fun n _ => PolF D D.sp.X'.rank (Yc D n).rank →ₗ[ℂ] SmT R.MX →ₗ[ℂ] SmT (R.MY n)) R.ItX (idx_top h)
theorem top_vec (hc : R.IsChain) (t : T) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) :
    IsStepVecOf R.ψ R.θ (Yc D (j + 1)) D.sp.X' (cart (R.MY (j + 1))) (cart R.MX) (R.ΛY (j + 1)) R.ΛX (R.βY (j + 1)) R.βX
      (R.datYt t (j + 1) R.triv) (R.chi D.R.m) (R.Q t) (R.xiR t) (vacT R j h) (vXT R t j h) := by
  have key : ∀ n (e : D.R.m - 1 = n), IsStepVecOf R.ψ R.θ (Yc D n) D.sp.X' (cart (R.MY n)) (cart R.MX) (R.ΛY n) R.ΛX (R.βY n) R.βX
      (R.datYt t n R.triv) (R.chi D.R.m) (R.Q t) (R.xiR t) (Eq.rec (motive := fun n _ => WO (Yc D n) D.sp.X' → ℂ) R.vacX e)
      (Eq.rec (motive := fun n _ => WO (Yc D n) D.sp.X' → ℂ) (R.vX t) e) := by
    intro n e; subst e; exact hc.vX t
  exact key _ (idx_top h)
theorem top_mem (hCR : GlobalTheory.Published.CuspRapidDecay) (hl : R.toLevCh.Is A.μ0) (hm : R.IsModels) (hc : R.IsChain) (t : T) (j : ℕ)
    (h : j + 2 * 0 + 2 = D.R.m) (F : LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e)) (hF : F.1 ∈ CXP R P t) :
    (ioXT R t j h F).1 ∈ CP R P t (j + 1) := by
  have key : ∀ n (e : D.R.m - 1 = n), ((Eq.rec (motive := fun n _ => LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) →ₗ[ℂ] R.CC t n)
      (R.ioX t) e : LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) →ₗ[ℂ] R.CC t n) F).1 ∈ CP R P t n := by
    intro n e; subst e; exact ioX_mem P hCR hl hm hc t F hF
  exact key _ (idx_top h)
def restr {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {A A' : Submodule ℂ X} {B B' : Submodule ℂ Y}
    (f : A' →ₗ[ℂ] B') (h : A ≤ A') (hm : ∀ x : A', x.1 ∈ A → (f x).1 ∈ B) : A →ₗ[ℂ] B :=
  LinearMap.codRestrict B (B'.subtype ∘ₗ f ∘ₗ Submodule.inclusion h) fun x => hm _ x.2
theorem exists_core {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} (V₀ W₀ : HSp D) {χV χW : (AE D)ˣ →* Circle} {om : Om V W}
    (hom : IsWeilDatumO ψ V W χV χW om) (hV : V.rank % 2 = V₀.rank % 2) (hW : W.rank % 2 = W₀.rank % 2) :
    ∃ om₀, IsWeilDatumO ψ V₀ W₀ χV χW om₀ :=
  GlobalTheory.Unf.Inhab.exists_weil hom.std V₀ W₀ hom.hecS hom.hecT (Formalism.L2.Theta.resEta_parity hom.resS hV)
    (Formalism.L2.Theta.resEta_parity hom.resT hW)
def mkStep {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} (V₀ W₀ : HSp D) {χV χW : (AE D)ˣ →* Circle} {om : Om V W}
    (hom : IsWeilDatumO ψ V W χV χW om) (hV : V.rank % 2 = V₀.rank % 2) (hW : W.rank % 2 = W₀.rank % 2) (vW : Vol W) (ρ σ : ℕ) :
    Step ψ V V₀ W W₀ ρ σ :=
  ⟨χV, χW, om, (exists_core V₀ W₀ hom hV hW).choose, hom, (exists_core V₀ W₀ hom hV hW).choose_spec, vW,
    (GlobalTheory.Unf.Inhab.nonempty_volM D W.rank ρ).some, (GlobalTheory.Unf.Inhab.nonempty_volM D σ V₀.rank).some,
    (GlobalTheory.Unf.Inhab.nonempty_volU D ρ).some⟩
theorem cxp_le (hT : Formalism.IndefR.RecTie.TopMultH R) (t : T) : CXP R P t ≤ LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) :=
  fun F hF => (hT t).ge ((cxp_iff P t F).1 hF).1
theorem cp_le (t : T) (j : ℕ) : CP R P t j ≤ R.CC t j := fun F hF => ((cp_iff P t j F).1 hF).1
def rowOf (hCR : GlobalTheory.Published.CuspRapidDecay) (hl : R.toLevCh.Is A.μ0) (hm : R.IsModels) (hc : R.IsChain)
    (hT : Formalism.IndefR.RecTie.TopMultH R) (u : D.what₂.Word) (g : Fam.Geo D) (t : T) : RowCh R P u g t where
  vP j := if h : j + 1 < D.R.m then (vec_lev P hl t j (by omega) (hl.βY (j + 1) h) (hc.vY t j h)).choose else 0
  vT j h := (vec_lev P hl t (j + 1) (by omega) hl.βX (top_vec hc t j h)).choose
  sBF j ρ h := mkStep _ _ (hc.ωY t j (by omega)) (GlobalTheory.Unf.Inhab.even_im_hermitian_sub (g.bes j ρ h).d) (GlobalTheory.Unf.Inhab.even_im_hermitian_sub (g.jac j ρ h).d)
    (g.vol (j + 1)) ρ ρ
  sFB j σ h := mkStep _ _ (hc.ωY t (j + 1) (by omega)) (GlobalTheory.Unf.Inhab.even_im_hermitian_sub (g.jac j (σ + 1) h).d)
    (GlobalTheory.Unf.Inhab.even_im_hermitian_sub (g.bes (j + 1 + 1) σ (idx_step h)).d) (g.vol (j + 1 + 1)) (σ + 1) σ
  io j := if h : j + 1 < D.R.m then restr (R.ioY t j) (cp_le P t (j + 1)) (ioY_mem P hCR hl hm hc t j h) else 0
  ioT j h := restr (ioXT R t j h) (cxp_le P hT t) (top_mem P hCR hl hm hc t j h)
structure LiftLaws {c : Comm D} (t : Tup c) : Prop where
  sBF : ∀ j ρ h, (t.sBF j ρ h).om = t.om j ∧ (t.sBF j ρ h).vW = c.vol (j + 1)
  sFB : ∀ j σ h, (t.sFB j σ h).om = t.om (j + 1) ∧ (t.sFB j σ h).vW = c.vol (j + 1 + 1)
  pt : ∀ j, j + 1 < D.R.m → ∀ P, IsThetaFunO c.ψ _ _ (t.pt j P)
  ptT : ∀ j h P, IsThetaFunO c.ψ _ _ (t.ptT j h P)
  CC : ∀ j, j < D.R.m → ∃ J χ, t.CC j ≤ MultT c.θ (c.M j) J χ
  CT : ∃ J χ, t.CT ≤ MultT c.θ c.MT J χ
  io : ∀ j, j + 1 < D.R.m → ∀ (G : t.CC (j + 1)) P v,
    liftS (t.om j) (c.vol (j + 1)).μ (c.vol (j + 1)).𝓕 (G.1 v) (t.pt j P) = t.cI j • (t.io j G).1 (c.It j P v)
  ioT : ∀ j h (F : t.CT) P v,
    liftS (t.omT j h) c.volT.μ c.volT.𝓕 (F.1 v) (t.ptT j h P) = t.cI (j + 1) • (t.ioT j h F).1 (c.ItT j h P v)
  cI : ∀ j, j < D.R.m → t.cI j ≠ 0
def volSmul {V : HSp D} {ν : Measure (GA D V)} {𝓕 : Set (GA D V)} (h : ν.IsHaarMeasure ∧ IsFundamentalDomain (GQ V) 𝓕 ν)
    {c : ENNReal} (hc : c ≠ 0 ∧ c ≠ ⊤) : Vol V :=
  ⟨c • ν, 𝓕, by haveI := h.1; exact Measure.IsHaarMeasure.smul ν hc.1 hc.2, h.2.mono Measure.smul_absolutelyContinuous⟩
section Read
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {At : ColumnsAtT D.R C} {Pm : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C At Pm} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (K : ClassesAtPrimes M bad)
variable {K}
def valG {K : ClsPTied u} (V : ValPTied u K) : ValuationAtPrimes K.toG fun _ => False :=
  ⟨V.sg, V.eW, V.ptC, V.ipP, V.rat, fun _ h => h.elim⟩
end Read
section Real
open GlobalTheory.MiS
variable {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX} (W : RealPack ex) (u : D.what₂.Word)
def colBase (ψ : (D.chTw u D.what₂.mu0).cls D.R.m → (D.chTw u D.what₂.mu0).Y D.R.m → ℂ) :
    (D.mem u).C.cls D.R.m → (D.mem u).C.Y D.R.m → ℂ :=
  Eq.rec (motive := fun C _ => C.cls D.R.m → C.Y D.R.m → ℂ) ψ (D.memberColumns_twistedChain_base u)
variable {W}
def colOne (C : ColumnChain D.R D.what₂.Tau (D.hcW u)) (om : ∀ j, Om (D.sp.X j) (D.sp.X (j + 1))) : ColCh u C where
  kom := om
  Ch _ := Unit
  dd _ _ _ := Finsupp.single 0 1
  e _ _ := Finsupp.single 1 1
  eT _ _ _ := Finsupp.single 1 1
  Ram _ := Set.univ
  S _ := id
  rd _ _ _ _ := 0
  cV _ := 1
  cK _ := 1
  cP := 1
end Real
end GlobalTheory.Fam.FamInhab
end


