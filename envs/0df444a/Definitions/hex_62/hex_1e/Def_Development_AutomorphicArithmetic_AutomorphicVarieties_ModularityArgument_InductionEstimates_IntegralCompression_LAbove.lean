-- Prove2me | Definitions.hex_62.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_LAbove
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_LAbove
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:26:09.551653+00:00
-- url     : https://prove2.me/theorems/621e4fed-fd87-5952-a5fa-5d0e2289ca7e
-- title:
--   LAbove
-- statement:
--   Definitions and structural lemmas for LAbove, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IntegralCompression/LAbove.lean

import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_HeckeInj
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Definitions.hex_26.hex_9d.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_KTypeExist
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_40.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_bd
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_d0.hex_2a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_bd
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_Col_GFamS_PosH_good
import Theorems.hex_8c.hex_d7.Thm_Formalism_L2_Col_GFam_PosH_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_7b.hex_fe.Thm_Formalism_L2_NC_HC_At_inv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_1f.hex_c0.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_inv
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_ad.hex_98.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_inj
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_05.hex_3b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_reindex
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_aa.hex_ff.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_reindex
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_1d.hex_a8.Thm_GlobalTheory_BigOn_CoreTies_inj
import Theorems.hex_e3.hex_24.Thm_GlobalTheory_CMVal_Euler_LocIn_inv
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_ConstLie_Tr_inj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_6d.hex_05.Thm_GlobalTheory_DivDual_Dv_inv
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GalChar_AlmostIn_inv
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_73.hex_d8.Thm_GlobalTheory_LamTie_TeichTriv_inv
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MemLoc_PdEx_fix
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_VecInv_Stab_inv
import Theorems.hex_4f.hex_10.Thm_GlobalTheory_VecInv_UnrOff_inv
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Whittaker_BiEquivariantSigmaInvariant_inv
import Theorems.hex_1a.hex_90.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_inv_e1899a1474fc
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_87.hex_82.Thm_PI_TOW_LiftW_inj
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_bf.hex_aa.Thm_UpperTheory_V_Lev_Cmp_left
import Theorems.hex_d7.hex_c5.Thm_UpperTheory_V_Lev_Cmp_right
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Filter Topology Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.ArchWhittakerC UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 PositivityTheory.Rg.Tf.Core
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E
open scoped ComplexConjugate Classical
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA
abbrev U4 : Type := unitaryGroup (Fin (2 + 2)) ℂ
instance : MeasurableSpace U4 := borel _
instance : BorelSpace U4 := ⟨rfl⟩
def bd (a b : U2) : U4 :=
  Classical.epsilon fun k : U4 => (k : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℂ) =
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (a : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (b : Matrix (Fin 2) (Fin 2) ℂ))
def w4 : U4 :=
  Classical.epsilon fun k : U4 => (k : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℂ) =
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
def dg (θ : Fin (2 + 2) → ℝ) : U4 :=
  Classical.epsilon fun k : U4 => (k : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℂ) = diagonal fun i => Complex.exp (Complex.I * θ i)
def chi (ν : Fin (2 + 2) → ℤ) (θ : Fin (2 + 2) → ℝ) : ℂ := Complex.exp (Complex.I * ∑ i, (ν i : ℂ) * θ i)
structure Haar4 (μ : Measure U4) : Prop where
  prob : IsProbabilityMeasure μ
  left : ∀ k, MeasurePreserving (k * ·) μ μ
  right : ∀ k, MeasurePreserving (· * k) μ μ
  inv : MeasurePreserving (·⁻¹) μ μ
def Exp (ψ : U4 → ℂ) (μ : Fin (2 + 2) → ℤ) (good good' : (Fin (2 + 2) → ℤ) → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (j₀ : J) (a b : J → U4 → ℂ) (ν : J → Fin (2 + 2) → ℤ),
    (∀ j, Continuous (a j) ∧ Continuous (b j)) ∧ (∀ h k, ψ (h * k) = ∑ j, a j h * b j k) ∧ a j₀ = ψ ∧ b j₀ = ψ ∧ ν j₀ = μ ∧
    (∀ j θ h, a j (h * dg θ) = chi (ν j) θ * a j h ∧ a j (dg θ * h) = chi μ θ * a j h ∧ b j (dg θ * h) = chi (ν j) θ * b j h) ∧
    (∀ j, good (ν j)) ∧ ∀ j, j ≠ j₀ → good' (ν j)
def WExp (ψ : U4 → ℂ) (μ : Fin (2 + 2) → ℤ) : Prop := Exp ψ μ (fun ν => ∑ i, ν i ^ 2 ≤ ∑ i, μ i ^ 2) fun ν => ν ≠ μ
def OExp (π : Equiv.Perm (Fin (2 + 2))) (ψ : U4 → ℂ) (μ : Fin (2 + 2) → ℤ) : Prop :=
  Exp ψ μ (fun ν => ∀ (w : Equiv.Perm (Fin (2 + 2))) (y : Fin (2 + 2) → ℤ), Antitone (y ∘ π) → ∑ i, ν i * y (w i) ≤ ∑ i, μ i * y i)
    fun ν => ∑ i, ν (π i) * (-(i : ℤ)) < ∑ i, μ (π i) * (-(i : ℤ))
def en (i j : Fin (2 + 2)) (k : U4) : ℂ := (k : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℂ) i j
def T (n : ℕ) (q : ℤ) (k : U2) : ℂ := ((KT.normSqInt n q : ℝ) : ℂ)⁻¹ * conj (KT.psi n q n k)
def Above (n : ℕ) (q : ℤ) (n' : ℕ) (q' : ℤ) : Prop := n ≤ n' ∧ (n' : ℤ) + 2 * q' = n + 2 * q
def wt (n : ℕ) (q : ℤ) (n' : ℕ) (q' : ℤ) : Fin (2 + 2) → ℤ := ![n + q, q, n' + q', q']
structure Coef (ψ : U4 → ℂ) (n : ℕ) (q : ℤ) (n' : ℕ) (q' : ℤ) : Prop where
  exp : WExp ψ (wt n q n' q')
  star : ∀ k, ψ k⁻¹ = conj (ψ k)
  res : ∀ a b, ψ (bd a b) = KT.psi n q n a * KT.psi n' q' n' b
def eOf (μ : Measure U4) (ψ : U4 → ℂ) (k : U4) : ℂ := ((∫ h, ‖ψ h‖ ^ 2 ∂μ : ℝ) : ℂ)⁻¹ * conj (ψ k)
def RFix {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (e Φ : G → ℂ) : Prop := ∀ g, ∫ k, e k * Φ (g * k) ∂μ = Φ g
structure Idem {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G) (e : G → ℂ) : Prop where
  cont : Continuous e
  star : ∀ k, e k⁻¹ = conj (e k)
  idem : ∀ k, ∫ h, e h * e (h⁻¹ * k) ∂μ = e k
def LAbove {G : Type} [Group G] (j : U2 → G) (n : ℕ) (q : ℤ) (Φ : G → ℂ) : Prop :=
  ∀ n' q', ¬ Above n q n' q' → ∀ (l : U2) (k : G), ∫ m, conj (KT.psi n' q' n' m) * Φ (j (l * m) * k) ∂μK = 0
structure Ext (μ : Measure U4) (e : U4 → ℂ) (n : ℕ) (q : ℤ) (n' : ℕ) (q' : ℤ) (x : U4) : Prop where
  idem : Idem μ e
  fix : ∀ Φ : U4 → ℂ, Continuous Φ → RFix μ e Φ → ∀ g, ∫ m, T n q m * Φ (g * bd m 1 * x) ∂μK = Φ (g * x) ∧
    ∫ m, T n' q' m * Φ (g * bd 1 m * x) ∂μK = Φ (g * x)
  inj : ∀ Φ : U4 → ℂ, Continuous Φ → RFix μ e Φ → LAbove (fun m => bd m 1) n q Φ → LAbove (fun m => bd 1 m) n' q' Φ →
    (∀ a b, Φ (bd a b * x) = 0) → Φ = 0
  ex : ∃ ψ : U4 → ℂ, Continuous ψ ∧ RFix μ e ψ ∧ ∀ a b, ψ (bd a b * x) = conj (T n q a) * conj (T n' q' b)
structure ExtP {ι : Type} [Fintype ι] (μ : Measure U4) (e : ι → U4 → ℂ) (n : ι → ℕ) (q : ι → ℤ) (n' : ι → ℕ) (q' : ι → ℤ)
    (x : ι → U4) : Prop where
  idem : Idem (Measure.pi fun _ : ι => μ) fun k => ∏ i, e i (k i)
  fix : ∀ Φ : (ι → U4) → ℂ, Continuous Φ → RFix (Measure.pi fun _ => μ) (fun k => ∏ i, e i (k i)) Φ → ∀ g,
    ∫ m : ι → U2, (∏ i, T (n i) (q i) (m i)) * Φ (g * (fun i => bd (m i) 1) * x) ∂(Measure.pi fun _ => μK) = Φ (g * x) ∧
    ∫ m : ι → U2, (∏ i, T (n' i) (q' i) (m i)) * Φ (g * (fun i => bd 1 (m i)) * x) ∂(Measure.pi fun _ => μK) = Φ (g * x)
  inj : ∀ Φ : (ι → U4) → ℂ, Continuous Φ → RFix (Measure.pi fun _ => μ) (fun k => ∏ i, e i (k i)) Φ →
    (∀ i, LAbove (fun m => (Pi.mulSingle i (bd m 1) : ι → U4)) (n i) (q i) Φ) →
    (∀ i, LAbove (fun m => (Pi.mulSingle i (bd 1 m) : ι → U4)) (n' i) (q' i) Φ) →
    (∀ a b : ι → U2, Φ ((fun i => bd (a i) (b i)) * x) = 0) → Φ = 0
  ex : ∃ ψ : (ι → U4) → ℂ, Continuous ψ ∧ RFix (Measure.pi fun _ => μ) (fun k => ∏ i, e i (k i)) ψ ∧
    ∀ a b : ι → U2, ψ ((fun i => bd (a i) (b i)) * x) = conj (∏ i, T (n i) (q i) (a i)) * conj (∏ i, T (n' i) (q' i) (b i))
structure Co (K : Type) [Field K] [NumberField K] (ι : Type) where
  c : mixedEmbedding.mixedSpace K ≃+* (ι → ℂ)
  Ψ : ∀ n, archGroup K n ≃ₜ* (ι → GL (Fin n) ℂ)
  Φ : ∀ n, archCompact K n ≃ₜ* (ι → unitaryGroup (Fin n) ℂ)
  Ψ_val : ∀ n (g : archGroup K n) i a b, (Ψ n g i : Matrix (Fin n) (Fin n) ℂ) a b =
    c ((show Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K) from (g.1 : ArchMatrix K n)) a b) i
  Φ_val : ∀ n (k : archCompact K n) i, (Φ n k i : Matrix (Fin n) (Fin n) ℂ) = (Ψ n (k : archGroup K n) i : Matrix (Fin n) (Fin n) ℂ)
section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (C : Co K ι)
def Co.gl (i : ι) (g : GL (Fin 2) ℂ) : G1 K 2 := archP K 2 ((C.Ψ 2).symm (Pi.mulSingle i g))
def Co.un (i : ι) (m : U2) : G1 K 2 := arc1 ((C.Φ 2).symm (Pi.mulSingle i m))
def Co.κ₂ : Measure (archCompact K 2) := Measure.map (C.Φ 2).symm (Measure.pi fun _ => μK)
def Co.κ₄ (μ : Measure U4) : Measure (archCompact K (2 + 2)) := Measure.map (C.Φ (2 + 2)).symm (Measure.pi fun _ => μ)
def Co.p (n : ι → ℕ) (q : ι → ℤ) (k : archCompact K 2) : ℂ := ∏ i, T (n i) (q i) (C.Φ 2 k i)
def Co.e (e : ι → U4 → ℂ) (k : archCompact K (2 + 2)) : ℂ := ∏ i, e i (C.Φ (2 + 2) k i)
variable (μ : Measure (G1 K 2)) [μ.IsHaarMeasure]
def Co.Pi (i : ι) (n : ℕ) (q : ℤ) (v : LL μ) : LL μ := ∫ m, T n q m • rightRegularRep (Gam K 2) μ (C.un i m) v ∂μK
def Co.MinAt (τ : Submodule ℂ (LL μ)) (i : ι) (n : ℕ) (q : ℤ) : Prop :=
  (∃ v ∈ τ, C.Pi μ i n q v ≠ 0) ∧ ∀ n' q', ¬ Above n q n' q' → ∀ v ∈ τ, C.Pi μ i n' q' v = 0
end
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA


