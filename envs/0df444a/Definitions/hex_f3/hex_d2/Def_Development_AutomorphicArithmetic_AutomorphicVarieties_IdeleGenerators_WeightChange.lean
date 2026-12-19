-- Prove2me | Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T13:01:46.738559+00:00
-- url     : https://prove2.me/theorems/f3d25251-32ef-5692-8584-43f6bee0bade
-- title:
--   Weight Change
-- statement:
--   Definitions and structural lemmas for Weight Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/WeightChange.lean

import Definitions.hex_9c.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_Hilbert
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_2f.hex_47.Thm_Formalism_BehrendSets_E4_residue
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_7f.hex_38.Thm_Formalism_GM_M_SSD_Good_one
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d4.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S8_residue
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_a8.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_one
import Theorems.hex_ff.hex_19.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_one
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_7a.hex_3a.Thm_Formalism_L2_G_Pend_adj
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_07.hex_7d.Thm_Formalism_L2_Host_Frame_galOf
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1b.hex_4f.Thm_Formalism_L2_SG_Pf_BunEx_Unip_adj
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_cd.hex_c4.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_adj
import Theorems.hex_7a.hex_78.Thm_Formalism_L2_Th1_B_cube
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b5.hex_b9.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_one
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_dd.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_one
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_8c.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_one
import Theorems.hex_8b.hex_d7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_one
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_3e.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_one
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_74.hex_38.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_one
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_d9.hex_46.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_one
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_62.hex_08.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_one
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_f9.hex_a7.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_one
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_ac.hex_7e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_one
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ce.hex_b3.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_one
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_be.hex_0e.Thm_GlobalTheory_CMVal_IdealIdele_ind
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_4f.hex_2e.Thm_GlobalTheory_Fc_Built_ind
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_80.hex_1c.Thm_GlobalTheory_LamTie_TeichTriv_one
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_03.hex_44.Thm_GlobalTheory_PsiSpread_Extends_cube
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_62.hex_94.Thm_GlobalTheory_Svd_StdTie_ind
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_55.hex_32.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_one_cee0c40bd8b2
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_7e.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_one_6713af968f81
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
namespace UpperTheory.V.Sd
structure Hypotheses4 : Prop where
  h : Af.HypothesesH
  hida : Published.HidaGal
  adj : Published.AdjointLift
  cube : Published.SymCube
  ind : Published.QuadInduction
  eis : Published.HilbertEisOne
  one : Published.HilbertOne
def HypothesesOf : Prop := Af.HypothesesH → Published.HidaGal → Published.AdjointLift → Hypotheses₂
abbrev Pl (F : Type) [Field F] : Type := HeightOneSpectrum (𝓞 F)
open Classical in

def levL {F : Type} [Field F] (l : ℕ) (c : Pl F → ℕ) (w : Pl F) : ℕ := if ((l : ℕ) : 𝓞 F) ∈ w.asIdeal then 1 else c w
open Classical in

def eisT {F : Type} [Field F] [NumberField F] (l : ℕ) (ω : HChar F) (c : Pl F → ℕ) (P : Set (Pl F)) (w : Pl F) : ℂ :=
  if ((l : ℕ) : 𝓞 F) ∈ w.asIdeal then (if w ∈ P then ((ω.val w : ℂˣ) : ℂ) else 1) else if c w = 0 then 1 + ((ω.val w : ℂˣ) : ℂ) else 1
def ExpUnique : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : GA F 2 → ℂ) (k : ℕ) c₀ c₀' a a', HasExp φ k c₀ a → HasExp φ k c₀' a' →
    c₀ = c₀' ∧ ∀ 𝔪, 𝔪 ≠ ⊥ → a 𝔪 = a' 𝔪
def StrongApp : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (K : Subgroup (GL (Fin 2) (Af F))), IsOpen (K : Set (GL (Fin 2) (Af F))) →
    ∀ g : GA F 2, ∃ (γ : GL (Fin 2) F) (h : GL (Fin 2) (TR.Rinf F)) (y : (Af F)ˣ) (u : GL (Fin 2) (Af F)), u ∈ K ∧
      (∀ v, 0 < (h : Matrix (Fin 2) (Fin 2) (TR.Rinf F)).det v) ∧ g = ratGL F 2 γ * (TR.infGL F 2 h * finGL F 2 (aff y 0 * u))
def ExpInj : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ), 1 ≤ k → ∀ (c : Pl F → ℕ) (ω : HChar F), IsOfFinOrder ω →
    ∀ φ : TR.Sm F 2, IsHol k c ω φ → ∀ c₀ a, HasExp φ.1 k c₀ a → (∀ 𝔪, 𝔪 ≠ ⊥ → a 𝔪 = 0) → φ = 0
def HolLin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (c : Pl F → ℕ) (ω : HChar F),
    IsHol k c ω 0 ∧ HasExp (0 : GA F 2 → ℂ) k 0 0 ∧
    (∀ (φ ψ : TR.Sm F 2) (z : ℂ), IsHol k c ω φ → IsHol k c ω ψ → IsHol k c ω (φ + z • ψ)) ∧
    (∀ (φ ψ : GA F 2 → ℂ) (z : ℂ) c₀ a d₀ b, HasExp φ k c₀ a → HasExp ψ k d₀ b → HasExp (φ + z • ψ) k (c₀ + z • d₀) (a + z • b)) ∧
    ∀ (φ : TR.Sm F 2) (c' : Pl F → ℕ), c ≤ c' → IsHol k c ω φ → IsHol k c' ω φ
def HolMul : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (k k' : ℕ) (c : Pl F → ℕ)
    (ω : HChar F), IsOfFinOrder ω → ∀ (φ ψ : TR.Sm F 2) a d₀ b, IsHol k c ω φ → IsHol k' (fun _ => 0) 1 ψ → HasExp φ.1 k 0 a →
    HasExp ψ.1 k' d₀ b → (∀ 𝔪, 𝔪 ≠ ⊥ → ‖ι.symm (a 𝔪)‖ ≤ 1) → (∀ y, ‖ι.symm (d₀ y) - 1‖ < 1) → (∀ 𝔪, 𝔪 ≠ ⊥ → ‖ι.symm (b 𝔪)‖ < 1) →
    ∃ (χ : TR.Sm F 2) (a' : Ideal (𝓞 F) → ℂ), IsHol (k + k') c ω χ ∧ HasExp χ.1 (k + k') 0 a' ∧
      ∀ 𝔪, 𝔪 ≠ ⊥ → ‖ι.symm (a' 𝔪 - a 𝔪)‖ < 1
open Classical in

def HolB : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (c : Pl F → ℕ) (ω : HChar F) (φ : TR.Sm F 2) c₀ a (w : Pl F),
    IsHol k c ω φ → HasExp φ.1 k c₀ a → ∃ (ψ : TR.Sm F 2) (u : (Af F)ˣ), IsHol k (Function.update c w (c w + 1)) ω ψ ∧
      HasExp ψ.1 k (fun y => c₀ (y * u)) (coefDiv a w.asIdeal)
def UopSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) (w.adicCompletion F)) V) (c : ℕ) (v : V), v ∈ Hi.fixd ρ (K1 w c) →
    Uop w ρ c v ∈ Hi.fixd ρ (K1 w c) ∧
    ∀ S : Finset (w.adicCompletionIntegers F), Set.BijOn (IsLocalRing.residue _) (S : Set (w.adicCompletionIntegers F)) Set.univ →
      Uop w ρ c v = ∑ u ∈ S, ρ (aff (atFin w (unif w)) (u : w.adicCompletion F)) v +
        if c = 0 then ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) (atFin w (unif w)) * (aff (atFin w (unif w)) 0)⁻¹) v else 0
def HolHk : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ), 1 ≤ k → ∀ (c : Pl F → ℕ) (ω : HChar F), IsOfFinOrder ω →
    ∀ φ : TR.Sm F 2, IsHol k c ω φ → ∀ w : Pl F, IsHol k c ω (hk k w (c w) φ) ∧
      (∀ w' : Pl F, hk k w (c w) (hk k w' (c w') φ) = hk k w' (c w') (hk k w (c w) φ)) ∧
      ∀ c₀ a, HasExp φ.1 k c₀ a → ∃ c₀', HasExp (hk k w (c w) φ).1 k c₀' (hkCoef k c ω w a)
def HolCap : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (c : Pl F → ℕ) (ω : HChar F), IsOfFinOrder ω →
    ∀ φ : TR.Sm F 2, IsHol k c ω φ → TR.lie F 2 (TR.oneL F 2) φ = 0 ∧
      ∀ v (u : ℂ), TR.cap v u φ = ((u + ((k : ℂ) - 1) / 2) * (u - ((k : ℂ) - 1) / 2)) • φ
def HolFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → ∀ ω : HChar F, IsOfFinOrder ω →
    FiniteDimensional ℂ (Submodule.span ℂ {φ : TR.Sm F 2 | IsHol k c ω φ})
def HolLift : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (k : ℕ), 1 ≤ k →
    ∀ (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → ∀ ω : HChar F, IsOfFinOrder ω → ∀ (φ : TR.Sm F 2) c₀ a (t : Pl F → ℂ), IsHol k c ω φ →
    HasExp φ.1 k c₀ a → (∀ 𝔪, 𝔪 ≠ ⊥ → ‖ι.symm (a 𝔪)‖ ≤ 1) → ‖ι.symm (a ⊤)‖ = 1 → (∀ w, ‖ι.symm (t w)‖ ≤ 1) →
    (∀ w 𝔪, 𝔪 ≠ ⊥ → ‖ι.symm (hkCoef k c ω w a 𝔪 - t w * a 𝔪)‖ < 1) →
    ∃ ψ lam, IsEigHol k c ω ψ lam ∧ ∀ w, ‖ι.symm (lam w - t w)‖ < 1
def Emix : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (ω : HChar F) (c : Pl F → ℕ),
    IsOfFinOrder ω → (∀ v, ω.locInf v (-1) = -1) → (∀ w, IsCondAt w ω (c w)) → (∃ w, c w ≠ 0) →
    (∀ w : Pl F, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → c w = 0) → ∀ P : Set (Pl F), (∃ w ∈ P, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal) →
    ∃ (φ : TR.Sm F 2) (a : Ideal (𝓞 F) → ℂ), IsHol 1 (levL l c) ω φ ∧ HasExp φ.1 1 0 a ∧ a ⊤ = 1 ∧
      (∀ 𝔪, 𝔪 ≠ ⊥ → ‖ι.symm (a 𝔪)‖ ≤ 1) ∧ ∀ w 𝔪, 𝔪 ≠ ⊥ → hkCoef 1 (levL l c) ω w a 𝔪 = eisT l ω c P w * a 𝔪
def LocEig : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (μ₁ μ₂ : (w.adicCompletion F)ˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (Φ : GL (Fin 2) (w.adicCompletion F) → V), Φ ≠ 0 →
    (∀ (a d : (w.adicCompletion F)ˣ) (x : w.adicCompletion F) g,
      Φ (Matrix.GeneralLinearGroup.scalar (Fin 2) d * aff (a / d) x * g) = ((μ₁ a * μ₂ d : ℂˣ) : ℂ) • Φ g) →
    ∀ (c : ℕ) (lam : ℂ), Φ ∈ Hi.fixd (Hi.rtr ℂ _ V) (K1 w c) → Uop w (Hi.rtr ℂ _ V) c Φ = lam • Φ →
    (c = 0 → (∀ x, IsUnitAt w x → μ₁ x = 1 ∧ μ₂ x = 1) ∧
      lam = (normV w : ℂ) * (μ₁ (atFin w (unif w)) : ℂ) + (μ₂ (atFin w (unif w)) : ℂ)) ∧
    (c ≠ 0 → lam = 0 ∨ ((∀ x, IsUnitAt w x → μ₁ x = 1) ∧ lam = (normV w : ℂ) * (μ₁ (atFin w (unif w)) : ℂ)) ∨
      ((∀ x, IsUnitAt w x → μ₂ x = 1) ∧ lam = (μ₂ (atFin w (unif w)) : ℂ)))
def HolEis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ), 1 ≤ k → ∀ (c : Pl F → ℕ), {w | c w ≠ 0}.Finite →
    ∀ ω : HChar F, IsOfFinOrder ω → ∀ φ lam, IsEigHol k c ω φ lam → ¬ TR.IsCuspForm φ →
    ∃ η₁ η₂ : HChar F, IsOfFinOrder η₁ ∧ IsOfFinOrder η₂ ∧ η₁ * η₂ = ω ∧
      (∀ w, c w = 0 → η₁.UnrAt w ∧ η₂.UnrAt w ∧ lam w = (η₁.val w : ℂˣ) + (η₂.val w : ℂˣ) * (normV w : ℂ) ^ (k - 1)) ∧
      ∀ w, c w ≠ 0 → lam w = 0 ∨ (η₁.UnrAt w ∧ lam w = (η₁.val w : ℂˣ)) ∨
        (η₂.UnrAt w ∧ lam w = (η₂.val w : ℂˣ) * (normV w : ℂ) ^ (k - 1))
def PropMHol : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (ι : Qbar l ≃+* ℂ) (ω : HChar F)
    (c : Pl F → ℕ), IsOfFinOrder ω → (∀ v, ω.locInf v (-1) = -1) → (∀ w, IsCondAt w ω (c w)) → (∃ w, c w ≠ 0) →
    (∀ w : Pl F, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → c w = 0) → ∀ P : Set (Pl F),
    (∃ w ∈ P, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal ∧ ¬ ‖ι.symm (ω.val w : ℂˣ) - 1‖ < 1) →
    (∃ w ∉ P, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal ∧ ¬ ‖ι.symm (ω.val w : ℂˣ) - 1‖ < 1) →
    ∀ B : ℕ, ∃ k ≥ B, l - 1 ∣ k ∧ ∃ φ lam, IsEigHol (k + 1) (levL l c) ω φ lam ∧ TR.IsCuspForm φ ∧
      ∀ w, ‖ι.symm (lam w - eisT l ω c P w)‖ < 1
def HolRep : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ), 2 ≤ k → ∀ (c : Pl F → ℕ) (ω : HChar F), IsOfFinOrder ω →
    ∀ φ lam, IsEigHol k c ω φ lam → TR.IsCuspForm φ → ∃ π : TR.CuspSub F 2, π.IsRegAlg ∧ (∃ χ : HChar F, π.Polarized χ) ∧
      (∀ v, π.HasInfChar v (infOf ![0, 1 - (k : ℤ)])) ∧ (∀ w, HasU w (π.locRep w) (c w) (lam w)) ∧
      ∀ w, c w = 0 → ∃ B, π.HasSat w B ∧ ((algSat 2 (normV w) B).map fun b => X - C b).prod =
        X ^ 2 - C (lam w) * X + C ((ω.val w : ℂˣ) * (normV w : ℂ) ^ (k - 1))
def PropM : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ∀ (ι : Qbar l ≃+* ℂ) (ξ : G F Ω →* (Qbar l)ˣ), IsOpen (ξ.ker : Set (G F Ω)) → (∀ c, IsConjEl c → ξ c = -1) →
    (∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → Ine (F := F) A ≤ ξ.ker) → (∃ A : ValuationSubring Ω, ¬ Ine (F := F) A ≤ ξ.ker) →
    ∀ P : Set (Pl F),
    (∃ w ∈ P, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal ∧ ∃ A, IsPlaceOver A w ∧ ∃ σ ∈ Dec (F := F) A, ¬ Cong (ξ σ) 1) →
    (∃ w ∉ P, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal ∧ ∃ A, IsPlaceOver A w ∧ ∃ σ ∈ Dec (F := F) A, ¬ Cong (ξ σ) 1) →
    ∀ B : ℕ, ∃ k ≥ B, l - 1 ∣ k ∧ ∃ c a π r, OrdForm ι ξ (-(k : ℤ)) c (fun _ => ![0, -(k : ℤ)]) a π r ∧ ResSum r ![1, ξ] ∧
      ∀ (w : Pl F), ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → ∀ A, IsPlaceOver A w → ∀ σ : G F Ω, IsFrob A (normV w) σ →
        (w ∈ P → a w = (ξ σ⁻¹ : (Qbar l)ˣ)) ∧ (w ∉ P → a w = 1)
def SplitL (F : Type) [Field F] [NumberField F] (l : ℕ) : Prop :=
  ∀ w : Pl F, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → Ideal.absNorm w.asIdeal = l ∧ ((l : ℕ) : 𝓞 F) ∉ w.asIdeal ^ 2
def GlobVec : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : TR.CuspSub F 2) (c : Pl F → ℕ), {w | c w ≠ 0}.Finite →
    ∀ lam : Pl F → ℂ, (∀ w, c w = 0 → HasFixed (π.locRep w) (K1 w 0)) → (∀ w, c w ≠ 0 → HasU w (π.locRep w) (c w) (lam w)) →
    ∃ (v : π.V) (mu : Pl F → ℂ), v ≠ 0 ∧ (∀ w, c w ≠ 0 → mu w = lam w) ∧
      ∀ w, v ∈ Hi.fixd (π.locRep w) (K1 w (c w)) ∧ Uop w (π.locRep w) (c w) v = mu w • v
def WeightChange : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    Even (Module.finrank ℚ F) → SplitL F l → ∀ (ι : Qbar l ≃+* ℂ) (ξ : G F Ω →* (Qbar l)ˣ) s c m a π r, OrdForm ι ξ s c m a π r →
    (∃ u, c u ≠ 0 ∧ normV u = 2) → ∀ m' : Pl F → Fin 2 → ℤ,
    (∀ w : Pl F, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → m' w 1 + 2 ≤ m' w 0 ∧ m' w 0 + m' w 1 = s ∧ ((l : ℤ) - 1) ∣ m' w 0 - m w 0) →
    ∃ π' r', OrdForm ι ξ s c m' a π' r' ∧ ∀ g i, ‖(r' g : Matrix (Fin 2) (Fin 2) (Qbar l)).charpoly.coeff i -
      (r g : Matrix (Fin 2) (Fin 2) (Qbar l)).charpoly.coeff i‖ < 1
def JacqOfU : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (σ : SmIrr (GL (Fin 2) (w.adicCompletion F))) (c : ℕ) (lam : ℂˣ), c ≠ 0 →
    HasU w σ.ρ c lam → ∃ (μ₁ μ₂ : (w.adicCompletion F)ˣ →* ℂˣ) (L : σ.V →ₗ[ℂ] ℂ), L ≠ 0 ∧ (∀ x, IsUnitAt w x → μ₁ x = 1) ∧
      (normV w : ℂ) * (μ₁ (atFin w (unif w)) : ℂ) = lam ∧ ∀ (a d : (w.adicCompletion F)ˣ) (x : w.adicCompletion F) v,
        L (σ.ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) d * aff (a / d) x) v) = ((μ₁ a * μ₂ d : ℂˣ) : ℂ) * L v
def OrdAway : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (ξ : G F Ω →* (Qbar l)ˣ) s c m a π r, OrdForm ι ξ s c m a π r → TypeAway r ![1, ξ]
def OrdAbove : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    SplitL F l → ∀ (ι : Qbar l ≃+* ℂ) (ξ : G F Ω →* (Qbar l)ˣ) s c m a π r, OrdForm ι ξ s c m a π r →
    ∀ w : Pl F, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → ∀ A, IsPlaceOver A w →
      ∃ κ : Fin 2 → ↥(Dec (F := F) A) →* (Qbar l)ˣ, IsFlagOn r (Dec (F := F) A) κ ∧
        (∀ i (g : ↥(Dec (F := F) A)), (g : G F Ω) ∈ Ine (F := F) A → κ i g = cycBar F Ω l g ^ m w i) ∧
        ∀ σ : ↥(Dec (F := F) A), IsFrob A (normV w) (σ : G F Ω) →
          ‖((κ 0 σ⁻¹ * cycBar F Ω l (σ : G F Ω) ^ m w 0 : (Qbar l)ˣ) : Qbar l) - a w‖ < 1
def OrdIrr : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    SplitL F l → ∀ (ι : Qbar l ≃+* ℂ) (ξ : G F Ω →* (Qbar l)ˣ) s c m a π r, OrdForm ι ξ s c m a π r → IsIrr r
def MixSeed : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    Even (Module.finrank ℚ F) → SplitL F l → ∀ (ι : Qbar l ≃+* ℂ) (ξ : G F Ω →* (Qbar l)ˣ), IsOpen (ξ.ker : Set (G F Ω)) →
    (∀ c, IsConjEl c → ξ c = -1) → (∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → Ine (F := F) A ≤ ξ.ker) →
    (∃ (u : Pl F) (A : ValuationSubring Ω), normV u = 2 ∧ IsPlaceOver A u ∧ ¬ Ine (F := F) A ≤ ξ.ker) → (∃ g, ¬ Cong (ξ g ^ 2) 1) →
    (∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ σ ∈ Dec (F := F) A, ¬ Cong (ξ σ) 1) →
    ∀ P : Set (Pl F), (∃ w ∈ P, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal) → (∃ w ∉ P, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal) →
    ∃ (k t : ℕ) (π : TR.CuspSub F 2) (r : G F Ω →* GL (Fin 2) (Qbar l)), 2 ≤ k ∧ 2 ≤ t ∧ l - 1 ∣ k ∧ l - 1 ∣ t ∧
      Continuous r ∧ IrrOpen r ∧ AttR ι r π ∧ Matrix.GeneralLinearGroup.det.comp r = cycBar F Ω l ^ k * ξ ∧ ResSum r ![1, ξ] ∧
      TypeAway r ![1, ξ] ∧ ∀ w : Pl F, ((l : ℕ) : 𝓞 F) ∈ w.asIdeal →
        (w ∈ P → (∀ A, IsPlaceOver A w → OrdAt r ![(k : ℤ) + t, -(t : ℤ)] ![ξ, 1] A) ∧ ∀ τ : F →+* Qbar l, EmbAt w τ →
          π.HasInfChar (InfinitePlace.mk (ι.toRingHom.comp τ)) (infOf ![(k : ℤ) + t, -(t : ℤ)])) ∧
        (w ∉ P → (∀ A, IsPlaceOver A w → OrdAt r ![(k : ℤ), 0] ![1, ξ] A) ∧ ∀ τ : F →+* Qbar l, EmbAt w τ →
          π.HasInfChar (InfinitePlace.mk (ι.toRingHom.comp τ)) (infOf ![(k : ℤ), 0]))
def IndAut : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsTotallyReal E] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra E Ω],
    Module.finrank ℚ E = 2 → ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (π : TR.CuspSub E 2) (r : G E Ω →* GL (Fin 2) (Qbar l))
    (m m' : Fin 2 → ℤ), AttR ι r π → (∃ v v', v ≠ v' ∧ π.HasInfChar v (infOf m) ∧ π.HasInfChar v' (infOf m')) →
    Function.Injective ![m 0, m 1, m' 0, m' 1] → ∀ R : G ℚ Ω →* GL (Fin 4) (Qbar l), IsSSRep R →
    (∀ t : G ℚ Ω, t ∉ galOf ℚ E Ω →
      (∀ g g' : G E Ω, galEmb ℚ E Ω g' = t⁻¹ * galEmb ℚ E Ω g * t →
        (R (galEmb ℚ E Ω g) : Matrix (Fin 4) (Fin 4) (Qbar l)).charpoly =
          (r g : Matrix (Fin 2) (Fin 2) (Qbar l)).charpoly * (r g' : Matrix (Fin 2) (Fin 2) (Qbar l)).charpoly) ∧
      ∀ g : G E Ω, galEmb ℚ E Ω g = t * t →
        (R t : Matrix (Fin 4) (Fin 4) (Qbar l)).charpoly = (r g : Matrix (Fin 2) (Fin 2) (Qbar l)).charpoly.comp (X ^ 2)) →
    IsAutR ι R
def FinCoef : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (n : ℕ)
    (r : Γ →* GL (Fin n) (Qbar l)), Continuous r → ∃ E : IntermediateField ℚ_[l] (Qbar l), FiniteDimensional ℚ_[l] E ∧
      ∀ g i j, r g i j ∈ E
end UpperTheory.V.Sd


