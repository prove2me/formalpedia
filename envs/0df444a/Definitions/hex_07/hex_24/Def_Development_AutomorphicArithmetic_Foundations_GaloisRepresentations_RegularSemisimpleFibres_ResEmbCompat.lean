-- Prove2me | Definitions.hex_07.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_ResEmbCompat
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_ResEmbCompat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:44:48.148017+00:00
-- url     : https://prove2.me/theorems/0724bbb0-f508-59a5-ba43-e50651245804
-- title:
--   Res Emb Compat
-- statement:
--   Definitions and structural lemmas for Res Emb Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/ResEmbCompat.lean

import Definitions.hex_0c.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_NumberField
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_2f.hex_47.Thm_Formalism_BehrendSets_E4_residue
import Theorems.hex_74.hex_72.Thm_Formalism_CountingSumsFrames_GoodRankMultinomialDepth_split
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_29.hex_e7.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_levelZero
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_78.hex_b8.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Gn
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_84.hex_56.Thm_Formalism_GM_GammaExpansion_IsPD_sum
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_76.hex_c0.Thm_Formalism_GM_M_SSD_SFree_sum
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_4e.hex_6a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sum
import Theorems.hex_42.hex_7b.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_sum
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_9c.hex_6c.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sum
import Theorems.hex_56.hex_2f.Thm_Formalism_GaloisIrreducibility_irred
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d4.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S8_residue
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_86.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_sum
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_G_ServJoint_VGeq_sum
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_82.hex_11.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_split
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_ca.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_sum
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_cd.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_sum
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_IntIn_sum
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_ad.hex_bd.Thm_Formalism_MainNotions_PlaneGram_CostOK_sum
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_93.hex_7e.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_sum
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_44.hex_b7.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_sum
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_sum
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_8d.hex_6c.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_pol
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_4e.hex_32.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_sum
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_74.hex_59.Thm_GlobalTheory_ChooseForms_Body_succ
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_LastSteps_Good_sum
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_69.hex_28.Thm_GlobalTheory_LocGL_InertEquiv_levelZero
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_cf.hex_eb.Thm_GlobalTheory_TameLabels_blocks
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_0a.hex_f5.Thm_PI_TermsAtPtFiniteW_IntE_sum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_db.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_split
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_df.hex_47.Thm_UpperTheory_CBC_SatakeParameterExistence_cx
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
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
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Shin
open GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.InertialTypesAlt
def hcL {F : Type} [Field F] (Y : List (Σ m : ℕ, GL (Fin m) F → ℂ)) : (n : ℕ) → GL (Fin n) F → ℂ :=
  List.rec (motive := fun _ => (n : ℕ) → GL (Fin n) F → ℂ) (fun _ _ => 1)
    (fun p Y ih n => hc p.1 (Y.map Sigma.fst).sum p.2 (ih (Y.map Sigma.fst).sum) n) Y
def resT {F : Type} [Field F] (a b : ℕ) {n : ℕ} (T : GL (Fin n) F → ℂ) (x : GL (Fin a) F) (y : GL (Fin b) F) : ℂ :=
  ∑ᶠ p : GL (Fin n) F, if InPar a p ∧ tlG a p = x ∧ brG a b p = y then T p else 0
def SuppAny : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (n : ℕ), 0 < n →
    ∀ (π : CuspSub E n) (Y : Pt E Ω n), Lifts (Pt.base Ω π) Y →
    ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 Y.K)) (h : IsPlaceOver A v)
      (h' : IsPlaceOver A w) (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E), Continuous i →
    (∀ t ∈ Ine (F := E) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes Y.K t) →
    ∀ τ τ', π.IsLocComp v τ → Y.π.IsLocComp w τ' → UpperTheory.Zero.LLC.DZ (IrrGL.of τ.ρ τ.smooth τ.irred) →
    ∀ f : ℕ, normV w = g ^ f → (∀ s, HasSupport τ.ρ s → ∀ y ∈ s, y.1 ∣ f) →
      ∃ ξ hξ, ToralOver h h' (IrrGL.of τ.ρ τ.smooth τ.irred) τ' ξ hξ
def UnlinkedBC : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (n : ℕ), 0 < n →
    ∀ (π : CuspSub E n) (Y : Pt E Ω n), Lifts (Pt.base Ω π) Y →
    ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 Y.K)) (h : IsPlaceOver A v)
      (h' : IsPlaceOver A w) (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E), Continuous i →
    (∀ t ∈ Ine (F := E) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes Y.K t) →
    ∀ τ τ', π.IsLocComp v τ → Y.π.IsLocComp w τ' → Mixed (IrrGL.of τ.ρ τ.smooth τ.irred) →
    ∀ ξ hξ, ToralOver h h' (IrrGL.of τ.ρ τ.smooth τ.irred) τ' ξ hξ → GlobalTheory.RoadU.Unlinked (GlobalTheory.RoadU.chars ξ hξ)
def LiftOk : Prop := ∀ (a : Lbl) (l : ℕ), l.Prime → a.Ok → (a.lift l).Ok ∧ (a.lift l).rk = a.rk
def LiftBlocks : Prop :=
  ∀ (a : Lbl) (l Q : ℕ), l.Prime → a.Ok → (a.lift l).Splits Q → a.Splits Q ∧ (a.lift l).blocks Q = a.blocks Q
def LeRank : Prop :=
  ∀ a b : Lbl, a.Ok → a.Le b → ∃ c : ℕ, 0 < c ∧ b.q = a.q ^ c ∧ ∀ p ∈ b.L, ∃ r ∈ a.L, p.1 * Nat.gcd r.1 c = r.1
def LeTop : Prop :=
  ∀ a b : Lbl, a.Ok → a.Le b → a.Splits b.q → b.Ok ∧ b.rk = a.rk ∧ (∀ p ∈ b.L, p.1 = 1) ∧ b.blocks b.q = a.blocks b.q
def PolTop : Prop :=
  ∀ (b : Lbl) (x : ℂ), 2 ≤ b.q → (∀ p ∈ b.L, p.1 = 1) → x ^ (b.q - 1) = 1 →
    b.blocks b.q = ((b.D ++ b.L).map fun p => (p.1, ((p.2 : ℕ) : ZMod (b.q - 1))) : List _) ∧
    b.pol b.q x = ((b.D ++ b.L).map fun p => (X - C (x ^ p.2)) ^ p.1).prod
def PolBot : Prop :=
  ∀ (q Q : ℕ) (L : List (ℕ × ℕ)) (x : ℂ), 2 ≤ Q → x ^ (Q - 1) = 1 →
    (⟨q, [], L⟩ : Lbl).pol Q x =
      (L.map fun p => ∏ j ∈ Finset.range p.1, (X - C (x ^ (p.2 * q ^ j * ((Q - 1) / (q ^ p.1 - 1)))))).prod
def MeetsIff : Prop :=
  ∀ (H V W : Type) [Group H] [Finite H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ H V) (κ : Representation ℂ H W),
    (Meets ρ (fun g => LinearMap.trace ℂ W (κ g)) ↔ ∃ f : V →ₗ[ℂ] W, f ≠ 0 ∧ ∀ g x, f (ρ g x) = κ g (f x)) ∧
    (Meets ρ (fun g => LinearMap.trace ℂ W (κ g)) ↔ ∃ f : W →ₗ[ℂ] V, f ≠ 0 ∧ ∀ g x, f (κ g x) = ρ g (f x))
def FinSec : Prop :=
  ∀ (H U V : Type) [Group H] [Finite H] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H U) (σ : Representation ℂ H V) (f : U →ₗ[ℂ] V), (∀ g x, f (ρ g x) = σ g (f x)) → Function.Surjective f →
    ∃ s : V →ₗ[ℂ] U, (∀ g x, s (σ g x) = ρ g (s x)) ∧ ∀ x, f (s x) = x
def FrobTwo : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (a b n : ℕ), n = a + b → ∃ c : ℂ, c ≠ 0 ∧
    ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (T : GL (Fin n) F → ℂ), IsCl T →
      ∑ᶠ g, star (hc a b α β n g) * T g = c * ∑ᶠ x, star (α x) * ∑ᶠ y, star (β y) * resT a b T x y
def ResCl : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (a b n : ℕ), n = a + b → ∀ T : GL (Fin n) F → ℂ, IsCl T → ∀ x, IsCl (resT a b T x)
def ParCons : Prop :=
  ∀ (F : Type) [Field F] (s n : ℕ) (d : Fin (s + 1) → ℕ) (hd : ∑ i, d i = n) (b : ℕ) (hb : ∑ i : Fin s, d i.succ = b)
    (p : GL (Fin n) F),
    (p ∈ parab F (stdBlocks d hd) ↔ InPar (d 0) p ∧ brG (d 0) b p ∈ parab F (stdBlocks (fun i : Fin s => d i.succ) hb)) ∧
    ∀ (hp : p ∈ parab F (stdBlocks d hd)) (hp' : brG (d 0) b p ∈ parab F (stdBlocks (fun i : Fin s => d i.succ) hb)),
      leviProj F (stdBlocks d hd) ⟨p, hp⟩ 0 = tlG (d 0) p ∧
      ∀ i : Fin s, leviProj F (stdBlocks d hd) ⟨p, hp⟩ i.succ =
        leviProj F (stdBlocks (fun i : Fin s => d i.succ) hb) ⟨brG (d 0) b p, hp'⟩ i
def FrobL : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (s : ℕ) (d : Fin s → ℕ) (n : ℕ) (hd : ∑ i, d i = n), ∃ c : ℂ, c ≠ 0 ∧
    ∀ (Y : ∀ i, GL (Fin (d i)) F → ℂ) (T : GL (Fin n) F → ℂ), IsCl T →
      ∑ᶠ g, star (hcL (List.ofFn fun i => ⟨d i, Y i⟩) n g) * T g =
        c * ∑ᶠ p : parab F (stdBlocks d hd), star (∏ i, Y i (leviProj F (stdBlocks d hd) p i)) * T p
def JDEq : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ),
    (∀ (D L : List (ℕ × ℕ)) (n : ℕ), JD θ D L n =
      hcL (D.map (fun p => ⟨p.1, detc θ p.1 p.2⟩) ++ L.map fun p => ⟨p.1, cusp θ p.1 p.2⟩) n) ∧
    (∀ k : ℕ, cusp θ 1 k = detc θ 1 k) ∧ ∀ (D L : List (ℕ × ℕ)) (n : ℕ), IsCl (JD θ D L n)
def CuspChar : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), Inj θ → ∀ m : ℕ, 0 < m →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (κ : Representation ℂ (GL (Fin m) F) W),
    κ.IsIrreducible → PositivityTheory.Rg.DzCount.FinCusp κ → ∃ k, Reg (Nat.card F) m k ∧ ∀ x, LinearMap.trace ℂ W (κ x) = cusp θ m k x
def TensTr : Prop :=
  ∀ (s : ℕ) (Γ W : Fin s → Type) [∀ a, Group (Γ a)] [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    [∀ a, FiniteDimensional ℂ (W a)] (κ : ∀ a, Representation ℂ (Γ a) (W a)),
    FiniteDimensional ℂ (PiTensorProduct ℂ W) ∧
      ∀ x : ∀ a, Γ a, LinearMap.trace ℂ _ (piTensor κ x) = ∏ a, LinearMap.trace ℂ _ (κ a (x a))
def LiftHc : Prop :=
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) →
    ∀ (a b n : ℕ), n = a + b → ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ), IsCl α → IsCl β →
    shLift s (hc a b α β n) = hcTw (s : F' →+* F') a b (shLift s α) (shLift s β) n
def KillsHc : Prop :=
  ∀ (F : Type) [Field F] [Finite F], ∀ (t : F →+* F) (a b n : ℕ), n = a + b →
    ∀ (α A : GL (Fin a) F → ℂ) (β B : GL (Fin b) F → ℂ), GlobalTheory.BI.IsChar ℂ ℂ A → GlobalTheory.BI.IsChar ℂ ℂ B → Kills α A → Kills β B →
    Kills (hcTw t a b α β n) (hc a b A B n)
def HcChar : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (a b n : ℕ), n = a + b → ∀ (A : GL (Fin a) F → ℂ) (B : GL (Fin b) F → ℂ),
    GlobalTheory.BI.IsChar ℂ ℂ A → GlobalTheory.BI.IsChar ℂ ℂ B → GlobalTheory.BI.IsChar ℂ ℂ (hc a b A B n)
def JDChar : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), Inj θ → (∀ t k, GlobalTheory.BI.IsChar ℂ ℂ (detc θ t k)) ∧
    ∀ a : Lbl, a.Ok → a.q = Nat.card F → GlobalTheory.BI.IsChar ℂ ℂ (JD θ a.D a.L a.rk)
def LiftDet : Prop :=
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ z, s z = z ^ Nat.card F) →
    ∀ (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ) (t k : ℕ),
    (∀ δ : GL (Fin t) F', ∃ γ, IsNorm s δ γ) →
    shLift s (detc (pullθ ι θ) t k) = detc θ t (k * ∑ i ∈ Finset.range (Module.finrank F F'), Nat.card F ^ i)
def NormEx : Prop :=
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ z, s z = z ^ Nat.card F) →
    ∀ (t : ℕ) (δ : GL (Fin t) F'), ∃ γ, IsNorm s δ γ
def KillsOn (P : Lbl → Prop) : Prop :=
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (Module.finrank F F').Prime →
    (∀ z, s z = z ^ Nat.card F) → ∀ (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ), Inj θ →
    ∀ a : Lbl, P a → a.Ok → a.q = Nat.card F →
    Kills (shLift s (JD (pullθ ι θ) a.D a.L a.rk))
      (JD θ (a.lift (Module.finrank F F')).D (a.lift (Module.finrank F F')).L a.rk)
def CuspIrr : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (y : IrrGL k), y.IsCusp → UpperTheory.Zero.LLC.DZ y →
    FiniteDimensional ℂ (fixed y.rep (KOne k (Fin y.1))) ∧ (levelZero y.rep).IsIrreducible ∧
      PositivityTheory.Rg.DzCount.FinCusp (levelZero y.rep)
def TensFix : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s : ℕ) (d : Fin s → ℕ) (V : Fin s → Type) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (V a)), (∀ a, IsSmooth (σ a)) →
    ∃ Φ : PiTensorProduct ℂ V →ₗ[ℂ] PiTensorProduct ℂ fun a => fixed (σ a) (KOne k (Fin (d a))),
      (∀ (x : leviK k fun a => Fin (d a)) (w : PiTensorProduct ℂ V),
        Φ (piTensor σ (x : Levi k fun a => Fin (d a)) w) = piTensor (fun a => levelZero (σ a)) (redLevi k _ x) (Φ w)) ∧
      ∀ w ∈ fixed (piTensor σ) (leviKOne k fun a => Fin (d a)), Φ w = 0 → w = 0
def SubqMap : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N s : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = N) (W V Z : Type) [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W) (π : Representation ℂ (GL (Fin N) k) V)
    (κ : Representation ℂ (Levi 𝓀[k] fun a => Fin (d a)) Z) (Φ : W →ₗ[ℂ] Z),
    (∀ (x : leviK k fun a => Fin (d a)) (w : W), Φ (ρ (x : Levi k fun a => Fin (d a)) w) = κ (redLevi k _ x) (Φ w)) →
    (∀ w ∈ fixed ρ (leviKOne k fun a => Fin (d a)), Φ w = 0 → w = 0) →
    IsSubquotient π (parInd (stdBlocks d hd) ρ) → fixed π (KOne k (Fin N)) ≠ ⊥ →
    ∃ ψ : fixed π (KOne k (Fin N)) →ₗ[ℂ] Z, ψ ≠ 0 ∧
      ∀ (p : parab 𝓀[k] (stdBlocks d hd)) (x : fixed π (KOne k (Fin N))),
        ψ (levelZero π p x) = κ (leviProj 𝓀[k] (stdBlocks d hd) p) (ψ x)
def SuppStd : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (S : Multiset (IrrGL k)), HasSupport π S → ∃ (s : ℕ) (x : Fin s → IrrGL k) (hd : ∑ a, (x a).1 = N),
      Finset.univ.val.map x = S ∧ IsSubquotient π (prodIrr x hd)
def LblOf : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (θ : AlgebraicClosure 𝓀[k] →* ℂ), Inj θ → ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (S : Multiset (IrrGL k)), HasSupport π S → fixed π (KOne k (Fin N)) ≠ ⊥ →
    ∃ (s : ℕ) (x : Fin s → IrrGL k) (c : Fin s → ℕ), Finset.univ.val.map x = S ∧
      (∀ a, (x a).IsCusp ∧ UpperTheory.Zero.LLC.DZ (x a) ∧ Reg (Nat.card 𝓀[k]) (x a).1 (c a) ∧
        ∀ γ, LinearMap.trace ℂ _ (levelZero (x a).rep γ) = cusp θ (x a).1 (c a) γ) ∧
      HasLbl θ π ⟨Nat.card 𝓀[k], [], List.ofFn fun a => ((x a).1, c a)⟩
def TypeOfLbl : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (θ : AlgebraicClosure 𝓀[k] →* ℂ) (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (b : Lbl), HasLbl θ π b → (∀ p ∈ b.L, p.1 = 1) →
    ∃ (s : ℕ) (d c : Fin s → ℕ) (hd : ∑ a, d a = N) (ω : Fin s → 𝓀[k]ˣ →* ℂˣ), List.ofFn (fun a => (d a, c a)) = b.D ++ b.L ∧
      (∀ a u, (ω a u : ℂ) = θ (algebraMap _ _ (u : 𝓀[k])) ^ c a) ∧ UpperTheory.Gal.TypesAndIwahori.HasTypeVec π (stdBlocks d hd) ω
def LblIso : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] (i : k ≃+* K),
    (∀ x : k, valuation K (i x) ≤ 1 ↔ valuation k x ≤ 1) →
    ∀ (j : AlgebraicClosure 𝓀[k] ≃+* AlgebraicClosure 𝓀[K]),
    (∀ (x : 𝒪[k]) (y : 𝒪[K]), (y : K) = i x →
      j (algebraMap _ _ (IsLocalRing.residue _ x)) = algebraMap _ _ (IsLocalRing.residue _ y)) →
    ∀ (θ : AlgebraicClosure 𝓀[K] →* ℂ) (N : ℕ) (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GL (Fin N) k) V) (P : Representation ℂ (GL (Fin N) K) W) (e : V ≃ₗ[ℂ] W),
      (∀ g x, e (π g x) = P (Matrix.GeneralLinearGroup.map i.toRingHom g) (e x)) →
      ∀ a : Lbl, HasLbl (θ.comp j.toMonoidHom) π a → HasLbl θ P a
def JDIso : Prop :=
  ∀ (F F' : Type) [Field F] [Field F'] [Finite F] (r : F ≃+* F') (j : AlgebraicClosure F ≃+* AlgebraicClosure F'),
    (∀ x, j (algebraMap _ _ x) = algebraMap _ _ (r x)) → ∀ (θ : AlgebraicClosure F' →* ℂ) (D L : List (ℕ × ℕ)) (n : ℕ)
    (g : GL (Fin n) F), JD θ D L n (Matrix.GeneralLinearGroup.map r.toRingHom g) = JD (θ.comp j.toMonoidHom) D L n g
def CuspIso : Prop :=
  ∀ (F F' : Type) [Field F] [Field F'] [Finite F] (r : F ≃+* F') (j : AlgebraicClosure F ≃+* AlgebraicClosure F'),
    (∀ x, j (algebraMap _ _ x) = algebraMap _ _ (r x)) → ∀ (θ : AlgebraicClosure F' →* ℂ) (m c : ℕ)
    (g : GL (Fin m) F), cusp θ m c (Matrix.GeneralLinearGroup.map r.toRingHom g) = cusp (θ.comp j.toMonoidHom) m c g
def ResEmbEx : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 E)) , IsPlaceOver A v → (∃ e, ResEmb A v e) ∧ ∃ Θ : IsLocalRing.ResidueField A →* ℂ, Inj Θ
def ResEmbCompat : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)) (w : PlacesOver M v) e e',
    ResEmb A v e → ResEmb A w.1 e' →
    ∃ (r : 𝓀[v.adicCompletion K] →+* 𝓀[w.1.adicCompletion M])
      (j : AlgebraicClosure 𝓀[v.adicCompletion K] ≃+* AlgebraicClosure 𝓀[w.1.adicCompletion M]),
      (∀ (x : 𝒪[v.adicCompletion K]) (y : 𝒪[w.1.adicCompletion M]), (y : w.1.adicCompletion M) = completionMap v w.1 x →
        IsLocalRing.residue _ y = r (IsLocalRing.residue _ x)) ∧
      (∀ x, j (algebraMap _ _ x) = algebraMap _ _ (r x)) ∧ ∀ x, e' (j x) = e x
def UnrOfIne : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsGalois K M] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 M)), IsPlaceOver A v → IsPlaceOver A w → (∀ t ∈ Ine (F := K) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes M t) →
    w.under (𝓞 K) = v ∧ UpperTheory.ConvolutionTheory.GM.Unr M v ∧
      ∀ x : 𝓞 K, x ∉ v.asIdeal ^ 2 → algebraMap (𝓞 K) (𝓞 M) x ∉ w.asIdeal ^ 2
def ResDeg : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M], (Module.finrank K M).Prime →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (w : PlacesOver M v), ¬ UpperTheory.ConvolutionTheory.GM.Split M v → UpperTheory.ConvolutionTheory.GM.Unr M v →
    ∀ [Algebra 𝓀[v.adicCompletion K] 𝓀[w.1.adicCompletion M]],
      Module.finrank 𝓀[v.adicCompletion K] 𝓀[w.1.adicCompletion M] = Module.finrank K M ∧
      ∃ s : 𝓀[w.1.adicCompletion M] ≃ₐ[𝓀[v.adicCompletion K]] 𝓀[w.1.adicCompletion M],
        ∀ z, s z = z ^ Nat.card 𝓀[v.adicCompletion K]
def StableOf : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] [IsTotallyComplex K]
    [IsTotallyComplex M], (Module.finrank K M).Prime → ∀ n : ℕ, 0 < n → ∀ (π : CuspSub K n) (P : CuspSub M n),
    WeakBC (Cusp.cx π).sat (Cusp.cx P).sat →
    (∀ g : M ≃ₐ[K] M, (Cusp.cx P).ConjIso g.toRingEquiv) ∧ SplitLift (Cusp.cx π) (Cusp.cx P)
def StepAt (P₀ : Lbl → Prop) (split : Prop → Prop) : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsGalois K M] [IsTotallyComplex K] [IsTotallyComplex M], (Module.finrank K M).Prime →
    ∀ n : ℕ, 0 < n → ∀ (π : CuspSub K n) (P : CuspSub M n), WeakBC (Cusp.cx π).sat (Cusp.cx P).sat →
    ∀ (A : ValuationSubring Ω) (Θ : IsLocalRing.ResidueField A →* ℂ), Inj Θ →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (w : PlacesOver M v), split (UpperTheory.ConvolutionTheory.GM.Split M v) → UpperTheory.ConvolutionTheory.GM.Unr M v →
    ∀ e e', ResEmb A v e → ResEmb A w.1 e' → ∀ τ τ', π.IsLocComp v τ → P.IsLocComp w.1 τ' →
    ∀ a : Lbl, P₀ a → HasLbl (Θ.comp e.toMonoidHom) τ.ρ a → ∃ b, a.Le b ∧ HasLbl (Θ.comp e'.toMonoidHom) τ'.ρ b
def LblOn (P₀ : Lbl → Prop) : Prop :=
  ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (n : ℕ), 0 < n → ∀ X Y : Pt E Ω n, Lifts X Y →
    ∀ (A : ValuationSubring Ω) (Θ : IsLocalRing.ResidueField A →* ℂ), Inj Θ →
    (∀ t ∈ Ine (F := X.K) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes Y.K t) →
    ∀ (v : HeightOneSpectrum (𝓞 X.K)) (w : HeightOneSpectrum (𝓞 Y.K)), IsPlaceOver A v → IsPlaceOver A w →
    ∀ e e', ResEmb A v e → ResEmb A w e' → ∀ τ τ', X.π.IsLocComp v τ → Y.π.IsLocComp w τ' →
    ∀ a : Lbl, P₀ a → HasLbl (Θ.comp e.toMonoidHom) τ.ρ a → ∃ b, a.Le b ∧ HasLbl (Θ.comp e'.toMonoidHom) τ'.ρ b
def LiftsFix : Prop :=
  ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (n : ℕ) (X Y : Pt E Ω n), Lifts X Y →
    ∀ x : X.K, ∃ y : Y.K, algebraMap Y.K Ω y = algebraMap X.K Ω x
def PlaceEx : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [IsTotallyComplex M] [Field Ω] [Algebra K Ω] [Algebra M Ω]
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)), IsPlaceOver A v → ∀ (n : ℕ) (P : CuspSub M n),
    ∃ w : HeightOneSpectrum (𝓞 M), IsPlaceOver A w ∧ ∃ τ, P.IsLocComp w τ
def UnifTower : Prop :=
  ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (n : ℕ) (X Y : Pt E Ω n), Lifts X Y → ∀ (A : ValuationSubring Ω),
    (∀ t ∈ Ine (F := X.K) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes Y.K t) →
    ∀ (v : HeightOneSpectrum (𝓞 X.K)) (w : HeightOneSpectrum (𝓞 Y.K)), IsPlaceOver A v → IsPlaceOver A w →
    ∀ g : ℕ, ((g : ℕ) : 𝓞 X.K) ∉ v.asIdeal ^ 2 → ((g : ℕ) : 𝓞 Y.K) ∉ w.asIdeal ^ 2
def BaseQ : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E),
    Continuous i → ((g : ℕ) : 𝓞 E) ∉ v.asIdeal ^ 2 ∧ Nat.card 𝓀[v.adicCompletion E] = g ∧
      Nonempty (𝓀[v.adicCompletion E] ≃+* ZMod g)
def CardRes : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)), Nat.card 𝓀[v.adicCompletion E] = normV v
def TameRead : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A v) (g : ℕ) [Fact g.Prime] (m : ℕ), 0 < m → ∀ (D : UpperTheory.Zero.LLC.Ext h g m) (R : Ine (F := E) A →* D.Kˣ), D.Res R →
    ∃ ι : D.K →+* IsLocalRing.ResidueField A, ∀ (t : Ine (F := E) A) (ϖ : Ω), ϖ ^ (g ^ m - 1) = (g : Ω) →
      ∀ z : A, (z : Ω) = (t : G E Ω) ϖ / ϖ → ι (R t : D.Kˣ) = IsLocalRing.residue A z
def ArtRead : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A v) (g : ℕ) [Fact g.Prime], ((g : ℕ) : 𝓞 E) ∈ v.asIdeal → ((g : ℕ) : 𝓞 E) ∉ v.asIdeal ^ 2 → ∀ a, IsLocalArtin h a →
    ∀ e, ResEmb A v e → ∀ (t : Ine (F := E) A) (ϖ : Ω), ϖ ^ (normV v - 1) = (g : Ω) →
    ∃ (z : A) (u : 𝒪[v.adicCompletion E]ˣ), (z : Ω) = (t : G E Ω) ϖ / ϖ ∧ unitIncl _ u = a (ineIncl h t) ∧
      e (algebraMap _ _ ((unitRes _ u : 𝓀[v.adicCompletion E]ˣ) : 𝓀[v.adicCompletion E])) = IsLocalRing.residue A z ∧
      IsLocalRing.residue A z ^ (normV v - 1) = 1
def TypeChar : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E),
    Continuous i → ∀ (r : 𝓀[v.adicCompletion E] ≃+* ZMod g) (y : IrrGL (v.adicCompletion E)) (τ : FDRep ℂ (GlobalTheory.GLq.Gn g y.1)),
    GlobalTheory.GLq.IsCusp τ.character → GlobalTheory.SerSys.TameGen.Inflates (y.rep.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ →
    ∀ γ, τ.character (Matrix.GeneralLinearGroup.map r.toRingHom γ) = LinearMap.trace ℂ _ (levelZero y.rep γ)
def NameOf : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (m : ℕ), 0 < m → ∀ (F K 𝔨 : Type) [Field F] [Finite F] [Field K] [Algebra (ZMod g) K] [Field 𝔨],
    Module.finrank (ZMod g) K = m → ∀ (r : F ≃+* ZMod g) (e : AlgebraicClosure F →+* 𝔨) (ι : K →+* 𝔨) (Θ : 𝔨 →* ℂ), Inj Θ →
    ∀ c : ℕ, Reg g m c → ∃ θ : Kˣ →* ℂˣ, (∀ u, (θ u : ℂ) = Θ (ι u) ^ c) ∧ GlobalTheory.Published.IsRegularChar g m θ ∧
      ∀ τ : FDRep ℂ (GlobalTheory.GLq.Gn g m),
        (∀ γ, τ.character (Matrix.GeneralLinearGroup.map r.toRingHom γ) = cusp (Θ.comp e.toMonoidHom) m c γ) →
        UpperTheory.Zero.LLC.Names g m θ τ
def CuspIne : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A v) (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E), Continuous i →
    ∀ (Θ : IsLocalRing.ResidueField A →* ℂ), Inj Θ → ∀ (e : AlgebraicClosure 𝓀[v.adicCompletion E] →+* IsLocalRing.ResidueField A)
      (y : IrrGL (v.adicCompletion E)) (c : ℕ), y.IsCusp → UpperTheory.Zero.LLC.DZ y → Reg g y.1 c →
      (∀ γ, LinearMap.trace ℂ _ (levelZero y.rep γ) = cusp (Θ.comp e.toMonoidHom) y.1 c γ) →
    ∀ rc, UpperTheory.Zero.LLC.IsRecT h rc → ∀ f : ℕ, 0 < f → y.1 ∣ f → ∀ (t : Ine (F := E) A) (ϖ : Ω), ϖ ^ (g ^ f - 1) = (g : Ω) →
      ∀ z : A, (z : Ω) = (t : G E Ω) ϖ / ϖ → (rc y).inePol (t : G E Ω) =
        ∏ j ∈ Finset.range y.1, (X - C (Θ (IsLocalRing.residue A z) ^ (c * g ^ j * ((g ^ f - 1) / (g ^ y.1 - 1)))))
def SuppIne : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A v) (rc : IrrGL (v.adicCompletion E) → WD h), UpperTheory.Zero.LLC.IsRecT h rc →
    ∀ (x : IrrGL (v.adicCompletion E)) (S : Multiset (IrrGL (v.adicCompletion E))), HasSupport x.rep S →
    ∀ t : Ine (F := E) A, (rc x).inePol (t : G E Ω) = (S.map fun y => (rc y).inePol (t : G E Ω)).prod
def TameChars : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (ω : Fin N → 𝓀[k]ˣ →* ℂˣ), UpperTheory.Gal.TypesAndIwahori.HasTameSupp π ω →
    ∃ (ξ : Fin N → kˣ →* ℂˣ) (hξ : ∀ j, IsSmoothChar (ξ j)), (∀ j, UpperTheory.Zero.LLC.TameChar (ξ j)) ∧
      HasSupport π (GlobalTheory.RoadU.chars ξ hξ) ∧ ∀ j (u : 𝒪[k]ˣ), ξ j (unitIncl k u) = ω j (unitRes k u)
end UpperTheory.Gal.InertialTypesAlt


