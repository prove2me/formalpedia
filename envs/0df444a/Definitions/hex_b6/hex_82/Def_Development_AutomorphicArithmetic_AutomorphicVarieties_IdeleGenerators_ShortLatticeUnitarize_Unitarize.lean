-- Prove2me | Definitions.hex_b6.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_Unitarize
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_Unitarize
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:05:23.853157+00:00
-- url     : https://prove2.me/theorems/b682c9bd-09d2-541c-a2bb-b8b28064a45a
-- title:
--   Unitarize
-- statement:
--   Definitions and structural lemmas for Unitarize, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/Unitarize.lean

import Definitions.hex_7c.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CmpResplit
import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_51.hex_fd.Thm_Formalism_FourierDecayAlt_P_Fr3_zc
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_30.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx3_H_DSC
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_84.hex_56.Thm_Formalism_GM_GammaExpansion_IsPD_sum
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_76.hex_c0.Thm_Formalism_GM_M_SSD_SFree_sum
import Theorems.hex_b1.hex_49.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_neg
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_4e.hex_6a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sum
import Theorems.hex_42.hex_7b.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_sum
import Theorems.hex_b2.hex_97.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_neg
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_9c.hex_6c.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_d7.hex_67.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_neg
import Theorems.hex_86.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_sum
import Theorems.hex_69.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_neg
import Theorems.hex_e7.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_neg
import Theorems.hex_20.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_neg
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_G_ServJoint_VGeq_sum
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_ca.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_sum
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_73.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_neg
import Theorems.hex_cd.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_sum
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_IntIn_sum
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_0b.hex_ec.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_neg
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum
import Theorems.hex_e8.hex_aa.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_neg
import Theorems.hex_4d.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_neg
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_4d.hex_4b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_neg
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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_4e.hex_32.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_sum
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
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
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_b8.hex_59.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_neg_09f9430af1eb
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_d0.hex_e6.Thm_PI_TermsAtPtFiniteW_IntE_neg
import Theorems.hex_0a.hex_f5.Thm_PI_TermsAtPtFiniteW_IntE_sum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af
open scoped Matrix NNReal
namespace UpperTheory.V.Sd.Wc
def WtFin : Prop := ∀ (I : Type) [Fintype I] (n : I → ℕ), FiniteDimensional ℂ (Wt n)
def WtMon : Prop :=
  ∀ (I : Type) [Fintype I] (n : I → ℕ) (P : MvPolynomial (I × Fin 2) ℂ), P ∈ Wt n ↔ ∀ d ∈ P.support, ∀ v, d (v, 0) + d (v, 1) = n v
def WtIrr : Prop := ∀ (I : Type) [Fintype I] (n : I → ℕ) (e : I → ℤ), (wRep n e).IsIrreducible
def WtEmb : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : I → ℕ) (e : I → ℤ) (v : I) (lam : DomWeight 2), (n v : ℤ) = lam.w 0 - lam.w 1 → e v = lam.w 1 →
    ∃ f : nablaSq ℂ 2 lam →ₗ[ℂ] Wt n, f ≠ 0 ∧ ∀ g x, f (GlobalTheory.Branching.sqRep ℂ 2 lam g x) = wRep n e (Pi.mulSingle v g) (f x)
def WtInj : Prop :=
  ∀ (I : Type) [Fintype I] (n : I → ℕ) (P : Wt n) (N : ℕ), N ≠ 0 →
    (∀ a : I → ℕ, MvPolynomial.eval (fun p : I × Fin 2 => ![((N * a p.1 : ℕ) : ℂ), 1] p.2) P.1 = 0) → P = 0
def Gauss : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (σ : Type) (P : MvPolynomial σ ℂ),
    (P ≠ 0 → ∃ x₀ : σ → ℂ, (∀ p, nu ι (x₀ p) ≤ 1) ∧ MvPolynomial.eval x₀ P ≠ 0 ∧
      ∀ x : σ → ℂ, (∀ p, nu ι (x p) ≤ 1) → nu ι (MvPolynomial.eval x P) ≤ nu ι (MvPolynomial.eval x₀ P)) ∧
    ((∀ x : σ → ℂ, (∀ p, nu ι (x p) ≤ 1) → nu ι (MvPolynomial.eval x P) ≤ 1) → ∀ x y : σ → ℂ, (∀ p, nu ι (x p) ≤ 1) →
      (∀ p, nu ι (x p - y p) < 1) → nu ι (MvPolynomial.eval x P - MvPolynomial.eval y P) < 1)
def Unitarize : Prop :=
  ∀ (Γ W : Type) [Group Γ] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ Γ W),
    (∀ (f : W →ₗ[ℂ] ℂ) (x : W), ∃ C : ℝ, ∀ γ, ‖f (ρ γ x)‖ ≤ C) →
    ∃ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, IsPos B ∧ ∀ γ x y, B (ρ γ x) (ρ γ y) = B x y
def WtHerm : Prop :=
  ∀ (I : Type) [Fintype I] (n : I → ℕ) (e : I → ℤ) (Γ : Type) [Group Γ] (g : Γ →* (I → GL (Fin 2) ℂ)),
    (∃ C : ℝ, ∀ γ v i j, ‖(g γ v : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ^ 2 ≤ C * ‖(g γ v : Matrix (Fin 2) (Fin 2) ℂ).det‖) →
    ∃ B : Wt n →ₗ⋆[ℂ] Wt n →ₗ[ℂ] ℂ, IsPos B ∧ ∀ γ x y, B (wRep n e (g γ) x) (wRep n e (g γ) y) =
      ((∏ v, ‖(g γ v : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ ((n v : ℤ) + 2 * e v) : ℝ) : ℂ) * B x y
def DSC : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (X J V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (Ψ : V →ₗ[ℂ] (X → ℂ)),
    Function.Injective Ψ → ∀ T : J → Module.End ℂ V, (∀ i j, T i * T j = T j * T i) →
    (∀ j v, (∀ x, nu ι (Ψ v x) ≤ 1) → ∀ x, nu ι (Ψ (T j v) x) ≤ 1) → (∀ j v, (∀ x, nu ι (Ψ v x) < 1) → ∀ x, nu ι (Ψ (T j v) x) < 1) →
    ∀ (f : V) (a : J → ℂ), (∀ x, nu ι (Ψ f x) ≤ 1) → (∃ x, nu ι (Ψ f x) = 1) → (∀ j, nu ι (a j) ≤ 1) →
    (∀ j x, nu ι (Ψ (T j f) x - a j * Ψ f x) < 1) →
    ∃ (h : V) (b : J → ℂ), h ≠ 0 ∧ (∀ j, T j h = b j • h) ∧ ∀ j, nu ι (b j - a j) < 1
def Lift : Prop :=
  ∀ (ν : Valuation ℂ ℝ≥0) (Γ G W : Type) [Group Γ] [Group G] [AddCommGroup W] [Module ℂ W] (j : Γ →* G) (H : Subgroup G) (χ : H →* ℂˣ)
    (R : Representation ℂ G W) (t : W →ₗ[ℂ] ℂ) (e : W) (C : Subgroup Γ),
    (∀ γ ∈ C, j γ ∈ Subgroup.center G ∧ ∃ h : j γ ∈ H, ∀ x, R (j γ) x = (χ ⟨_, h⟩ : ℂ) • x) →
    (∀ g, ν ((C.relIndex (stab j H g) : ℕ) : ℂ) = 1) →
    ∀ ψ : G → ℂ, (∀ γ g, ψ (j γ * g) = ψ g) → (∀ g (h : H), ν (ψ (g * h) - (χ h : ℂ) * t (R (h : G)⁻¹ e) * ψ g) < 1) →
    ∃ f ∈ AF j R, (∀ g (h : H), f (g * h) = (χ h : ℂ) • f g) ∧ ∀ g, ν (psi R t f g - ψ g) < 1
def ExChi : Prop :=
  ∀ (G Z : Type) [Group G] [Group Z] (K : Subgroup G) (ζ : Z →* G) (ω : Z →* ℂˣ), (∀ z, ζ z ∈ Subgroup.center G) → (∀ z, ζ z ∈ K → ω z = 1) →
    ∃ χ : ↥(K ⊔ ζ.range) →* ℂˣ, ∀ h : ↥(K ⊔ ζ.range), (∃ k ∈ K, ∃ z, (h : G) = k * ζ z) ∧ ∀ k ∈ K, ∀ z, (h : G) = k * ζ z → χ h = ω z
def InvMean : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ Z K : Subgroup G), Z ≤ Subgroup.center G → IsClosed (Z : Set G) →
    IsOpen (K : Set G) → IsCompact (K : Set G) → (∀ U ∈ nhds (1 : G), ∃ L : Subgroup G, IsOpen (L : Set G) ∧ (L : Set G) ⊆ U) →
    (∃ s : Finset G, ∀ g, ∃ γ ∈ Γ, ∃ x ∈ s, ∃ k ∈ K, g = γ * x * k) →
    (∀ g, ∃ s : Finset G, ∀ γ ∈ Γ, g⁻¹ * γ * g ∈ K ⊔ Z → ∃ x ∈ s, ∃ z ∈ Z, γ = x * z) →
    ∃ I : (G → ℝ) →ₗ[ℝ] ℝ, ∀ φ : G → ℝ, (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) → (∀ z ∈ Z, ∀ g, φ (g * z) = φ g) →
      (∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ k ∈ L, ∀ g, φ (g * k) = φ g) →
      (∀ h, I (fun g => φ (g * h)) = I φ) ∧ ((∀ g, 0 ≤ φ g) → φ ≠ 0 → 0 < I φ)
def IrrSub : Prop :=
  ∀ (G V J : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
    GlobalTheory.PRep.IsSmooth ρ → ∀ B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, IsPos B → (∀ g, ∃ δ : ℂ, ∀ x y, B (ρ g x) (ρ g y) = δ * B x y) →
    ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) → FiniteDimensional ℂ (Hi.fixd ρ K) →
    ∀ T : J → Module.End ℂ V, (∀ j (U : Submodule ℂ V), (∀ g, ∀ x ∈ U, ρ g x ∈ U) → ∀ x ∈ U ⊓ Hi.fixd ρ K, T j x ∈ U ⊓ Hi.fixd ρ K) →
    ∀ (f : V) (b : J → ℂ), f ≠ 0 → f ∈ Hi.fixd ρ K → (∀ j, T j f = b j • f) →
    ∃ (τ : SmIrr G) (Φ : τ.V →ₗ[ℂ] V) (x : τ.V), (∀ g y, Φ (τ.ρ g y) = ρ g (Φ y)) ∧ Φ x ≠ 0 ∧ Φ x ∈ Hi.fixd ρ K ∧ ∀ j, T j (Φ x) = b j • Φ x
def KcTop : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ c : Pl F → ℕ, {w | c w ≠ 0}.Finite → IsOpen (Kc c : Set (GF F)) ∧ IsCompact (Kc c : Set (GF F))) ∧
    (∀ U ∈ nhds (1 : GF F), ∃ L : Subgroup (GF F), IsOpen (L : Set (GF F)) ∧ (L : Set (GF F)) ⊆ U) ∧
    (∀ z, zc F z ∈ Subgroup.center (GF F)) ∧ IsClosed ((zc F).range : Set (GF F)) ∧ Continuous (zc F) ∧
    ∀ (c : Pl F → ℕ) (w : Pl F), ∀ k ∈ K1 w (c w), locGL F 2 w k ∈ Kc c
def FixGlob : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GF F) V), GlobalTheory.PRep.IsSmooth ρ →
    ∀ (c : Pl F → ℕ) (x : V), (∀ w, x ∈ Hi.fixd (ρ.comp (locGL F 2 w)) (K1 w (c w))) → x ∈ Hi.fixd ρ (Kc c)
def HkReps : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (c : ℕ), ∃ (N : ℕ) (a : Fin N → GL (Fin 2) (w.adicCompletion F)),
    (c ≠ 0 → ∀ i, ∃ u : w.adicCompletionIntegers F, a i = aff (atFin w (unif w)) (u : w.adicCompletion F)) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin 2) (w.adicCompletion F)) V), ∀ x ∈ Hi.fixd ρ (K1 w c),
      Uop w ρ c x ∈ Hi.fixd ρ (K1 w c) ∧ Uop w ρ c x = ∑ i, ρ (a i) x
def HkComm : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GF F) V) (c : Pl F → ℕ),
    ∀ x ∈ Hi.fixd ρ (Kc c), ∀ w, Uop w (ρ.comp (locGL F 2 w)) (c w) x ∈ Hi.fixd ρ (Kc c) ∧
      ∀ w', Uop w (ρ.comp (locGL F 2 w)) (c w) (Uop w' (ρ.comp (locGL F 2 w')) (c w') x) =
        Uop w' (ρ.comp (locGL F 2 w')) (c w') (Uop w (ρ.comp (locGL F 2 w)) (c w) x)
def ExL : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ), SplitL F l → Nonempty (LDat F ι)
open Classical in

def GlFacts : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι),
    (∀ c : Pl F → ℕ, (∀ v, c (D.pl v) = 1) →
      (∀ k ∈ Kc c, ∀ v, (∀ i j, nu ι ((D.gl k v : Matrix (Fin 2) (Fin 2) ℂ) i j) ≤ 1) ∧ nu ι ((D.gl k v : Matrix (Fin 2) (Fin 2) ℂ) 1 0) < 1 ∧
        nu ι ((D.gl k v : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - 1) < 1 ∧ nu ι (D.gl k v : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
        nu ι ((D.gl k v : Matrix (Fin 2) (Fin 2) ℂ).det ^ (l - 1) - 1) < 1) ∧
      ∀ a : InfinitePlace F → ℕ, ∃ k ∈ Kc c, ∀ v, (D.gl k v : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; ((l * a v : ℕ) : ℂ), 1]) ∧
    (∀ w : Pl F, ((l : ℕ) : 𝓞 F) ∉ w.asIdeal → ∀ a, D.gl (locGL F 2 w a) = 1) ∧
    (∀ v a, D.gl (locGL F 2 (D.pl v) a) = Pi.mulSingle v (Matrix.GeneralLinearGroup.map (D.em v) a)) ∧
    (∀ (n : InfinitePlace F → ℕ) (e : InfinitePlace F → ℤ) z x,
      D.R n e (zc F z) x = (∏ v, D.ea v (z : Af F) ^ ((n v : ℤ) + 2 * e v)) • x) ∧
    (∀ e w, nu ι (D.uf e w) = 1) ∧
    ∀ e e' : InfinitePlace F → ℤ, (∀ v, ((l : ℤ) - 1) ∣ e' v - e v) → ∀ w, nu ι (D.uf e' w - D.uf e w) < 1
def NrdSq : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Q : DefQuat F) (y : Q.D), (Q.jf y).det ^ 2 = algebraMap F (Af F) (Algebra.norm F y)
def NormLow : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : DefQuat F) (f : Q.D →ₗ[F] F), ∃ C : ℝ,
    ∀ (v : InfinitePlace F) (y : Q.D), v (f y) ^ 4 ≤ C * v (Algebra.norm F y)
def Denom : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Q : DefQuat F) (f : Q.D →ₗ[F] F) (S : Set (Matrix (Fin 2) (Fin 2) (Af F))), IsCompact S →
    ∃ N : ℕ, N ≠ 0 ∧ ∀ y : Q.D, Q.jf y ∈ S → IsIntegral ℤ ((N : F) * f y)
def BoxFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : DefQuat F) (S : Set (Matrix (Fin 2) (Fin 2) (Af F))), IsCompact S →
    ∀ B : ℝ, {y : Q.D | Q.jf y ∈ S ∧ ∀ v : InfinitePlace F, v (Algebra.norm F y) ≤ B}.Finite
def ShortVec : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Q : DefQuat F), ∃ N : ℕ, N ≠ 0 ∧ ∀ g : GF F, ∃ γ : Q.Dˣ,
    (∀ i j, ((g⁻¹ * Q.toFin γ : GF F) : Matrix (Fin 2) (Fin 2) (Af F)) i j ∈ Ohat F) ∧
    ∀ i j, (N : Af F) * (((Q.toFin γ)⁻¹ * g : GF F) : Matrix (Fin 2) (Fin 2) (Af F)) i j ∈ Ohat F
def ClassFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Q : DefQuat F) (K : Subgroup (GF F)), IsOpen (K : Set (GF F)) →
    ∃ s : Finset (GF F), ∀ g, ∃ γ : Q.Dˣ, ∃ x ∈ s, ∃ k ∈ K, g = Q.toFin γ * x * k
def StabFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : DefQuat F) (K : Subgroup (GF F)), IsCompact (K : Set (GF F)) →
    ∀ g, (Subgroup.center Q.Dˣ).relIndex (stab Q.toFin (K ⊔ (zc F).range) g) ≠ 0
def LocTwo : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : Pl F) (c : ℕ), c ≠ 0 → normV u = 2 → ∀ k ∈ K1 u c, ∀ n : ℕ, Odd n →
    k ^ n ∈ Subgroup.center (GL (Fin 2) (u.adicCompletion F)) → k ∈ Subgroup.center (GL (Fin 2) (u.adicCompletion F))
def StabTwo : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : DefQuat F),
    (∀ γ ∈ Subgroup.center Q.Dˣ, ∃ x : Fˣ, Q.toFin γ = zc F (ratU F x)) ∧ (∀ x : Fˣ, ∃ γ ∈ Subgroup.center Q.Dˣ, Q.toFin γ = zc F (ratU F x)) ∧
    ∀ c : Pl F → ℕ, {w | c w ≠ 0}.Finite → (∃ u, c u ≠ 0 ∧ normV u = 2) →
      ∀ g, ∃ a : ℕ, (Subgroup.center Q.Dˣ).relIndex (stab Q.toFin (Hc c) g) = 2 ^ a
def SpFacts : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Q : DefQuat F) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (R : Representation ℂ (GF F) W) (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → ∀ ω : (Af F)ˣ →* ℂˣ,
    FiniteDimensional ℂ (Sp Q R c ω) ∧ ∀ f ∈ Sp Q R c ω, ∀ w, Hk W w (c w) f ∈ Sp Q R c ω ∧
      ∀ w', Hk W w (c w) (Hk W w' (c w') f) = Hk W w' (c w') (Hk W w (c w) f)
def CCof : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F)
    (n : InfinitePlace F → ℕ) (e : InfinitePlace F → ℤ) (k : ℤ), (∀ v, (n v : ℤ) + 2 * e v = k) → ∀ c ω, ∀ f ∈ Sp Q (D.R n e) c ω, f ≠ 0 → CC c ω k
def PsiHk : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (c : Pl F → ℕ), (∀ v, c (D.pl v) = 1) →
    (∀ n e, ∀ f ∈ Hi.fixd (Hi.rtr ℂ (GF F) (Wt n)) (Kc c), psi (D.R n e) (tc n) f = 0 → f = 0) ∧
    ∀ w, ∃ (N : ℕ) (a : Fin N → GF F), ∀ n e, ∀ f ∈ Hi.fixd (Hi.rtr ℂ (GF F) (Wt n)) (Kc c), ∀ g,
      psi (D.R n e) (tc n) (D.nz e w • Hk (Wt n) w (c w) f) g = D.uf e w * ∑ i, psi (D.R n e) (tc n) f (g * a i)
def OrdT : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F) (c : Pl F → ℕ),
    {w | c w ≠ 0}.Finite → (∀ v, c (D.pl v) = 1) → ∀ n e ω, ∀ f ∈ Sp Q (D.R n e) c ω, f ≠ 0 →
    (∀ v, ∃ b : ℂ, nu ι b = 1 ∧ D.nz e (D.pl v) • Hk (Wt n) (D.pl v) 1 f = b • f) →
    ∃ s : ℂ, (∀ g, nu ι (psi (D.R n e) (tc n) (s • f) g) ≤ 1) ∧ (∃ g, nu ι (psi (D.R n e) (tc n) (s • f) g) = 1) ∧
      ∀ g, ∀ k ∈ Kc c, nu ι (psi (D.R n e) (tc n) (s • f) (g * k) - (detE e (D.gl k⁻¹) : ℂ) * psi (D.R n e) (tc n) (s • f) g) < 1
def LiftD : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F)
    (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → (∀ v, c (D.pl v) = 1) → (∃ u, c u ≠ 0 ∧ normV u = 2) →
    ∀ (n n' : InfinitePlace F → ℕ) (e e' : InfinitePlace F → ℤ) (k : ℤ), (∀ v, (n v : ℤ) + 2 * e v = k) → (∀ v, (n' v : ℤ) + 2 * e' v = k) →
    (∀ v, ((l : ℤ) - 1) ∣ e' v - e v) → ∀ ω, CC c ω k → ∀ f ∈ Sp Q (D.R n e) c ω,
    (∀ g, nu ι (psi (D.R n e) (tc n) f g) ≤ 1) → (∃ g, nu ι (psi (D.R n e) (tc n) f g) = 1) →
    (∀ g, ∀ k ∈ Kc c, nu ι (psi (D.R n e) (tc n) f (g * k) - (detE e (D.gl k⁻¹) : ℂ) * psi (D.R n e) (tc n) f g) < 1) →
    ∃ f' ∈ Sp Q (D.R n' e') c ω, ∀ g, nu ι (psi (D.R n' e') (tc n') f' g - psi (D.R n e) (tc n) f g) < 1
def CongD : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F)
    (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → (∀ v, c (D.pl v) = 1) →
    ∀ (n n' : InfinitePlace F → ℕ) (e e' : InfinitePlace F → ℤ), (∀ v, ((l : ℤ) - 1) ∣ e' v - e v) → ∀ ω, ∀ f ∈ Sp Q (D.R n e) c ω,
    ∀ mu : Pl F → ℂ, (∀ w, Hk (Wt n) w (c w) f = mu w • f) →
    (∀ g, nu ι (psi (D.R n e) (tc n) f g) ≤ 1) → (∃ g, nu ι (psi (D.R n e) (tc n) f g) = 1) →
    ∀ f' ∈ Sp Q (D.R n' e') c ω, (∀ g, nu ι (psi (D.R n' e') (tc n') f' g - psi (D.R n e) (tc n) f g) < 1) →
    ∃ h ∈ Sp Q (D.R n' e') c ω, ∃ mu' : Pl F → ℂ, h ≠ 0 ∧ (∀ w, Hk (Wt n') w (c w) h = mu' w • h) ∧
      ∀ w, nu ι (D.nz e' w * mu' w - D.nz e w * mu w) < 1
def HermD : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F)
    (n : InfinitePlace F → ℕ) (e : InfinitePlace F → ℤ) (k : ℤ), (∀ v, (n v : ℤ) + 2 * e v = k) → ∀ c ω, CC c ω k →
    ∃ B : Wt n →ₗ⋆[ℂ] Wt n →ₗ[ℂ] ℂ, IsPos B ∧ ∀ γ x y, B (D.R n e (Q.toFin γ) x) (D.R n e (Q.toFin γ) y) =
      ((‖(ω (Matrix.GeneralLinearGroup.det (Q.toFin γ)) : ℂ)‖ : ℝ) : ℂ) * B x y
def Peter : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : DefQuat F) (W : Type) [AddCommGroup W] [Module ℂ W]
    (R : Representation ℂ (GF F) W) (ω : (Af F)ˣ →* ℂˣ), IsOpen (ω.ker : Set (Af F)ˣ) →
    ∀ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, IsPos B → (∀ γ x y, B (R (Q.toFin γ) x) (R (Q.toFin γ) y) =
      ((‖(ω (Matrix.GeneralLinearGroup.det (Q.toFin γ)) : ℂ)‖ : ℝ) : ℂ) * B x y) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GF F) V), GlobalTheory.PRep.IsSmooth ρ →
    ∀ i : V →ₗ[ℂ] (GF F → W), Function.Injective i → (∀ h x g, i (ρ h x) g = i x (g * h)) → (∀ x, i x ∈ AF Q.toFin R ⊓ Cen W ω) →
    ∃ B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, IsPos B' ∧ ∀ g, ∃ δ : ℂ, ∀ x y, B' (ρ g x) (ρ g y) = δ * B' x y
def ToIrr : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : DefQuat F) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (R : Representation ℂ (GF F) W) (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → ∀ ω : (Af F)ˣ →* ℂˣ,
    ∀ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, IsPos B → (∀ γ x y, B (R (Q.toFin γ) x) (R (Q.toFin γ) y) =
      ((‖(ω (Matrix.GeneralLinearGroup.det (Q.toFin γ)) : ℂ)‖ : ℝ) : ℂ) * B x y) →
    ∀ f ∈ Sp Q R c ω, f ≠ 0 → ∀ mu : Pl F → ℂ, (∀ w, Hk W w (c w) f = mu w • f) →
    ∃ (τ : SmIrr (GF F)) (Φ : τ.V →ₗ[ℂ] (GF F → W)) (x : τ.V), (∀ h y g, Φ (τ.ρ h y) g = Φ y (g * h)) ∧ (∀ y, Φ y ∈ AF Q.toFin R) ∧
      Φ x ≠ 0 ∧ Φ x ∈ Sp Q R c ω ∧ ∀ w, Hk W w (c w) (Φ x) = mu w • Φ x
def FinProj : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : TR.CuspSub F 2), π.IsRegAlg → ∃ τ : SmIrr (GF F), π.IsFinComp τ ∧
    ∀ x : π.V, x ≠ 0 → ∃ p : π.V →ₗ[ℂ] τ.V, p x ≠ 0 ∧ ∀ g y, p (π.finPart g y) = τ.ρ g (p y)
def CentChar : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : TR.CuspSub F 2), ∃ ω : HChar F,
    (∀ (z : Ideles F), ∀ φ ∈ π.V, ∀ g, φ.1 (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ.1 g) ∧
    ∀ z x, π.finPart (zc F z) x = ((ω.1 (finId F z) : ℂˣ) : ℂ) • x
def PolGL2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : TR.CuspSub F 2) (ω : HChar F),
    (∀ (z : Ideles F), ∀ φ ∈ π.V, ∀ g, φ.1 (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ.1 g) → π.IsSelfDualBy ω
def SignChar : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (ω : HChar F) (k : ℤ),
    (∀ x : Fˣ, ((ω.1 (finId F (ratU F x)) : ℂˣ) : ℂ) = ∏ v : InfinitePlace F, v.embedding (x : F) ^ k) →
    ∀ v v' : InfinitePlace F, ω.locInf v (-1) = ω.locInf v' (-1)
def SatOfVec : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : TR.CuspSub F 2) (w : Pl F) (x : π.V) (mu z : ℂ), x ≠ 0 →
    x ∈ Hi.fixd (π.locRep w) (K1 w 0) → Uop w (π.locRep w) 0 x = mu • x →
    π.locRep w (Matrix.GeneralLinearGroup.scalar (Fin 2) (atFin w (unif w))) x = z • x →
    ∃ B, π.HasSat w B ∧ (algSat 2 (normV w) B).sum = mu ∧ (algSat 2 (normV w) B).prod = (normV w : ℂ) * z
def ToD : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F), D.Cmp Q →
    ∀ (n : InfinitePlace F → ℕ) (e : InfinitePlace F → ℤ) (π : TR.CuspSub F 2), π.IsRegAlg →
    (∀ v, π.HasInfChar v (infOf ![-e v, -e v - n v - 1])) → ∀ (c : Pl F → ℕ) (ω : (Af F)ˣ →* ℂˣ) (x : π.V) (mu : Pl F → ℂ), x ≠ 0 →
    (∀ w, x ∈ Hi.fixd (π.locRep w) (K1 w (c w)) ∧ Uop w (π.locRep w) (c w) x = mu w • x) → (∀ z, π.finPart (zc F z) x = (ω z : ℂ) • x) →
    ∃ f ∈ Sp Q (D.R n e) c ω, f ≠ 0 ∧ ∀ w, Hk (Wt n) w (c w) f = mu w • f
def FromD : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F), D.Cmp Q →
    ∀ (n : InfinitePlace F → ℕ) (e : InfinitePlace F → ℤ), (∀ v, n v ≠ 0) → ∀ (c : Pl F → ℕ) (ω : (Af F)ˣ →* ℂˣ) (mu : Pl F → ℂ)
    (τ : SmIrr (GF F)) (Φ : τ.V →ₗ[ℂ] (GF F → Wt n)) (x : τ.V), (∀ h y g, Φ (τ.ρ h y) g = Φ y (g * h)) → (∀ y, Φ y ∈ AF Q.toFin (D.R n e)) →
    Φ x ≠ 0 → Φ x ∈ Sp Q (D.R n e) c ω → (∀ w, Hk (Wt n) w (c w) (Φ x) = mu w • Φ x) →
    ∃ (π : TR.CuspSub F 2) (y : π.V), (∀ v, π.HasInfChar v (infOf ![-e v, -e v - n v - 1])) ∧ y ≠ 0 ∧
      (∀ w, y ∈ Hi.fixd (π.locRep w) (K1 w (c w)) ∧ Uop w (π.locRep w) (c w) y = mu w • y) ∧ ∀ z, π.finPart (zc F z) y = (ω z : ℂ) • y
def WtOuter : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℕ) (e : InfinitePlace F → ℤ), ∃ lam : InfinitePlace F → DomWeight 2,
    IsOuter lam (wRep n e) ∧ (∀ v, (lam v).w 0 = e v + n v ∧ (lam v).w 1 = e v) ∧
      ∀ v, (GlobalTheory.UnitaryBC.infOfWeight (lam v)).map Neg.neg = infOf ![-e v, -e v - n v - 1]
def GalCong : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (r r' : G F Ω →* GL (Fin 2) (Qbar l)), Continuous r → Continuous r' →
    (∀ᶠ w : Pl F in Filter.cofinite, ∃ B B' : Multiset ℂ, B.card = 2 ∧ B'.card = 2 ∧ FrobEig ι r w B ∧ FrobEig ι r' w B' ∧
      nu ι (B'.sum - B.sum) < 1 ∧ B'.prod = B.prod) →
    Matrix.GeneralLinearGroup.det.comp r' = Matrix.GeneralLinearGroup.det.comp r ∧
      ∀ g i, ‖(r' g : Matrix (Fin 2) (Fin 2) (Qbar l)).charpoly.coeff i - (r g : Matrix (Fin 2) (Fin 2) (Qbar l)).charpoly.coeff i‖ < 1
end UpperTheory.V.Sd.Wc


