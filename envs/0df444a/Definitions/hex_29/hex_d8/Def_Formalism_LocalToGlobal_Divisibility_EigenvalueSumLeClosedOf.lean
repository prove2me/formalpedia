-- Prove2me | Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
-- name    : Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T17:42:07.8631+00:00
-- url     : https://prove2.me/theorems/29d8c542-753c-56a1-ac01-c7aa5cb2e793
-- title:
--   Eigenvalue Sum Le Closed Of
-- statement:
--   Definitions and structural lemmas for Eigenvalue Sum Le Closed Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_b6.hex_21.Thm_Formalism_G0_TopsCount_a_nonneg
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_ec.hex_13.Thm_Formalism_G_LogP_hX1
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_db.hex_eb.Thm_Formalism_HC_Frame_ramifiedTau1_ne_ramifiedTau2
import Theorems.hex_f4.hex_75.Thm_Formalism_HC_Frame_tau1_injective
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_55.hex_91.Thm_Formalism_InvariantFactorPaths_PW_GlRel_sw
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_26.hex_fc.Thm_Formalism_L2_Col_RowPar_gap_eb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_32.hex_ec.Thm_Formalism_L2_Col_Sizes_T_big
import Theorems.hex_52.hex_3a.Thm_Formalism_L2_DIV_ofRecord_La
import Theorems.hex_8b.hex_06.Thm_Formalism_L2_DIV_ofRecord_aT
import Theorems.hex_11.hex_91.Thm_Formalism_L2_DIV_ofRecord_logOm
import Theorems.hex_0c.hex_17.Thm_Formalism_L2_DIV_ofRecord_rd
import Theorems.hex_e4.hex_51.Thm_Formalism_L2_DIV_ofRecord_uW
import Theorems.hex_59.hex_0b.Thm_Formalism_L2_DIV_ofRecord_w
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_9a.hex_6e.Thm_Formalism_L2_G_ServJoint_VGeq_zero
import Theorems.hex_1b.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_GlobTied_f_eq
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_14.hex_84.Thm_Formalism_MainNotions_BridgeLemma_eps_lt
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_55.hex_84.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_LaG_pos
import Theorems.hex_fe.hex_2e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_La_bounds
import Theorems.hex_d7.hex_54.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_N_le
import Theorems.hex_53.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_nonneg
import Theorems.hex_e1.hex_e7.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_d_pos
import Theorems.hex_63.hex_ca.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_eta_le
import Theorems.hex_4c.hex_a8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_eq
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_59.hex_e8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_one
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_95.hex_d3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_nV_le
import Theorems.hex_e3.hex_7b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_nV_one
import Theorems.hex_a7.hex_b3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_n_pos
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_ea.hex_f7.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_q_pos
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_54.hex_16.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_x_pos
import Theorems.hex_9f.hex_92.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_t_le
import Theorems.hex_a2.hex_4f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_top_or
import Theorems.hex_9a.hex_16.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_x_le
import Theorems.hex_6b.hex_b3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_xth_le
import Theorems.hex_9a.hex_00.Thm_Formalism_MainNotions_DIV_Proofs_szPol_le_rpow
import Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f4.hex_e9.Thm_Formalism_MainNotions_G_sc_x_pos
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_35.hex_e4.Thm_Formalism_MainNotions_J_log_g_le
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_6d.hex_73.Thm_Formalism_MainNotions_PlaneGram_divE_apply
import Theorems.hex_e5.hex_0a.Thm_Formalism_MainNotions_PlaneGram_letE_apply
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_3c.Thm_Formalism_MainNotions_WeightDegreeSizes_eta_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_1e.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_log_g_le
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_72.hex_6b.Thm_Formalism_Q3_CMConjugation_q_pos
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_64.hex_91.Thm_GZeroLogBound
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_f5.hex_a1.Thm_P2M_Formalism_BasicNotions_ParameterChoice__LaG_pos_35bf80ae4552
import Theorems.hex_dd.hex_00.Thm_P2M_Formalism_BasicNotions_Scale_one_le_X__e65f810b33e9
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
import Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__nonneg_dfe184f8f012
import Theorems.hex_2e.hex_9f.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_X__ec2de9612251
import Theorems.hex_f4.hex_9d.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___le_9b8f2bfec4c6
import Theorems.hex_b7.hex_a2.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___nonneg_db5b8358a1b4
import Theorems.hex_7b.hex_81.Thm_P2M_Formalism_MainNotions_G_w___le_0707b865fb6d
import Theorems.hex_37.hex_0c.Thm_P2M_Formalism_MainNotions_S_w___le_b_d69d1e90de81
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.PlaneGram.divE_apply
attribute [local simp] Formalism.MainNotions.PlaneGram.letE_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
section Scale
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
structure ClosedScale3 (A3 : FamIn3 K G Pl0 I0 Ty T m) (Nd : NumDatum) (eJz : A3.fam3.base3.J ≃ Fin Nd.R.m) (Nc : ℝ)
    (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3) : Prop where
  l3m : ∀ Zs j, (Zsc Zs).l3m j = ∑ ρ : RPl Nd.R, (((Nd.R.k : ℝ) + (((eJz j).1 + 1 : ℕ) : ℝ) - 1) -
    ((Nd.R.m : ℝ) - (((eJz j).1 + 1 : ℕ) : ℝ))) * Nd.w ((eJz j).1 + 1) ρ * Nd.logOm
  l3u : ∀ Zs, (Zsc Zs).l3u = Nd.B0 * Real.log (Real.log Nd.sc.x)
  E1u : ∀ Zs, (Zsc Zs).E1u = Nd.unitE Nc
  x : ∀ Zs, (Zsc Zs).x = Nd.sc.x
  b : ∀ Zs, (Zsc Zs).b = Nd.sc.b
  la : ∀ Zs, (Zsc Zs).la = Real.log (Fintype.card G)
  de : ∀ Zs, (Zsc Zs).de = 8 * (Nd.R.f : ℝ) * (Nd.R.r : ℝ) / ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ)
def ZscFix3 (A3 : FamIn3 K G Pl0 I0 Ty T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Nd : NumDatum)
    (eJz : A3.fam3.base3.J ≃ Fin Nd.R.m) (Nc Cf : ℝ) (Zs : DefSub A3.fam3.amb3) : IndefScale A3.fam3.base3 :=
  let z := ZscOfNum3 A3 P0 ψ0 Nd eJz Nc Zs
  { z with l6m := fun j => z.l6m j - Cf * z.l6u, l6u := 0 }
end Scale
section Fields
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {Nd : NumDatum} {eJz : A3.fam3.base3.J ≃ Fin Nd.R.m} {Nc : ℝ}
  {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
variable (hZ : ClosedScale3 A3 Nd eJz Nc Zsc)
  (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (δ : Code Nd) (Tl : ℕ) (lam0 C0 ce Ch Sw C1 : ℝ) (H : Nd.NumFacts δ Nc lam0 C0 ce Ch Sw C1)
end Fields
section QB
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1}
  {Sp : SPer Dc} {N : IndefNum Bs}
def QOfR (B : ℝ) (N : IndefNum Bs) : ℝ := max 1 (B + N.hh + 28 * N.la)
end QB
section ErrB
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} (Nd : NumDatum) {eJz : A3.fam3.base3.J ≃ Fin Nd.R.m} (Nc : ℝ)
  {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
end ErrB
section Record
open Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
end Record
section Bundle
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
end Bundle
section RecordQ
open Formalism.MainNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
end RecordQ
section FTieRec
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ) {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
end FTieRec
end Formalism.L2.DIV
end
noncomputable section
namespace Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.MainNotions.DIV.Proofs.HHParts (one_le_szPol f_le k_le m_le t_le N_le L_le one_le_b a_nonneg b'_nonneg one_le_X' n_pos
  k_one w''_nonneg w''_le eta_le)
theorem rpow_le_exp_of {x c e : ℝ} (hx : 1 ≤ x) (he : 0 < e) (hc : 0 ≤ c) (hT : 2 * c / e ≤ x ^ (e / 2)) :
    x ^ c ≤ Real.exp (x ^ e) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  have hl := Real.log_le_rpow_div hx0.le (half_pos he)
  have hT0 : 0 ≤ x ^ (e / 2) := Real.rpow_nonneg hx0.le _
  have hxe : x ^ e = x ^ (e / 2) * x ^ (e / 2) := by rw [← Real.rpow_add hx0]; ring_nf
  rw [hxe]
  have h1 : Real.log x * c ≤ x ^ (e / 2) / (e / 2) * c := mul_le_mul_of_nonneg_right hl hc
  have h2 : x ^ (e / 2) / (e / 2) * c = (2 * c / e) * x ^ (e / 2) := by field_simp
  have h3 : (2 * c / e) * x ^ (e / 2) ≤ x ^ (e / 2) * x ^ (e / 2) := mul_le_mul_of_nonneg_right hT hT0
  linarith
theorem log_le_half {x e : ℝ} (hx : 1 ≤ x) (he : 0 < e) : Real.log x ≤ 2 / e * x ^ (e / 2) := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (half_pos he)
  have : x ^ (e / 2) / (e / 2) = 2 / e * x ^ (e / 2) := by field_simp
  linarith
variable {D : D7} (L : SizeData₂ D)
def BigX : Prop :=
  16 ≤ L.sc.x ∧ 48 * (max L.Ct 5 + 3) / L.sc.eps + 6 / L.sc.eps + 2 ≤ L.sc.x ^ (L.sc.eps / 6)
variable {L}
theorem x_one : 1 ≤ L.sc.x := L.sc.one_lt_alt.le
theorem x_pos' : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
theorem rpow_sixth_le_half : L.sc.x ^ (L.sc.eps / 6) ≤ L.sc.x ^ (L.sc.eps / 2) :=
  Real.rpow_le_rpow_of_exponent_le x_one (by linarith [L.sc.eps_pos])
theorem P_le_X' (hS : SizesAt L) (hB : BigX L) {e : ℕ} (he : e ≤ 8) : szPol L ^ e ≤ L.sc.X' := by
  have hx9 : 9 ≤ L.sc.x := by linarith [hB.1]
  have hP := Formalism.MainNotions.DIV.Proofs.szPol_le_rpow hS hx9
  have hP1 := one_le_szPol L
  set Q := max L.Ct 5 + 3 with hQ
  have hQ0 : 0 ≤ Q := by have := le_max_right L.Ct 5; linarith
  have h1 : szPol L ^ e ≤ (L.sc.x ^ Q) ^ e := pow_le_pow_left₀ (by linarith) hP e
  have h2 : (L.sc.x ^ Q) ^ e = L.sc.x ^ (Q * e) := by rw [← Real.rpow_natCast, ← Real.rpow_mul x_pos'.le]
  have h3 : L.sc.x ^ (Q * e) ≤ L.sc.x ^ (8 * Q) := by
    apply Real.rpow_le_rpow_of_exponent_le x_one
    have : (e : ℝ) ≤ 8 := by exact_mod_cast he
    nlinarith
  have heps := L.sc.eps_pos
  have h4 : L.sc.x ^ (8 * Q) ≤ Real.exp (L.sc.x ^ (L.sc.eps / 3)) := by
    apply rpow_le_exp_of x_one (by linarith) (by linarith)
    have e1 : 2 * (8 * Q) / (L.sc.eps / 3) = 48 * Q / L.sc.eps := by field_simp; ring
    have e2 : L.sc.eps / 3 / 2 = L.sc.eps / 6 := by ring
    rw [e1, e2]
    have : 0 ≤ 6 / L.sc.eps := by positivity
    linarith [hB.2]
  unfold Scale.X'
  linarith
theorem X'_le_b : L.sc.X' ≤ L.sc.b := by
  unfold Scale.X' Scale.b Scale.L
  apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow_of_exponent_le x_one (by linarith [L.sc.eps_pos])
theorem P_le_b (hS : SizesAt L) (hB : BigX L) {e : ℕ} (he : e ≤ 8) : szPol L ^ e ≤ L.sc.b :=
  (P_le_X' hS hB he).trans X'_le_b
theorem logx_le_L (hB : BigX L) : Real.log L.sc.x ≤ L.sc.L := by
  have heps := L.sc.eps_pos
  have hl := log_le_half (x_one (L := L)) heps
  set T := L.sc.x ^ (L.sc.eps / 2) with hT
  have hT1 : 2 / L.sc.eps ≤ T := by
    have h := hB.2
    have : 0 ≤ 48 * (max L.Ct 5 + 3) / L.sc.eps := by
      have := le_max_right L.Ct 5
      apply div_nonneg (by linarith) heps.le
    have : 2 / L.sc.eps ≤ 6 / L.sc.eps := div_le_div_of_nonneg_right (by norm_num) heps.le
    linarith [rpow_sixth_le_half (L := L)]
  have hT0 : 0 ≤ T := Real.rpow_nonneg x_pos'.le _
  have hLT : L.sc.L = T * T := by
    show L.sc.x ^ L.sc.eps = _
    rw [hT, ← Real.rpow_add x_pos']; ring_nf
  rw [hLT]
  have := mul_le_mul_of_nonneg_right hT1 hT0
  linarith
variable (L) (Del h0 : ℕ)
theorem rank_sq_le_b (hS : SizesAt L) (hB : BigX L) :
    ((ofRecord D L Del h0).Nm : ℝ) ^ 2 ≤ (ofRecord D L Del h0).sc.b := by
  show ((D.R.N D.R.m : ℕ) : ℝ) ^ 2 ≤ L.sc.b
  have h := N_le L
  have h0 : (0 : ℝ) ≤ ((D.R.N D.R.m : ℕ) : ℝ) := Nat.cast_nonneg _
  exact (pow_le_pow_left₀ h0 h 2).trans (P_le_b hS hB (by norm_num))
theorem cube_rank_sq_le_b (hS : SizesAt L) (hB : BigX L) :
    ((ofRecord D L Del h0).R.m : ℝ) ^ 3 * ((ofRecord D L Del h0).Nm : ℝ) ^ 2 * (ofRecord D L Del h0).sc.L ≤
      (ofRecord D L Del h0).sc.b := by
  show (D.R.m : ℝ) ^ 3 * ((D.R.N D.R.m : ℕ) : ℝ) ^ 2 * L.sc.L ≤ L.sc.b
  have hm := m_le L; have hN := N_le L; have hL := L_le L
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ ((D.R.N D.R.m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ L.sc.L := (Formalism.MainNotions.DIV.Proofs.HHParts.sc_L_pos L).le
  have hP0 : (0 : ℝ) ≤ szPol L := by linarith [one_le_szPol L]
  have hP3 : (0 : ℝ) ≤ szPol L ^ 3 := pow_nonneg hP0 3
  have hP32 : (0 : ℝ) ≤ szPol L ^ 3 * szPol L ^ 2 := by positivity
  have h1 : (D.R.m : ℝ) ^ 3 * ((D.R.N D.R.m : ℕ) : ℝ) ^ 2 * L.sc.L ≤ szPol L ^ 3 * szPol L ^ 2 * szPol L := by
    gcongr
  have h2 : szPol L ^ 3 * szPol L ^ 2 * szPol L = szPol L ^ 6 := by ring
  linarith [P_le_b hS hB (e := 6) (by norm_num)]
theorem nf_kN (hS : SizesAt L) (hB : BigX L) :
    ((ofRecord D L Del h0).R.k : ℝ) * ((ofRecord D L Del h0).Nm : ℝ) ≤ (ofRecord D L Del h0).sc.b := by
  show (D.R.k : ℝ) * ((D.R.N D.R.m : ℕ) : ℝ) ≤ L.sc.b
  have hk := k_le L; have hN := N_le L
  have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ ((D.R.N D.R.m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ szPol L := by linarith [one_le_szPol L]
  have h1 : (D.R.k : ℝ) * ((D.R.N D.R.m : ℕ) : ℝ) ≤ szPol L * szPol L := by gcongr
  have h2 := P_le_b hS hB (e := 2) (by norm_num)
  nlinarith
theorem nf_bN (hS : SizesAt L) (hB : BigX L) :
    (ofRecord D L Del h0).sc.b' * ((ofRecord D L Del h0).Nm : ℝ) ≤ (ofRecord D L Del h0).sc.a := by
  show L.sc.b' * ((D.R.N D.R.m : ℕ) : ℝ) ≤ L.sc.a
  have hN := N_le L
  have hX := P_le_X' hS hB (e := 1) (by norm_num)
  rw [pow_one] at hX
  have hX1 := one_le_X' L
  have ha := a_nonneg L
  unfold Scale.b'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (hN.trans hX) ha
theorem nf_mkb (hS : SizesAt L) (hB : BigX L) :
    ((ofRecord D L Del h0).R.m : ℝ) * ((ofRecord D L Del h0).R.k : ℝ) * (ofRecord D L Del h0).sc.b' ≤
      (ofRecord D L Del h0).sc.a := by
  show (D.R.m : ℝ) * (D.R.k : ℝ) * L.sc.b' ≤ L.sc.a
  have hm := m_le L; have hk := k_le L
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hX := P_le_X' hS hB (e := 2) (by norm_num)
  have hX1 := one_le_X' L
  have ha := a_nonneg L
  have h1 : (D.R.m : ℝ) * (D.R.k : ℝ) ≤ L.sc.X' := by
    have hP0 : (0 : ℝ) ≤ szPol L := by linarith [one_le_szPol L]
    have : (D.R.m : ℝ) * (D.R.k : ℝ) ≤ szPol L * szPol L := by gcongr
    nlinarith
  unfold Scale.b'
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_right h1 ha |>.trans_eq (mul_comm _ _)
theorem nf_Nw (hS : SizesAt L) (hB : BigX L) :
    ((ofRecord D L Del h0).Nm : ℝ) * (ofRecord D L Del h0).sc.w'' (ofRecord D L Del h0).R.n ≤ (ofRecord D L Del h0).sc.b := by
  show ((D.R.N D.R.m : ℕ) : ℝ) * L.sc.w'' D.R.n ≤ L.sc.b
  have hN := N_le L
  have hX := P_le_X' hS hB (e := 1) (by norm_num)
  rw [pow_one] at hX
  have hX1 := one_le_X' L
  have hn := n_pos hS.1
  have hx := x_pos' (L := L)
  have hb := one_le_b L
  have hw : L.sc.w'' D.R.n = L.sc.b / (L.sc.X' * D.R.n) := by
    unfold Scale.w'' Scale.b' Scale.a
    field_simp
  rw [hw, mul_div_assoc', div_le_iff₀ (by positivity)]
  have h1 : ((D.R.N D.R.m : ℕ) : ℝ) ≤ L.sc.X' * D.R.n := by nlinarith
  nlinarith
theorem nf_kS (hS : SizesAt L) (hDel : D.s.Del = (Del : ℚ)) :
    ((ofRecord D L Del h0).R.k : ℝ) * (ofRecord D L Del h0).Sc ≤ (ofRecord D L Del h0).sc.w'' (ofRecord D L Del h0).R.n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDl, -⟩ := hS
  have e : (ofRecord D L Del h0).Sc = L.Sc := by
    rw [L.Sc_eq]
    show (D.R.k : ℝ) * (4 * (Del : ℝ)) = (D.R.k : ℝ) * (4 * ((D.s.Del : ℚ) : ℝ))
    rw [hDel]; push_cast; ring
  rw [e]
  exact hDl.2.2.2.1
theorem nf_blkW (hS : SizesAt L) (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) :
    ((ofRecord D L Del h0).R.m : ℝ) * (((ofRecord D L Del h0).R.t : ℝ) + 1) * (ofRecord D L Del h0).eta ≤
      (ofRecord D L Del h0).sc.w'' (ofRecord D L Del h0).R.n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hE, -⟩ := hS
  have e : (ofRecord D L Del h0).eta = L.etaSz := by rw [hh0]; rfl
  rw [e]
  exact hE.2.2.2.2.1
theorem cloudConstant_nonneg : 0 ≤ L.Nc := by
  unfold SizeData₂.Nc budgetNc rankBudget bSize
  have := x_pos' (L := L)
  positivity
theorem logCardGroup_nonneg (G : Type) [Group G] [Fintype G] : 0 ≤ Real.log (Fintype.card G : ℝ) :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
theorem nf_logx (hB : BigX L) : Real.log (ofRecord D L Del h0).sc.x ≤ (ofRecord D L Del h0).sc.L := logx_le_L hB
theorem t_five : (5 : ℝ) ≤ D.R.t := by
  have hrt : D.R.r + 5 ≤ D.R.t := by
    have := D.R.rank_add_five_le
    unfold Ranks.r
    omega
  exact_mod_cast (by omega : 5 ≤ D.R.t)
theorem r_le_alt_alt : (D.R.r : ℝ) ≤ D.R.t := by
  have hrt : D.R.r + 5 ≤ D.R.t := by
    have := D.R.rank_add_five_le
    unfold Ranks.r
    omega
  exact_mod_cast (by omega : D.R.r ≤ D.R.t)
theorem nf_eta (hS : SizesAt L) (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) :
    ((ofRecord D L Del h0).R.m : ℝ) * (ofRecord D L Del h0).eta * ((ofRecord D L Del h0).Nm : ℝ) *
      (ofRecord D L Del h0).sc.L ≤ (ofRecord D L Del h0).sc.b := by
  have hN := hS.1
  obtain ⟨-, -, hK, hKR, -, -, -, -, -, -, -, -, -, hE, -⟩ := hS
  have e : (ofRecord D L Del h0).eta = L.etaSz := by rw [hh0]; rfl
  rw [e, (ofRecord D L Del h0).Nm_cast]
  show (D.R.m : ℝ) * L.etaSz * ((D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1)) * L.sc.L ≤ L.sc.b
  have hmL : (D.R.m : ℝ) ^ 2 * L.sc.L ≤ D.R.k := hKR.2.2.2.2.1
  have hm1 : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by have := D.R.two_le_m; omega : 1 ≤ D.R.m)
  have hL1 : 1 ≤ L.sc.L := le_of_lt (Formalism.L2.DIV.NumDatum.one_lt_L (ofRecord D L Del h0))
  have hmk : (D.R.m : ℝ) ≤ D.R.k := by nlinarith
  have hLk : L.sc.L ≤ D.R.k := by
    have hm2 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 2 := by nlinarith
    have : L.sc.L ≤ (D.R.m : ℝ) ^ 2 * L.sc.L := by nlinarith
    linarith
  have ht := t_five (D := D)
  have hk1 := k_one hK
  have hn := n_pos hN
  have hf : (1 : ℝ) ≤ D.R.f := by rw [Formalism.MainNotions.DIV.Proofs.HHParts.f_eq]; linarith
  have hE0 : 0 ≤ L.etaSz := L.etaSz_pos.le
  have hEb : L.etaSz ≤ L.sc.b / ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) := hE.2.1
  have hM : 0 < (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 := by positivity
  have hEM : L.etaSz * ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) ≤ L.sc.b := by
    rwa [le_div_iff₀ hM] at hEb
  have hNk : (D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) ≤ 3 * D.R.k * D.R.t := by nlinarith
  have hk0 : (0 : ℝ) ≤ D.R.k := by linarith
  have hA : (D.R.m : ℝ) * ((D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1)) * L.sc.L ≤
      (D.R.k : ℝ) * (3 * D.R.k * D.R.t) * D.R.k := by
    have h0 : (0 : ℝ) ≤ (D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) := by positivity
    calc (D.R.m : ℝ) * ((D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1)) * L.sc.L
        ≤ (D.R.k : ℝ) * ((D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1)) * L.sc.L := by gcongr
      _ ≤ (D.R.k : ℝ) * (3 * D.R.k * D.R.t) * L.sc.L := by gcongr
      _ ≤ (D.R.k : ℝ) * (3 * D.R.k * D.R.t) * D.R.k := by gcongr
  have hB3 : (D.R.k : ℝ) * (3 * D.R.k * D.R.t) * D.R.k ≤ (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 := by
    have ht2 : (3 : ℝ) ≤ (D.R.t : ℝ) ^ 2 := by nlinarith
    have ht3 : 3 * (D.R.t : ℝ) ≤ (D.R.t : ℝ) ^ 3 := by
      have e : (D.R.t : ℝ) ^ 3 = (D.R.t : ℝ) ^ 2 * D.R.t := by ring
      rw [e]; nlinarith
    have ht30 : (0 : ℝ) ≤ (D.R.t : ℝ) ^ 3 := by positivity
    have h3 : 3 * (D.R.t : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f := by nlinarith
    have hk3 : (0 : ℝ) ≤ (D.R.k : ℝ) ^ 3 := by positivity
    nlinarith
  have hC := hA.trans hB3
  calc (D.R.m : ℝ) * L.etaSz * ((D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1)) * L.sc.L
      = L.etaSz * ((D.R.m : ℝ) * ((D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1)) * L.sc.L) := by ring
    _ ≤ L.etaSz * ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hC hE0
    _ ≤ L.sc.b := hEM
theorem T_big (hB : BigX L) : 6 / L.sc.eps + 2 ≤ L.sc.x ^ (L.sc.eps / 2) := by
  have heps := L.sc.eps_pos
  have h := hB.2
  have : 0 ≤ 48 * (max L.Ct 5 + 3) / L.sc.eps := by
    have := le_max_right L.Ct 5
    apply div_nonneg (by linarith) heps.le
  linarith [rpow_sixth_le_half (L := L)]
theorem L_eq_TT : L.sc.L = L.sc.x ^ (L.sc.eps / 2) * L.sc.x ^ (L.sc.eps / 2) := by
  show L.sc.x ^ L.sc.eps = _
  rw [← Real.rpow_add x_pos']; ring_nf
theorem nf_logrd (hS : SizesAt L) (hB : BigX L) :
    Real.log (ofRecord D L Del h0).rd ≤ (ofRecord D L Del h0).sc.L := by
  rw [ofRecord_rd D L Del h0]
  show Real.log D.host.rdE ≤ L.sc.L
  have hN := hS.1
  have hQD : SizeQD L := hS.2.2.2.2.2.2.1
  have hq := Formalism.MainNotions.DIV.Proofs.HHParts.q_pos hQD
  have hd := Formalism.MainNotions.DIV.Proofs.HHParts.d_pos hQD
  obtain ⟨-, -, hq2, -, hd2, -, hr1, hr2⟩ := hQD
  have hn := n_pos hN
  have heps := L.sc.eps_pos
  have heps' := L.sc.eps_lt
  have hx1 := x_one (L := L)
  have hx0 := x_pos' (L := L)
  set T := L.sc.x ^ (L.sc.eps / 2) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hx1 (by linarith)
  have hTb := T_big L hB

  have hQ3 : (D.host.QS : ℝ) / 2 ≤ 2 * L.sc.x ^ (3 : ℝ) := by
    have hQ := L.QS_tie
    have hθ : 0 ≤ L.sc.x ^ (L.sc.eps / 100) := Real.rpow_nonneg hx0.le _
    have hn3 : (D.R.n : ℝ) * L.sc.x ^ (L.sc.eps / 100) ≤ L.sc.x ^ (3 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hN.2 hθ).trans ?_
      rw [← Real.rpow_add hx0]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      unfold szTh; linarith
    linarith
  have hx3 : 0 < L.sc.x ^ (3 : ℝ) := Real.rpow_pos_of_pos hx0 _

  have h1 : Real.log D.host.rdE ≤ Real.log 2 + 3 * Real.log L.sc.x + (Real.log D.host.q + Real.log D.host.d) / 2 := by
    have hr3 : D.host.rdE ≤ 2 * L.sc.x ^ (3 : ℝ) * Real.sqrt ((D.host.q : ℝ) * D.host.d) :=
      hr2.trans (mul_le_mul_of_nonneg_right hQ3 (Real.sqrt_nonneg _))
    refine (Real.log_le_log (by linarith) hr3).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0]

  have hqT : Real.log D.host.q ≤ T := hq2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by unfold szTh; linarith))
  have hdT : Real.log D.host.d ≤ T := hd2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by unfold szTh; linarith))
  have hlx := log_le_half hx1 heps
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  rw [L_eq_TT L]
  have hk : 6 / L.sc.eps * T + T + 1 ≤ T * T := by nlinarith
  have e3 : 3 * (2 / L.sc.eps * T) = 6 / L.sc.eps * T := by ring
  linarith
theorem nf_Om (hS : SizesAt L) (hB : BigX L) : |(ofRecord D L Del h0).logOm| ≤ (ofRecord D L Del h0).La := by
  rw [ofRecord_logOm D L Del h0, ofRecord_La D L Del h0]
  obtain ⟨-, -, -, -, -, -, hQD, -⟩ := hS
  obtain ⟨-, -, -, -, -, hdl, hr1, -⟩ := hQD
  have hx0 := x_pos' (L := L)
  have hb0 : 0 < L.sc.b := by have := one_le_b L; linarith
  have hr0 : 0 < D.host.rdE := by linarith
  have hlr : 0 ≤ Real.log D.host.rdE := Real.log_nonneg hr1
  have hLa : L.La = Real.log L.sc.x + L.sc.L + Real.log D.host.rdE := by
    unfold SizeData₂.La Scale.a
    rw [Real.log_mul (by positivity) hr0.ne', Real.log_mul hx0.ne' hb0.ne']
    unfold Scale.b
    rw [Real.log_exp]
  have hOm : L.logOm = Real.eulerMascheroniConstant + (Real.log Real.pi + Real.log 2 - Real.log D.host.rdE) - L.logDerivativeAtOne := by
    unfold SizeData₂.logOm Host.v
    rw [div_div_eq_mul_div, Real.log_div (by positivity) hr0.ne', Real.log_mul Real.pi_pos.ne' (by norm_num)]
  rw [hLa, hOm]
  have hg1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hg0 : 0 ≤ Real.eulerMascheroniConstant := by have := Real.one_half_lt_eulerMascheroniConstant; linarith
  have hpi : Real.log Real.pi ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    exact Real.log_le_log Real.pi_pos (by have := Real.pi_lt_four; norm_num; linarith)
  have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hl2 := Real.log_two_gt_d9
  have hl20 : 0 ≤ Real.log 2 := by linarith
  have hx16 : 4 * Real.log 2 ≤ Real.log L.sc.x := by
    have : Real.log 16 ≤ Real.log L.sc.x := Real.log_le_log (by norm_num) hB.1
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hdl' := abs_le.1 hdl
  have hLx : L.sc.x ^ L.sc.eps = L.sc.L := rfl
  rw [abs_le]
  constructor <;> nlinarith [hdl'.1, hdl'.2]
theorem nf_lam (G : Type) [Group G] [Fintype G] (hS : SizesAt L) (hB : BigX L) (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) :
    ((ofRecord D L Del h0).R.m : ℝ) * Real.log (Fintype.card G : ℝ) ≤ (ofRecord D L Del h0).sc.b := by
  show (D.R.m : ℝ) * Real.log (Fintype.card G : ℝ) ≤ L.sc.b
  have hS' := hS
  have hK := hS.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSG, -⟩ := hS
  have hg0 : (0 : ℝ) < D.host.g 0 := by exact_mod_cast (D.host.g_prime 0).pos
  have hlam : Real.log (Fintype.card G : ℝ) ≤
      2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * Real.log (2 * (D.host.g 0 : ℝ)) := by
    have h := GZeroLogBound D (D.host.g 0 : ℝ) (fun i => (hSG i 0).2.1)
    rw [hc]
    exact h
  have hL1 : 1 ≤ L.sc.L := le_of_lt (Formalism.L2.DIV.NumDatum.one_lt_L (ofRecord D L Del h0))
  have hth := Formalism.MainNotions.DIV.Proofs.HHParts.xth_le (L := L)
  have hlg : Real.log (2 * (D.host.g 0 : ℝ)) ≤ 2 * L.sc.L ^ 2 := by
    rw [Real.log_mul (by norm_num) hg0.ne']
    have h1 := (hSG 0 0).2.2
    have h2 : L.sc.x ^ szTh L * L.sc.L ≤ L.sc.L * L.sc.L := mul_le_mul_of_nonneg_right hth (by linarith)
    have h3 := Real.log_two_lt_d9
    nlinarith
  have hP1 := one_le_szPol L
  have hP0 : (0 : ℝ) ≤ szPol L := by linarith
  have hm := m_le L; have hf := f_le L; have hL := L_le L
  have hr : (D.R.r : ℝ) ≤ szPol L := (r_le_alt_alt (D := D)).trans (t_le L)
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ D.R.r := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L.sc.L := by linarith
  have hP4 : 16 ≤ szPol L := hB.1.trans (Formalism.MainNotions.DIV.Proofs.HHParts.x_le L hK)
  have hlog0 : 0 ≤ Real.log (Fintype.card G : ℝ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h1 : (D.R.m : ℝ) * Real.log (Fintype.card G : ℝ) ≤
      (D.R.m : ℝ) * (2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * (2 * L.sc.L ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hm0
    exact hlam.trans (mul_le_mul_of_nonneg_left hlg (by positivity))
  have h2 : (D.R.m : ℝ) * (2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * (2 * L.sc.L ^ 2)) ≤
      4 * (szPol L * (szPol L * szPol L ^ 2 * szPol L ^ 2)) := by
    have e : (D.R.m : ℝ) * (2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * (2 * L.sc.L ^ 2)) =
        4 * ((D.R.m : ℝ) * ((D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * L.sc.L ^ 2)) := by ring
    rw [e]
    gcongr
  have h3 : 4 * (szPol L * (szPol L * szPol L ^ 2 * szPol L ^ 2)) ≤ szPol L ^ 7 := by
    have e : szPol L ^ 7 = szPol L * (szPol L * (szPol L * szPol L ^ 2 * szPol L ^ 2)) := by ring
    rw [e]
    have : (0 : ℝ) ≤ szPol L * (szPol L * szPol L ^ 2 * szPol L ^ 2) := by positivity
    nlinarith
  linarith [P_le_b hS' hB (e := 7) (by norm_num)]
theorem eta_half (hS : SizesAt L) : L.etaSz ≤ L.sc.b / 2 := by
  have hN := hS.1
  obtain ⟨-, -, hK, -, -, -, -, -, -, -, -, -, -, hE, -⟩ := hS
  have ht := t_five (D := D)
  have hk1 := k_one hK
  have hn := n_pos hN
  have hf : (1 : ℝ) ≤ D.R.f := by rw [Formalism.MainNotions.DIV.Proofs.HHParts.f_eq]; linarith
  have hb := one_le_b L
  have hM : (2 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ 3 := one_le_pow₀ hk1
    have h2 : (2 : ℝ) ≤ (D.R.t : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ D.R.t by linarith) 3
      norm_num at this
      linarith
    have h3 : (2 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f := by nlinarith
    nlinarith
  refine hE.2.1.trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hM
theorem b'_quarter (hS : SizesAt L) (hB : BigX L) : L.sc.b' ≤ L.sc.b / 4 := by
  have hK := hS.2.2.1
  have hxP := Formalism.MainNotions.DIV.Proofs.HHParts.x_le L hK
  have hP16 : 16 ≤ szPol L := hB.1.trans hxP
  have hX := P_le_X' hS hB (e := 2) (by norm_num)
  have hX1 := one_le_X' L
  have hx0 := x_pos' (L := L)
  have hb := one_le_b L
  have h4x : 4 * L.sc.x ≤ L.sc.X' := by nlinarith
  unfold Scale.b' Scale.a
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith
theorem size_le_two_b (hS : SizesAt L) (hB : BigX L) :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z, (ofRecord D L Del h0).w j z ≤ 2 * (ofRecord D L Del h0).sc.b := by
  intro j h1 h2 z
  rw [ofRecord_w D L Del h0 h1 z]
  show wj D j (tauPl D z) ≤ 2 * L.sc.b
  have hN := hS.1
  have hK := hS.2.2.1
  have hRho : SizeRho L := hS.2.2.2.2.2.2.2.2.2.1
  have hBot : SizeBot L := hS.2.2.2.2.2.2.2.2.2.2.1
  have hLa : SizeLa L := hS.2.2.2.2.2.2.2.2.1
  have hEh := eta_half L hS
  have hb'q := b'_quarter L hS hB
  have hb := one_le_b L
  have hb'0 := b'_nonneg L
  have hx0 := x_pos' (L := L)
  have hXb := X'_le_b (L := L)
  have hxP := Formalism.MainNotions.DIV.Proofs.HHParts.x_le L hK
  have hX := P_le_X' hS hB (e := 1) (by norm_num)
  rw [pow_one] at hX
  have hb16 : 16 ≤ L.sc.b := by linarith [hB.1]
  have h2' : j ≤ D.R.m := h2
  set τ := tauPl D z
  rcases Formalism.MainNotions.DIV.Proofs.HHParts.top_or τ with ⟨t, ht⟩ | hnt
  · obtain ⟨-, w2⟩ := L.win_top j h1 h2' τ t ht
    have hbt := hBot t
    have hk0 : (0 : ℝ) < D.R.k := by linarith [k_one hK]
    have hLaG := Formalism.MainNotions.DIV.Proofs.HHParts.LaG_pos hLa
    have hNst : 0 ≤ szNst L := by
      unfold szNst Scale.delta1
      have := x_pos' (L := L)
      positivity
    have hxe : 0 ≤ L.sc.x ^ L.sc.eps := Real.rpow_nonneg hx0.le _
    have hq : szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k ≤ 1 := by
      have h2t : 0 ≤ L.sc.x ^ szTh L * Real.log L.sc.x * L.LaG / D.R.k := by
        have := Real.log_nonneg (x_one (L := L))
        have := Real.rpow_nonneg hx0.le (szTh L)
        positivity
      have hxm2 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (x_one (L := L)) (by norm_num)
      have hR := hRho
      unfold SizeRho at hR
      have e : 4 * szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k = 4 * (szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by ring
      rw [e] at hR
      linarith
    have hbt2 : (L.bT t : ℝ) ≤ 2 * L.sc.b' := by
      have e : szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
          (szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' := by ring
      rw [e] at hbt
      nlinarith
    have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self hb'0 (x_one (L := L))
    linarith
  · by_cases hth : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
    · obtain ⟨-, w2⟩ := L.win_thick j h1 h2' τ hth
      linarith
    · have hthin : D.host.IsThin (D.eTau τ : D.R.GG) := ⟨(D.eTau τ).2, hnt, hth⟩
      obtain ⟨-, w2⟩ := L.win_thin j h1 h2' τ hthin
      have hw := w''_le (L := L) hN
      linarith
end Formalism.L2.DIV.Arith4S
end
noncomputable section
namespace Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
theorem tauPl_top_iff (z : Bool × HH D) :
    ((D.eTau (tauPl D z) : D.R.Psi) : D.R.GG) ∈ D.host.topPlaces ↔
      (z.1 = false ∧ z.2 ∈ D.host.TT) := by
  classical
  have e : ((D.eTau (tauPl D z) : D.R.Psi) : D.R.GG) = plGG D z := by
    unfold tauPl
    rw [Equiv.apply_symm_apply]
  rw [e]
  unfold Host.topPlaces
  rw [Finset.mem_image]
  obtain ⟨β, t⟩ := z
  constructor
  · rintro ⟨t', ht', h⟩
    cases β
    · have h2 : D.R.tau1 t' = D.R.tau1 t := h
      have h3 : t' = t := D.R.toFrame.tau1_injective h2
      exact ⟨rfl, h3 ▸ ht'⟩
    · exact absurd (show D.R.tau1 t' = D.R.tau2 t from h) (D.R.toFrame.ramifiedTau1_ne_ramifiedTau2 t' t)
  · rintro ⟨h1, h2⟩
    have h1' : β = false := h1
    subst h1'
    exact ⟨t, h2, rfl⟩
theorem nf_inter_rec (hDel : D.s.Del = (Del : ℚ)) (u : D.what₂.Word) :
    ∀ z (i : ℕ) (h : i + 1 < (ofRecord D L Del h0).R.k),
      (ofRecord D L Del h0).sigPar z i < (ofRecord D L Del h0).uW (letterOf D L Del h0 u) z ⟨i, by omega⟩ ∧
        (ofRecord D L Del h0).uW (letterOf D L Del h0 u) z ⟨i + 1, h⟩ < (ofRecord D L Del h0).sigPar z i := by
  intro z i h
  rw [ofRecord_uW D L Del h0 hDel u z, ofRecord_uW D L Del h0 hDel u z]
  have hi : i < D.R.k - 1 := by have : i + 1 < D.R.k := h; omega
  have hs : (ofRecord D L Del h0).sigPar z i = (D.hc (tauPl D z)).v ⟨i, hi⟩ := by
    unfold NumDatum.sigPar
    rw [dif_pos hi]
  rw [hs]
  have hv : (D.hcW u (tauPl D z)).v = (D.hc (tauPl D z)).v := D.hcW_v u _
  have h1 := (D.hcW u (tauPl D z)).u_gt_v ⟨i, hi⟩
  have h2 := (D.hcW u (tauPl D z)).v_gt_u ⟨i, hi⟩
  rw [hv] at h1 h2
  exact ⟨h1, h2⟩
def swRec : ℝ := (1 + |L.Cc|) * L.Sc
def constantOneChoice : ℝ := 2 * (1 + |L.Cc|)
theorem Sc_rec (hDel : D.s.Del = (Del : ℚ)) : (ofRecord D L Del h0).Sc = L.Sc := by
  unfold NumDatum.Sc
  rw [L.Sc_eq, hDel]
  push_cast
  rfl
theorem nf_C1two_rec : 2 ≤ constantOneChoice L := by
  unfold constantOneChoice
  have := abs_nonneg L.Cc
  linarith
theorem nf_C1S_rec (hDel : D.s.Del = (Del : ℚ)) : 2 * swRec L ≤ constantOneChoice L * (ofRecord D L Del h0).Sc := by
  rw [Sc_rec L Del h0 hDel]
  unfold swRec constantOneChoice
  nlinarith [L.Sc_pos]
theorem nf_off_rec (P5 : ParameterChoice' D L) :
    ∀ z : RPl (ofRecord D L Del h0).R, ¬ (z.1 = false ∧ z.2 ∈ (ofRecord D L Del h0).TT) →
      0 ≤ ((ofRecord D L Del h0).hc z).u ⟨(ofRecord D L Del h0).R.k - 1, by have := (ofRecord D L Del h0).R.m_add_three_le_k; omega⟩ +
          (((ofRecord D L Del h0).R.k : ℚ) - 1) / 2 ∧
        ((((ofRecord D L Del h0).hc z).u ⟨0, by have := (ofRecord D L Del h0).R.m_add_three_le_k; omega⟩ -
          (((ofRecord D L Del h0).R.k : ℚ) - 1) / 2 : ℚ) : ℝ) ≤ swRec L := by
  intro z hz
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hnt : ((D.eTau (tauPl D z) : D.R.Psi) : D.R.GG) ∉ D.host.topPlaces :=
    fun h => hz ((tauPl_top_iff z).1 h)
  set τ := tauPl D z with hτ
  have hext := P5.uk_extreme τ (by omega) hnt
  have hv := (L.cloud_v τ ⟨D.R.k - 2, by omega⟩).1
  have hv0 := (L.cloud_v τ ⟨0, by omega⟩).2
  have hg := (L.cloud_gap τ (by omega) hnt).2
  constructor
  · show 0 ≤ (D.hc τ).u ⟨D.R.k - 1, by omega⟩ + ((D.R.k : ℚ) - 1) / 2
    rw [hext]
    have hv' : (0 : ℚ) ≤ (D.hc τ).v ⟨D.R.k - 2, by omega⟩ := by exact_mod_cast hv
    have hk' : (5 : ℚ) ≤ D.R.k := by exact_mod_cast hk
    linarith
  · show ((((D.hc τ).u ⟨0, by omega⟩ - ((D.R.k : ℚ) - 1) / 2 : ℚ)) : ℝ) ≤ swRec L
    unfold swRec
    push_cast at hg ⊢
    have hk' : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk
    have hS := L.Sc_pos
    have hC : L.Cc * L.Sc ≤ |L.Cc| * L.Sc := mul_le_mul_of_nonneg_right (le_abs_self _) hS.le
    nlinarith
theorem nf_top_rec :
    ∀ t ∈ (ofRecord D L Del h0).TT, 0 ≤ (ofRecord D L Del h0).aT t ∧ 0 ≤ (ofRecord D L Del h0).bT t ∧
      0 ≤ (ofRecord D L Del h0).sigPar (false, t) ((ofRecord D L Del h0).R.k - 2) +
        (((ofRecord D L Del h0).R.k : ℚ) - 2) / 2 ∧
      ((((ofRecord D L Del h0).sigPar (false, t) 0 - (((ofRecord D L Del h0).R.k : ℚ) - 2) / 2 : ℚ)) : ℝ) ≤ swRec L := by
  intro t ht
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hk0 : 0 < D.R.k := by omega
  set τ := tauPl D (false, t) with hτ
  have htop : (D.eTau τ : D.R.GG) = D.R.tau1 (⟨t, ht⟩ : D.host.TT) := by
    rw [hτ]
    unfold tauPl
    rw [Equiv.apply_symm_apply]
    rfl
  have hu := L.top_u τ ⟨t, ht⟩ hk0 htop
  have hv := (L.cloud_v τ ⟨D.R.k - 2, by omega⟩).1
  have hv0 := (L.cloud_v τ ⟨0, by omega⟩).2
  have ha := (L.aT_win ⟨t, ht⟩).1
  have hb := L.bT_ge ⟨t, ht⟩
  have ha0 : 0 ≤ L.sc.a := le_of_lt (mul_pos (lt_trans zero_lt_one L.sc.one_lt_alt) (Real.exp_pos _))
  have hb0 : 0 ≤ L.sc.b' := div_nonneg ha0 (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := ofRecord_aT D L Del h0 ⟨t, ht⟩
    have : (0 : ℝ) ≤ (((ofRecord D L Del h0).aT t : ℚ) : ℝ) := by rw [e]; linarith
    exact_mod_cast this
  · have : (0 : ℝ) ≤ (((ofRecord D L Del h0).bT t : ℚ) : ℝ) := by
      unfold NumDatum.bT
      push_cast
      have hu2 : ((((ofRecord D L Del h0).hc (false, t)).u ⟨(ofRecord D L Del h0).R.k - 1, by show D.R.k - 1 < D.R.k; omega⟩ : ℚ) : ℝ) =
          -(L.bT ⟨t, ht⟩ : ℝ) - ((D.R.k : ℝ) - 1) / 2 := hu.2
      rw [hu2]
      show (0 : ℝ) ≤ -(-(L.bT ⟨t, ht⟩ : ℝ) - ((D.R.k : ℝ) - 1) / 2) - ((D.R.k : ℝ) - 1) / 2
      linarith
    exact_mod_cast this
  · have hs : (ofRecord D L Del h0).sigPar (false, t) ((ofRecord D L Del h0).R.k - 2) = (D.hc τ).v ⟨D.R.k - 2, by omega⟩ := by
      unfold NumDatum.sigPar
      rw [dif_pos (show (ofRecord D L Del h0).R.k - 2 < (ofRecord D L Del h0).R.k - 1 by
        show D.R.k - 2 < D.R.k - 1; omega)]
    rw [hs]
    have hv' : (0 : ℚ) ≤ (D.hc τ).v ⟨D.R.k - 2, by omega⟩ := by exact_mod_cast hv
    have hk' : (5 : ℚ) ≤ D.R.k := by exact_mod_cast hk
    show 0 ≤ (D.hc τ).v ⟨D.R.k - 2, by omega⟩ + ((D.R.k : ℚ) - 2) / 2
    linarith
  · have hs : (ofRecord D L Del h0).sigPar (false, t) 0 = (D.hc τ).v ⟨0, by omega⟩ := by
      unfold NumDatum.sigPar
      rw [dif_pos (show 0 < (ofRecord D L Del h0).R.k - 1 by show 0 < D.R.k - 1; omega)]
    rw [hs]
    unfold swRec
    push_cast
    have hk' : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk
    have hS := L.Sc_pos
    have : 0 ≤ |L.Cc| * L.Sc := mul_nonneg (abs_nonneg _) hS.le
    show (((D.hc τ).v ⟨0, by omega⟩ : ℚ) : ℝ) - ((D.R.k : ℝ) - 2) / 2 ≤ (1 + |L.Cc|) * L.Sc
    nlinarith
section Blocks
variable (N : NumDatum)
theorem nu_blk_eq (δ : Code N) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ N.R.m) (z : RPl N.R) (i : ℕ) (hik : N.R.k ≤ i)
    (hi : i < N.R.N (j - 1)) :
    ∃ (q : ℕ) (hq : q < j - 1), N.nu δ j z i = (N.hc z).e ⟨j - 1, by omega⟩ - (N.hc z).e ⟨q, by omega⟩ -
      (((j - 1 - q : ℕ) : ℚ)) * ((N.R.t : ℚ) + 1) := by
  set q := (i - N.R.k) / (N.R.t + 1) with hqdef
  set r := (i - N.R.k) % (N.R.t + 1) with hrdef
  have hdm : (N.R.t + 1) * q + r = i - N.R.k := Nat.div_add_mod (i - N.R.k) (N.R.t + 1)
  have hN : N.R.N (j - 1) = N.R.k + (j - 1) * (N.R.t + 1) := rfl
  have hlt : i - N.R.k < (j - 1) * (N.R.t + 1) := by omega
  have hq : q < j - 1 := by
    rw [hqdef]
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
  refine ⟨q, hq, ?_⟩
  unfold NumDatum.nu NumDatum.srcPar NumDatum.eQ
  rw [dif_neg (show ¬ i < N.R.k by omega), dif_pos (show q < N.R.m by omega),
    dif_pos (show 1 ≤ j ∧ j ≤ N.R.m from ⟨hj1, hjm⟩)]
  have hr : r < N.R.t + 1 := Nat.mod_lt _ (by omega)
  have hi' : (i : ℚ) = N.R.k + q * ((N.R.t : ℚ) + 1) + r := by
    have : i = N.R.k + (N.R.t + 1) * q + r := by omega
    rw [this]
    push_cast
    ring
  have hNj : (N.R.N j : ℚ) = N.R.k + j * ((N.R.t : ℚ) + 1) := by
    show ((N.R.k + j * (N.R.t + 1) : ℕ) : ℚ) = _
    push_cast
    ring
  have hNj1 : (N.R.N (j - 1) : ℚ) = N.R.k + ((j : ℚ) - 1) * ((N.R.t : ℚ) + 1) := by
    rw [hN]
    push_cast [Nat.cast_sub hj1]
    ring
  have hjq : (((j - 1 - q : ℕ)) : ℚ) = (j : ℚ) - 1 - q := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hj1]
    push_cast
    ring
  have hrr : (((r + 1 : ℕ)) : ℚ) = (r : ℚ) + 1 := by push_cast; ring
  rw [hjq, hNj, hNj1, hi']
  rw [← hrdef] at *
  push_cast
  ring
theorem e_gap (h : HCParam N.R) : ∀ (d a : ℕ) (hb : a + d < N.R.m),
    ((d : ℚ)) * ((N.R.t : ℚ) + 3) ≤ h.e ⟨a + d, hb⟩ - h.e ⟨a, by omega⟩ := by
  intro d
  induction d with
  | zero => intro a hb; simp
  | succ d ih =>
    intro a hb
    have h1 := ih a (by omega)
    have h2 := h.gap_be ⟨a + d + 1, hb⟩
    have h3 := h.gap_eb ⟨a + d, by omega⟩ (by show a + d + 1 < N.R.m; omega)
    have e1 : (⟨a + (d + 1), hb⟩ : Fin N.R.m) = ⟨a + d + 1, hb⟩ := Fin.ext (by simp; omega)
    rw [e1]
    push_cast
    have e2 : (⟨(⟨a + d, by omega⟩ : Fin N.R.m).1 + 1, (show a + d + 1 < N.R.m by omega)⟩ : Fin N.R.m) = ⟨a + d + 1, hb⟩ :=
      Fin.ext rfl
    rw [e2] at h3
    linarith
end Blocks
theorem blk_of (N : NumDatum) (δ : Code N) (η : ℝ) (hη : 0 ≤ η)
    (hbe : ∀ z (a c : Fin N.R.m), ((((N.hc z).e c - (N.hc z).b a : ℚ)) : ℝ) ≤ η) :
    ∀ j, 1 ≤ j → j ≤ N.R.m → ∀ z,
      (∑ i ∈ Finset.Ico N.R.k (N.R.N (j - 1)), ((N.nu δ j z i : ℚ) : ℝ)) ≤ (N.R.m : ℝ) * ((N.R.t : ℝ) + 1) * η := by
  intro j hj1 hjm z
  have hbound : ∀ i ∈ Finset.Ico N.R.k (N.R.N (j - 1)), (((N.nu δ j z i : ℚ)) : ℝ) ≤ η := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    obtain ⟨q, hq, e⟩ := nu_blk_eq N δ j hj1 hjm z i hi.1 hi.2
    rw [e]
    have hb := hbe z ⟨q, by omega⟩ ⟨j - 1, by omega⟩
    have hgap := (N.hc z).gap_be ⟨q, by omega⟩
    have hgap' : ((((N.hc z).e ⟨q, by omega⟩ - (N.hc z).b ⟨q, by omega⟩ : ℚ)) : ℝ) ≥ ((N.R.t : ℝ) + 3) / 2 := by
      have h2 : ((((N.R.t : ℚ) + 3) / 2 : ℚ) : ℝ) ≤ (((N.hc z).e ⟨q, by omega⟩ - (N.hc z).b ⟨q, by omega⟩ : ℚ) : ℝ) := by
        exact_mod_cast hgap
      push_cast at h2 ⊢
      linarith
    have ht' : (0 : ℝ) ≤ (((j - 1 - q : ℕ)) : ℝ) * ((N.R.t : ℝ) + 1) := by positivity
    have ht0 : (0 : ℝ) ≤ N.R.t := Nat.cast_nonneg _
    push_cast at hb hgap' ⊢
    linarith
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hN : N.R.N (j - 1) - N.R.k = (j - 1) * (N.R.t + 1) := by
    show N.R.k + (j - 1) * (N.R.t + 1) - N.R.k = _
    omega
  rw [hN]
  push_cast [Nat.cast_sub hj1]
  have hjm' : (j : ℝ) ≤ (N.R.m : ℝ) := by exact_mod_cast hjm
  have ht0 : (0 : ℝ) ≤ N.R.t := Nat.cast_nonneg _
  have : ((j : ℝ) - 1) * ((N.R.t : ℝ) + 1) ≤ (N.R.m : ℝ) * ((N.R.t : ℝ) + 1) := by nlinarith
  nlinarith
theorem nf_blk_rec (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) (u : D.what₂.Word) :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z,
      (∑ i ∈ Finset.Ico (ofRecord D L Del h0).R.k ((ofRecord D L Del h0).R.N (j - 1)),
          (((ofRecord D L Del h0).nu (letterOf D L Del h0 u) j z i : ℚ) : ℝ)) ≤
        ((ofRecord D L Del h0).R.m : ℝ) * (((ofRecord D L Del h0).R.t : ℝ) + 1) * (ofRecord D L Del h0).eta := by
  have heta : (ofRecord D L Del h0).eta = L.etaSz := by rw [hh0]; rfl
  refine blk_of (ofRecord D L Del h0) (letterOf D L Del h0 u) (ofRecord D L Del h0).eta
    (by rw [heta]; exact L.etaSz_pos.le) ?_
  intro z a c
  rw [heta]
  have := (abs_le.1 (L.be_close (tauPl D z) a c)).1
  show ((((D.hc (tauPl D z)).e c - (D.hc (tauPl D z)).b a : ℚ)) : ℝ) ≤ L.etaSz
  push_cast at this ⊢
  linarith
section Sizes
theorem place_cases (τ : D.what₂.Tau) :
    (D.eTau τ : D.R.GG) ∈ D.host.topPlaces ∨
      ((D.eTau τ : D.R.GG) ∉ D.host.topPlaces ∧ (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces) ∨
      D.host.IsThin (D.eTau τ : D.R.GG) := by
  by_cases h1 : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
  · exact Or.inl h1
  by_cases h2 : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  exact Or.inr (Or.inr ⟨(D.eTau τ).2, h1, h2⟩)
theorem a_nonneg_rec : 0 ≤ L.sc.a := le_of_lt (mul_pos (lt_trans zero_lt_one L.sc.one_lt_alt) (Real.exp_pos _))
theorem b'_nonneg_rec : 0 ≤ L.sc.b' := div_nonneg (a_nonneg_rec L) (Real.exp_pos _).le
theorem top_of_mem (τ : D.what₂.Tau) (h : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces) :
    ∃ t : D.host.TT, (D.eTau τ : D.R.GG) = D.R.tau1 t := by
  unfold Host.topPlaces at h
  obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h
  exact ⟨⟨t, ht⟩, e.symm⟩
theorem wj_ge_rec (X : ℝ) (hb : X ≤ L.sc.b) (hw : X ≤ L.sc.w'' D.R.n) (hb' : X ≤ L.sc.b') :
    ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, X ≤ wj D j τ := by
  intro j hj1 hjm τ
  rcases place_cases τ with h | h | h
  · obtain ⟨t, ht⟩ := top_of_mem τ h
    have hw := (L.win_top j hj1 hjm τ t ht).1
    have hbt := L.bT_ge t
    have : 0 ≤ L.sc.b' / L.sc.x := div_nonneg (b'_nonneg_rec L) (by linarith [L.sc.one_lt_alt])
    linarith
  · linarith [(L.win_thick j hj1 hjm τ h.2).1]
  · linarith [(L.win_thin j hj1 hjm τ h).1]
theorem nf_sw_rec (hb : ((ofRecord D L Del h0).Nm : ℝ) ≤ L.sc.b) (hw : ((ofRecord D L Del h0).Nm : ℝ) ≤ L.sc.w'' D.R.n)
    (hb' : ((ofRecord D L Del h0).Nm : ℝ) ≤ L.sc.b') :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z,
      (((ofRecord D L Del h0).R.k : ℝ) + (2 * (j : ℝ) - 1) * (((ofRecord D L Del h0).R.t : ℝ) + 1)) / 2 ≤
        (ofRecord D L Del h0).w j z := by
  intro j hj1 hjm z
  rw [ofRecord_w D L Del h0 hj1 z]
  have h := wj_ge_rec L _ hb hw hb' j hj1 hjm (tauPl D z)
  refine le_trans ?_ h
  show _ ≤ ((D.R.k + D.R.m * (D.R.t + 1) : ℕ) : ℝ)
  push_cast
  have hjm' : (j : ℝ) ≤ D.R.m := by exact_mod_cast hjm
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  show ((D.R.k : ℝ) + (2 * (j : ℝ) - 1) * ((D.R.t : ℝ) + 1)) / 2 ≤ _
  nlinarith
theorem nu_nonneg_from_bounds (hDel : D.s.Del = (Del : ℚ)) (P5 : ParameterChoice' D L) (u : D.what₂.Word)
    (hb : ((ofRecord D L Del h0).Nm : ℝ) + 1 ≤ L.sc.b) (hw : ((ofRecord D L Del h0).Nm : ℝ) + 1 ≤ L.sc.w'' D.R.n)
    (hb' : ((ofRecord D L Del h0).Nm : ℝ) + D.R.k ≤ L.sc.b' / L.sc.x) :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z, ∀ i < (ofRecord D L Del h0).R.N (j - 1),
      0 ≤ (ofRecord D L Del h0).nu (letterOf D L Del h0 u) j z i := by
  intro j hj1 hjm z i hi
  by_cases hik : (ofRecord D L Del h0).R.k ≤ i
  · obtain ⟨q, hq, e⟩ := nu_blk_eq (ofRecord D L Del h0) (letterOf D L Del h0 u) j hj1 hjm z i hik hi
    rw [e]
    have hg := e_gap (ofRecord D L Del h0) ((ofRecord D L Del h0).hc z) (j - 1 - q) q (by omega)
    have e1 : (⟨q + (j - 1 - q), by omega⟩ : Fin (ofRecord D L Del h0).R.m) = ⟨j - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1] at hg
    have : (0 : ℚ) ≤ (((j - 1 - q : ℕ)) : ℚ) := Nat.cast_nonneg _
    linarith
  · rw [not_le] at hik
    have hik2 : i < D.R.k := hik
    have hjm2 : j ≤ D.R.m := hjm
    have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
    set τ := tauPl D z with hτ
    have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
    have hb'0 := b'_nonneg_rec L
    have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self hb'0 hx1.le
    have hbx0 : 0 ≤ L.sc.b' / L.sc.x := div_nonneg hb'0 (by linarith)
    have hkR : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk

    have hnu : (((ofRecord D L Del h0).nu (letterOf D L Del h0 u) j z i : ℚ) : ℝ) =
        (((D.hcW u τ).u ⟨i, hik⟩ : ℚ) : ℝ) + wj D j τ -
          (((D.R.N (j - 1) : ℝ) + D.R.N j - 1 - 2 * (i : ℝ)) / 2) := by
      have hw' := ofRecord_w D L Del h0 hj1 z
      unfold NumDatum.nu NumDatum.srcPar
      rw [dif_pos hik, ofRecord_uW D L Del h0 hDel u z]
      unfold NumDatum.w at hw'
      push_cast
      rw [hw']
      rfl

    have hNs : ((D.R.N (j - 1) : ℝ) + D.R.N j - 1 - 2 * (i : ℝ)) / 2 ≤ ((ofRecord D L Del h0).Nm : ℝ) - 1 / 2 := by
      have h1 : D.R.N (j - 1) ≤ D.R.N D.R.m :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (D.R.t + 1) (show j - 1 ≤ D.R.m by omega)) D.R.k
      have h2 : D.R.N j ≤ D.R.N D.R.m := Nat.add_le_add_left (Nat.mul_le_mul_right (D.R.t + 1) hjm2) D.R.k
      have h1' : (D.R.N (j - 1) : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast h1
      have h2' : (D.R.N j : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast h2
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      show _ ≤ (D.R.N D.R.m : ℝ) - 1 / 2
      linarith
    have key : ((ofRecord D L Del h0).Nm : ℝ) ≤ (((D.hcW u τ).u ⟨i, hik⟩ : ℚ) : ℝ) + wj D j τ := by
      have hu_int : i < D.R.k - 1 → (0 : ℝ) ≤ (((D.hcW u τ).u ⟨i, hik⟩ : ℚ) : ℝ) := by
        intro hi1
        by_cases hi0 : i = 0
        · subst hi0
          have e := D.hcW_first u τ (by omega)
          have h1 := (D.hc τ).u_gt_v ⟨0, by omega⟩
          have h2 := (L.cloud_v τ ⟨0, by omega⟩).1
          rw [e]
          have : (0 : ℚ) ≤ (D.hc τ).v ⟨0, by omega⟩ := by exact_mod_cast h2
          have : (0 : ℚ) ≤ (D.hc τ).u ⟨0, by omega⟩ := le_of_lt (lt_of_le_of_lt this h1)
          exact_mod_cast this
        · exact (L.cloud_u u τ ⟨i, hik⟩ (by show 1 ≤ i; omega) (by show i + 1 < D.R.k; omega)).1
      rcases place_cases τ with htop | hthick
      · obtain ⟨t, ht⟩ := top_of_mem τ htop
        have hwt := (L.win_top j hj1 hjm τ t ht).1
        have hbt := L.bT_ge t
        by_cases hil : i = D.R.k - 1
        · subst hil
          have e := D.hcW_last u τ (by omega)
          have hu := (L.top_u τ t (by omega) ht).2
          have e2 : (⟨D.R.k - 1, hik⟩ : Fin D.R.k) = ⟨D.R.k - 1, by omega⟩ := rfl
          rw [e2, e, hu]
          show (D.R.N D.R.m : ℝ) ≤ _
          have : ((ofRecord D L Del h0).Nm : ℝ) = D.R.N D.R.m := rfl
          linarith
        · have h0u := hu_int (by omega)
          have : ((ofRecord D L Del h0).Nm : ℝ) = D.R.N D.R.m := rfl
          linarith
      · have hoff : (D.eTau τ : D.R.GG) ∉ D.host.topPlaces ∧ wj D j τ ≥ ((ofRecord D L Del h0).Nm : ℝ) + 1 := by
          rcases hthick with hth | hth
          · exact ⟨hth.1, by linarith [(L.win_thick j hj1 hjm τ hth.2).1]⟩
          · exact ⟨hth.2.1, by linarith [(L.win_thin j hj1 hjm τ hth).1]⟩
        by_cases hil : i = D.R.k - 1
        · subst hil
          have e := D.hcW_last u τ (by omega)
          have hext := P5.uk_extreme τ (by omega) hoff.1
          have hv := (L.cloud_v τ ⟨D.R.k - 2, by omega⟩).1
          have e2 : (⟨D.R.k - 1, hik⟩ : Fin D.R.k) = ⟨D.R.k - 1, by omega⟩ := rfl
          rw [e2, e, hext]
          push_cast
          linarith [hoff.2]
        · have h0u := hu_int (by omega)
          linarith [hoff.2]
    have := key
    have hfin : (0 : ℝ) ≤ (((ofRecord D L Del h0).nu (letterOf D L Del h0 u) j z i : ℚ) : ℝ) := by
      rw [hnu]
      linarith
    exact_mod_cast hfin
end Sizes
section Top
theorem two_le_rd (N : NumDatum) : 2 ≤ N.rd := by
  have h : (4 * N.R.ord : ℝ) ≤ N.rd ^ 2 := N.H.der.rd_sq_ge
  have ho : (1 : ℝ) ≤ N.R.ord := by exact_mod_cast N.R.ord_pos
  have h0 : 0 ≤ N.rd := Real.rpow_nonneg (abs_nonneg _) _
  nlinarith
theorem Sc_le_b (P5 : ParameterChoice' D L) : L.Sc ≤ L.sc.b := by
  have hk : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (show 1 ≤ D.R.k by omega)
  have hS := L.Sc_pos
  have h1 : L.Sc ≤ (D.R.k : ℝ) * L.Sc := by nlinarith
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hb0 : 0 < L.sc.b := Real.exp_pos _
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hX : 1 ≤ L.sc.X' := Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hw : L.sc.w'' D.R.n ≤ L.sc.b := by
    unfold Scale.w'' Scale.b' Scale.a
    have hxn : 0 < L.sc.x * D.R.n := by positivity
    rw [div_div, div_le_iff₀ (by positivity)]
    have : L.sc.x * L.sc.b ≤ L.sc.x * L.sc.b * (L.sc.X' * D.R.n) := by
      have h1 : 1 ≤ L.sc.X' * D.R.n := by nlinarith
      exact le_mul_of_one_le_right (by positivity) h1
    nlinarith
  linarith [P5.kS_le]
theorem nf_rowsA_rec (P5 : ParameterChoice' D L) (hx : 3 + |L.Cc| ≤ L.sc.x)
    (hw2b : ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z, (ofRecord D L Del h0).w j z ≤ 2 * (ofRecord D L Del h0).sc.b) :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z,
      (ofRecord D L Del h0).w j z + swRec L ≤ (ofRecord D L Del h0).sc.a * (ofRecord D L Del h0).rd := by
  intro j hj1 hjm z
  have h1 := hw2b j hj1 hjm z
  have hS := Sc_le_b L P5
  have hS0 := L.Sc_pos
  have hrd := two_le_rd (ofRecord D L Del h0)
  have hb0 : 0 < L.sc.b := Real.exp_pos _
  have ha : (ofRecord D L Del h0).sc.a = L.sc.x * L.sc.b := rfl
  have hbb : (ofRecord D L Del h0).sc.b = L.sc.b := rfl
  rw [ha]
  rw [hbb] at h1
  unfold swRec
  have hc : (1 + |L.Cc|) * L.Sc ≤ (1 + |L.Cc|) * L.sc.b := mul_le_mul_of_nonneg_left hS (by positivity)
  have hxb : (3 + |L.Cc|) * L.sc.b ≤ L.sc.x * L.sc.b := mul_le_mul_of_nonneg_right hx hb0.le
  have hxb0 : 0 ≤ L.sc.x * L.sc.b := by nlinarith [L.sc.one_lt_alt]
  nlinarith
theorem nf_topsA_rec (hx : 3 ≤ L.sc.x)
    (hw2b : ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z, (ofRecord D L Del h0).w j z ≤ 2 * (ofRecord D L Del h0).sc.b) :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ t ∈ (ofRecord D L Del h0).TT,
      (((ofRecord D L Del h0).aT t : ℚ) : ℝ) + (ofRecord D L Del h0).w j (false, t) ≤
        (ofRecord D L Del h0).sc.a * (ofRecord D L Del h0).rd := by
  intro j hj1 hjm t ht
  have h1 := hw2b j hj1 hjm (false, t)
  rw [ofRecord_aT D L Del h0 ⟨t, ht⟩]
  have haw := (L.aT_win ⟨t, ht⟩).2
  have hrd := two_le_rd (ofRecord D L Del h0)
  have hb0 : 0 < L.sc.b := Real.exp_pos _
  have hx0 : 0 < L.sc.x := by linarith
  have ha : (ofRecord D L Del h0).sc.a = L.sc.x * L.sc.b := rfl
  have hbb : (ofRecord D L Del h0).sc.b = L.sc.b := rfl
  rw [hbb] at h1
  rw [ha]
  have hk : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (show 1 ≤ D.R.k by omega)
  have hxA : L.sc.x ≤ L.sc.x ^ (Scale.A / 2) := by
    have : L.sc.x = L.sc.x ^ (1 : ℝ) := (Real.rpow_one _).symm
    conv_lhs => rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold Scale.A; norm_num)
  have hden : L.sc.x ≤ (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := by nlinarith
  have hfrac : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.b := by
    rw [div_le_iff₀ (by linarith)]
    show L.sc.x * L.sc.b ≤ L.sc.b * ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2))
    nlinarith
  have hxb : 3 * L.sc.b ≤ L.sc.x * L.sc.b := mul_le_mul_of_nonneg_right hx hb0.le
  have ha' : L.sc.a = L.sc.x * L.sc.b := rfl
  rw [ha'] at haw hfrac
  nlinarith
end Top
section Discharge
theorem w''_le_b'x : L.sc.w'' D.R.n ≤ L.sc.b' / L.sc.x := by
  have hx0 : 0 < L.sc.x := lt_trans zero_lt_one L.sc.one_lt_alt
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  unfold Scale.w''
  rw [← div_div]
  exact div_le_self (div_nonneg (b'_nonneg_rec L) hx0.le) hn
theorem b'x_le_b' : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self (b'_nonneg_rec L) L.sc.one_lt_alt.le
theorem w''_le_b : L.sc.w'' D.R.n ≤ L.sc.b := by
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hb0 : 0 < L.sc.b := Real.exp_pos _
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hX : 1 ≤ L.sc.X' := Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  unfold Scale.w'' Scale.b' Scale.a
  have hxn : 0 < L.sc.x * D.R.n := by positivity
  rw [div_div, div_le_iff₀ (by positivity)]
  have : L.sc.x * L.sc.b ≤ L.sc.x * L.sc.b * (L.sc.X' * D.R.n) := by
    have h1 : 1 ≤ L.sc.X' * D.R.n := by nlinarith
    exact le_mul_of_one_le_right (by positivity) h1
  nlinarith
theorem Nm_le_w'' (hDel : D.s.Del = (Del : ℚ)) (P5 : ParameterChoice' D L) :
    ((ofRecord D L Del h0).Nm : ℝ) + D.R.k + 1 ≤ L.sc.w'' D.R.n := by
  have hD1 : (1 : ℝ) ≤ Del := by
    have h := D.s.Del_pos
    rw [hDel] at h
    have : 0 < Del := by exact_mod_cast h
    exact_mod_cast this
  have hSc : L.Sc = (D.R.k : ℝ) * (4 * (Del : ℝ)) := by
    rw [L.Sc_eq, hDel]
    push_cast
    rfl
  have hk5 : (5 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k; have := D.R.two_le_m
    exact_mod_cast (show 5 ≤ D.R.k by omega)
  have ht : (11 : ℝ) ≤ D.R.t := by
    have := D.R.rank_add_five_le; have := D.R.m_add_three_le_k; have := D.R.two_le_m
    exact_mod_cast (show 11 ≤ D.R.t by omega)
  have hm : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hkS := P5.kS_le
  have hmt := P5.mteta
  have hte := P5.t_le_eta
  rw [hSc] at hkS
  have hNm : ((ofRecord D L Del h0).Nm : ℝ) = D.R.k + D.R.m * ((D.R.t : ℝ) + 1) := by
    show ((D.R.k + D.R.m * (D.R.t + 1) : ℕ) : ℝ) = _
    push_cast
    ring
  rw [hNm]
  have h1 : 20 * (D.R.k : ℝ) ≤ L.sc.w'' D.R.n := by
    have e1 : (D.R.k : ℝ) * 4 ≤ (D.R.k : ℝ) * (4 * (Del : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : (D.R.k : ℝ) * ((D.R.k : ℝ) * 4) ≤ (D.R.k : ℝ) * ((D.R.k : ℝ) * (4 * (Del : ℝ))) :=
      mul_le_mul_of_nonneg_left e1 (by linarith)
    have e3 : 20 * (D.R.k : ℝ) ≤ (D.R.k : ℝ) * ((D.R.k : ℝ) * 4) := by nlinarith
    linarith
  have h2 : 11 * ((D.R.m : ℝ) * ((D.R.t : ℝ) + 1)) ≤ L.sc.w'' D.R.n := by
    have : (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * 11 ≤ (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * L.etaSz :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  nlinarith
theorem nf_sw_rec' (hDel : D.s.Del = (Del : ℚ)) (P5 : ParameterChoice' D L) :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z,
      (((ofRecord D L Del h0).R.k : ℝ) + (2 * (j : ℝ) - 1) * (((ofRecord D L Del h0).R.t : ℝ) + 1)) / 2 ≤
        (ofRecord D L Del h0).w j z := by
  have h := Nm_le_w'' L Del h0 hDel P5
  have hk : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hw := w''_le_b L
  have hw' := (w''_le_b'x L).trans (b'x_le_b' L)
  exact nf_sw_rec L Del h0 (by linarith) (by linarith) (by linarith)
theorem nu_nonneg_from_conditions (hDel : D.s.Del = (Del : ℚ)) (P5 : ParameterChoice' D L) (u : D.what₂.Word) :
    ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z, ∀ i < (ofRecord D L Del h0).R.N (j - 1),
      0 ≤ (ofRecord D L Del h0).nu (letterOf D L Del h0 u) j z i := by
  have h := Nm_le_w'' L Del h0 hDel P5
  have hk : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hw := w''_le_b L
  have hw' := w''_le_b'x L
  exact nu_nonneg_from_bounds L Del h0 hDel P5 u (by linarith) (by linarith) (by linarith)
end Discharge
section Assemble
theorem numFacts_rows (hDel : D.s.Del = (Del : ℚ)) (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) (P5 : ParameterChoice' D L)
    (u : D.what₂.Word) (hx : 3 + |L.Cc| ≤ L.sc.x) (Nc lam0 C0 ce Ch : ℝ)
    (logrd : Real.log (ofRecord D L Del h0).rd ≤ (ofRecord D L Del h0).sc.L)
    (logx : Real.log (ofRecord D L Del h0).sc.x ≤ (ofRecord D L Del h0).sc.L)
    (Nc0 : 0 ≤ Nc)
    (w2b : ∀ j, 1 ≤ j → j ≤ (ofRecord D L Del h0).R.m → ∀ z, (ofRecord D L Del h0).w j z ≤ 2 * (ofRecord D L Del h0).sc.b)
    (Om : |(ofRecord D L Del h0).logOm| ≤ (ofRecord D L Del h0).La)
    (lam : ((ofRecord D L Del h0).R.m : ℝ) * lam0 ≤ (ofRecord D L Del h0).sc.b)
    (hlam0 : 0 ≤ lam0)
    (n2 : ((ofRecord D L Del h0).Nm : ℝ) ^ 2 ≤ (ofRecord D L Del h0).sc.b)
    (n3 : ((ofRecord D L Del h0).R.m : ℝ) ^ 3 * ((ofRecord D L Del h0).Nm : ℝ) ^ 2 * (ofRecord D L Del h0).sc.L ≤
      (ofRecord D L Del h0).sc.b)
    (eta : ((ofRecord D L Del h0).R.m : ℝ) * (ofRecord D L Del h0).eta * ((ofRecord D L Del h0).Nm : ℝ) *
      (ofRecord D L Del h0).sc.L ≤ (ofRecord D L Del h0).sc.b)
    (kN : ((ofRecord D L Del h0).R.k : ℝ) * ((ofRecord D L Del h0).Nm : ℝ) ≤ (ofRecord D L Del h0).sc.b)
    (kS : ((ofRecord D L Del h0).R.k : ℝ) * (ofRecord D L Del h0).Sc ≤
      (ofRecord D L Del h0).sc.w'' (ofRecord D L Del h0).R.n)
    (blkW : ((ofRecord D L Del h0).R.m : ℝ) * (((ofRecord D L Del h0).R.t : ℝ) + 1) * (ofRecord D L Del h0).eta ≤
      (ofRecord D L Del h0).sc.w'' (ofRecord D L Del h0).R.n)
    (Nw : ((ofRecord D L Del h0).Nm : ℝ) * (ofRecord D L Del h0).sc.w'' (ofRecord D L Del h0).R.n ≤
      (ofRecord D L Del h0).sc.b)
    (bN : (ofRecord D L Del h0).sc.b' * ((ofRecord D L Del h0).Nm : ℝ) ≤ (ofRecord D L Del h0).sc.a)
    (mkb : ((ofRecord D L Del h0).R.m : ℝ) * ((ofRecord D L Del h0).R.k : ℝ) * (ofRecord D L Del h0).sc.b' ≤
      (ofRecord D L Del h0).sc.a)
    (c1 : 1 ≤ C0) (c2 : C0 ≤ ce) (c3 : 0 ≤ Ch) (c4 : Ch ≤ C0)
    (c5 : Ch * (ofRecord D L Del h0).Lp ≤ C0 * (ofRecord D L Del h0).La)
    (constant_succ_le : constantOneChoice L + 1 ≤ C0) :
    (ofRecord D L Del h0).NumFacts (letterOf D L Del h0 u) Nc lam0 C0 ce Ch (swRec L) (constantOneChoice L) where
  logrd := logrd
  logx := logx
  Nc0 := Nc0
  w2b := w2b
  Om := Om
  lam := lam
  lam0 := hlam0
  n2 := n2
  n3 := n3
  eta := eta
  kN := kN
  kS := kS
  blkW := blkW
  Nw := Nw
  bN := bN
  mkb := mkb
  c1 := c1
  c2 := c2
  c3 := c3
  c4 := c4
  c5 := c5
  C1two := nf_C1two_rec L
  constant_weight_sum_bound := nf_C1S_rec L Del h0 hDel
  constant_succ_le := constant_succ_le
  sw := nf_sw_rec' L Del h0 hDel P5
  rowsA := nf_rowsA_rec L Del h0 P5 hx w2b
  topsA := nf_topsA_rec L Del h0 (by have := abs_nonneg L.Cc; linarith) w2b
  nu0 := nu_nonneg_from_conditions L Del h0 hDel P5 u
  blk := nf_blk_rec L Del h0 hh0 u
  inter := nf_inter_rec L Del h0 hDel u
  off := nf_off_rec L Del h0 P5
  top := nf_top_rec L Del h0
end Assemble
end Formalism.L2.DIV.Arith4S
end
noncomputable section
namespace Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
theorem Lp_rec : (ofRecord D L Del h0).Lp = Formalism.BasicNotions.DV.Lprime D L := by
  unfold NumDatum.Lp Formalism.BasicNotions.DV.Lprime
  rw [ofRecord_rd]
theorem log_g_le (P5 : ParameterChoice' D L) (i : Fin 2) :
    Real.log (D.host.g i : ℝ) ≤ Real.log 2 + P5.CYL * L.sc.L := by
  obtain ⟨Y, hY1, -, hY3, hY4⟩ := P5.g_Y
  have hb := one_le_b L
  have hk3 := D.R.m_add_three_le_k
  have hk : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (show 1 ≤ D.R.k by omega)
  have hkb : 1 ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
  have hY0 : 1 ≤ Y := le_trans (one_le_pow₀ hkb) hY1
  have hg := (hY4 i).2
  have hg0 : 0 < (D.host.g i : ℝ) := lt_of_lt_of_le (by linarith) (hY4 i).1
  calc Real.log (D.host.g i : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hg0 hg
    _ = Real.log 2 + Real.log Y := Real.log_mul (by norm_num) (by linarith)
    _ ≤ Real.log 2 + P5.CYL * L.sc.L := by linarith
theorem Lp_le_La (P5 : ParameterChoice' D L) (hS : SizesAt L) (hx : 9 ≤ L.sc.x) :
    (ofRecord D L Del h0).Lp ≤ (3 + 2 * P5.CYL + (max L.Ct 5 + 3)) * (ofRecord D L Del h0).La := by
  rw [Lp_rec, ofRecord_La]
  have hN : SizeN L := hS.1
  have hK : SizeK L := hS.2.2.1
  have hQD : SizeQD L := hS.2.2.2.2.2.2.1
  have hr : 1 ≤ D.host.rdE := hQD.2.2.2.2.2.2.1
  have hb := one_le_b L
  have hv := nV_one hK
  have hx0 : 0 < L.sc.x := sc_x_pos L
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hL1 : 1 < L.sc.L := Real.one_lt_rpow hx1 L.sc.eps_pos
  have hY := P5.CYL_pos
  have hg : ∀ i : Fin 2, 0 < (D.host.g i : ℝ) := fun i => by
    obtain ⟨Y, hY1, -, -, hY4⟩ := P5.g_Y
    have hk3 := D.R.m_add_three_le_k
    have hk : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (show 1 ≤ D.R.k by omega)
    have hkb : 1 ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
    have hY0 : 1 ≤ Y := le_trans (one_le_pow₀ hkb) hY1
    exact lt_of_lt_of_le (by linarith) (hY4 i).1
  have g0 := log_g_le L P5 0
  have g1 := log_g_le L P5 1
  set c : ℝ := max L.Ct 5 + 3 with hc
  have hc8 : 8 ≤ c := by have := le_max_right L.Ct 5; linarith

  have hnv : Real.log (D.R.nV : ℝ) ≤ c * Real.log L.sc.x := by
    have h1 : (D.R.nV : ℝ) ≤ L.sc.x ^ c := (nV_le L).trans (szPol_le_rpow hS hx)
    have h2 := Real.log_le_log (by linarith) h1
    rwa [Real.log_rpow hx0] at h2
  have lb : Real.log L.sc.b = L.sc.L := by unfold Scale.b; exact Real.log_exp _
  have hb0 : 0 < L.sc.b := by linarith
  have hr0 : 0 < D.host.rdE := by linarith
  have hv0 : 0 < (D.R.nV : ℝ) := by linarith
  have E1 : Formalism.BasicNotions.DV.Lprime D L = L.sc.L + Real.log D.host.rdE + Real.log (D.host.g 0 : ℝ) +
      Real.log (D.host.g 1 : ℝ) + Real.log (D.R.nV : ℝ) := by
    unfold Formalism.BasicNotions.DV.Lprime
    rw [Real.log_mul (mul_pos (mul_pos hb0 hr0) (mul_pos (hg 0) (hg 1))).ne' hv0.ne',
      Real.log_mul (mul_pos hb0 hr0).ne' (mul_pos (hg 0) (hg 1)).ne', Real.log_mul hb0.ne' hr0.ne',
      Real.log_mul (hg 0).ne' (hg 1).ne', lb]
    ring
  have E2 : L.La = Real.log L.sc.x + L.sc.L + Real.log D.host.rdE := by
    unfold SizeData₂.La Scale.a
    rw [Real.log_mul (mul_pos hx0 hb0).ne' hr0.ne', Real.log_mul hx0.ne' hb0.ne', lb]
  rw [E1, E2]
  have lx : 0 ≤ Real.log L.sc.x := Real.log_nonneg hx1.le
  have lr : 0 ≤ Real.log D.host.rdE := Real.log_nonneg hr
  have l2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have e1 : P5.CYL * L.sc.L ≤ P5.CYL * (Real.log L.sc.x + L.sc.L + Real.log D.host.rdE) :=
    mul_le_mul_of_nonneg_left (by linarith) hY.le
  have e2 : c * Real.log L.sc.x ≤ c * (Real.log L.sc.x + L.sc.L + Real.log D.host.rdE) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith
theorem constant_mul_Lp_le (P5 : ParameterChoice' D L) (hS : SizesAt L) (hx : 9 ≤ L.sc.x) (Ch C0 : ℝ) (hCh : 0 ≤ Ch)
    (hC0 : Ch * (3 + 2 * P5.CYL + (max L.Ct 5 + 3)) ≤ C0) :
    Ch * (ofRecord D L Del h0).Lp ≤ C0 * (ofRecord D L Del h0).La := by
  have h1 := Lp_le_La L Del h0 P5 hS hx
  have hLa : 0 ≤ (ofRecord D L Del h0).La := by
    rw [ofRecord_La]; exact (La_bounds hS.1 hS.2.2.1 hS.2.2.2.2.2.2.1).1
  calc Ch * (ofRecord D L Del h0).Lp ≤ Ch * ((3 + 2 * P5.CYL + (max L.Ct 5 + 3)) * (ofRecord D L Del h0).La) :=
        mul_le_mul_of_nonneg_left h1 hCh
    _ = (Ch * (3 + 2 * P5.CYL + (max L.Ct 5 + 3))) * (ofRecord D L Del h0).La := by ring
    _ ≤ C0 * (ofRecord D L Del h0).La := mul_le_mul_of_nonneg_right hC0 hLa
theorem nf_consts_rec (P5 : ParameterChoice' D L) (hS : SizesAt L) (hx : 9 ≤ L.sc.x) (Ch C0 ce : ℝ) (hCh : 0 ≤ Ch)
    (hC0 : max 1 (Ch * (3 + 2 * P5.CYL + (max L.Ct 5 + 3))) ≤ C0) (hce : C0 ≤ ce) :
    1 ≤ C0 ∧ C0 ≤ ce ∧ 0 ≤ Ch ∧ Ch ≤ C0 ∧ Ch * (ofRecord D L Del h0).Lp ≤ C0 * (ofRecord D L Del h0).La := by
  have h1 : 1 ≤ C0 := (le_max_left _ _).trans hC0
  have h2 : Ch * (3 + 2 * P5.CYL + (max L.Ct 5 + 3)) ≤ C0 := (le_max_right _ _).trans hC0
  have hY := P5.CYL_pos
  have hc : 1 ≤ 3 + 2 * P5.CYL + (max L.Ct 5 + 3) := by have := le_max_right L.Ct 5; linarith
  refine ⟨h1, hce, hCh, ?_, constant_mul_Lp_le L Del h0 P5 hS hx Ch C0 hCh h2⟩
  nlinarith
section Bound
variable {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl]
end Bound
section BoundBR
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {Nd : NumDatum} {eJz : A3.fam3.base3.J ≃ Fin Nd.R.m} {Nc : ℝ}
  {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
end BoundBR
section Sizes
end Sizes
section Q
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
end Q
section QAll
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
end QAll
end Formalism.L2.DIV.Arith4S
end
noncomputable section
namespace Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
theorem numFacts_rec (hS : SizesAt L) (hB : BigX L) (hDel : D.s.Del = (Del : ℚ)) (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ))
    (P5 : ParameterChoice' D L) (u : D.what₂.Word) (hx3 : 3 + |L.Cc| ≤ L.sc.x) (hx9 : 9 ≤ L.sc.x)
    (G : Type) [Group G] [Fintype G] (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (C0 ce Ch : ℝ) (hCh : 0 ≤ Ch)
    (hC0 : max 1 (Ch * (3 + 2 * P5.CYL + (max L.Ct 5 + 3))) ≤ C0) (hC1 : constantOneChoice L + 1 ≤ C0) (hce : C0 ≤ ce) :
    (ofRecord D L Del h0).NumFacts (letterOf D L Del h0 u) L.Nc (Real.log (Fintype.card G)) C0 ce Ch (swRec L) (constantOneChoice L) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := nf_consts_rec L Del h0 P5 hS hx9 Ch C0 ce hCh hC0 hce
  exact numFacts_rows L Del h0 hDel hh0 P5 u hx3 L.Nc (Real.log (Fintype.card G)) C0 ce Ch
    (nf_logrd L Del h0 hS hB) (nf_logx L Del h0 hB) (cloudConstant_nonneg L) (size_le_two_b L Del h0 hS hB) (nf_Om L Del h0 hS hB)
    (nf_lam L Del h0 G hS hB hc) (logCardGroup_nonneg G) (rank_sq_le_b L Del h0 hS hB) (cube_rank_sq_le_b L Del h0 hS hB) (nf_eta L Del h0 hS hh0)
    (nf_kN L Del h0 hS hB) (nf_kS L Del h0 hS hDel) (nf_blkW L Del h0 hS hh0) (nf_Nw L Del h0 hS hB) (nf_bN L Del h0 hS hB)
    (nf_mkb L Del h0 hS hB) c1 c2 c3 c4 c5 hC1
end Formalism.L2.DIV.Arith4S
end
noncomputable section
namespace Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
end Formalism.L2.DIV.Arith4S
end


