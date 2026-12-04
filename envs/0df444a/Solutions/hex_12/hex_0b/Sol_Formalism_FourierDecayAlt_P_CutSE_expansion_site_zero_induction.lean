-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.expansion_site_zero_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:49:51.420674+00:00
-- url     : https://prove2.me/submissions/2e83c83d-b90e-4bc7-a999-3e92198b3642

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
import Theorems.hex_39.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutSE_isOpen_ne_zero_complex
import Theorems.hex_cb.hex_63.Thm_Formalism_FourierDecayAlt_P_CutSE_SmoothOn_diffAt
import Theorems.hex_0c.hex_db.Thm_Formalism_FourierDecayAlt_P_CutSE_SmoothOn_wd
import Theorems.hex_ed.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutSE_wirt_congr
import Theorems.hex_af.hex_74.Thm_Formalism_FourierDecayAlt_P_CutSE_wirt_add
import Theorems.hex_94.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutSE_wirt_const_mul
import Theorems.hex_63.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutSE_diff_listSum
import Theorems.hex_f9.hex_17.Thm_Formalism_FourierDecayAlt_P_CutSE_wirt_listSum
import Theorems.hex_b5.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutSE_isNum_one
import Theorems.hex_67.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutSE_isNum_eU
import Theorems.hex_ce.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutSE_isNum_mul
import Theorems.hex_1e.hex_ba.Thm_Formalism_FourierDecayAlt_P_CutSE_act_num_mem
import Theorems.hex_5c.hex_6c.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_act_one__a0a5a19cd4e8
import Theorems.hex_89.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutSE_sum_fin_list
import Theorems.hex_9d.hex_87.Thm_Formalism_FourierDecayAlt_P_CutSE_comm_eU_bT
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_81.hex_5b.Thm_Formalism_FourierDecayAlt_P5_HerA_good_of_adm
import Theorems.hex_48.hex_3a.Thm_Formalism_FourierDecayAlt_P5_act_mul
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_5f.hex_af.Thm_Formalism_FourierDecayAlt_P_GramProductIdentities_act_mul
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_71.hex_96.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_step1
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_congr
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_1b.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_mul
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_ac.hex_f7.Thm_Formalism_FourierDecayAlt_P_NFRO_wirt_add
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_15.hex_f7.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_step1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_51.hex_f9.Thm_Formalism_FourierDecayAlt_P_RealWeightedForms_good_of_adm
import Theorems.hex_d6.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x2_coe_phi
import Theorems.hex_05.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding
import Theorems.hex_a1.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding_mul
import Theorems.hex_0c.hex_25.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_map
import Theorems.hex_a7.hex_ba.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_mul_levi_embedding
import Theorems.hex_f4.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding
import Theorems.hex_cf.hex_3f.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding_mul
import Theorems.hex_57.hex_92.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_map
import Theorems.hex_69.hex_5c.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_mul_levi_embedding
import Theorems.hex_ce.hex_ff.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding
import Theorems.hex_16.hex_fb.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding_mul
import Theorems.hex_35.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_map
import Theorems.hex_88.hex_3e.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_mul_levi_embedding
import Theorems.hex_32.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding
import Theorems.hex_25.hex_9d.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding_mul
import Theorems.hex_14.hex_77.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_map
import Theorems.hex_1f.hex_f2.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_mul_levi_embedding
import Theorems.hex_fa.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding_mul
import Theorems.hex_b9.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_map
import Theorems.hex_c1.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_mul_levi_embedding
import Theorems.hex_59.hex_24.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding
import Theorems.hex_b4.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_map
import Theorems.hex_26.hex_71.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_mul_levi_embedding
import Theorems.hex_7a.hex_5d.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding_mul
import Theorems.hex_75.hex_e4.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_map
import Theorems.hex_f7.hex_12.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_mul_levi_embedding
import Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding
import Theorems.hex_f4.hex_80.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding_mul
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_map
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_mul_levi_embedding
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding
import Theorems.hex_f4.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding_mul
import Theorems.hex_0f.hex_d6.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_map
import Theorems.hex_93.hex_2c.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_mul_levi_embedding
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_b5.hex_ef.Thm_Formalism_FourierDecayAlt_P_Topx1_act_mul
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x2.coe_phi
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos



set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : ExpansionByLetterInduction := by
  intro hS hO hB
  intro Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' w hw l hl x y hx hy c hc
  set Cl := ClsE S P z z' π π' X L st l0 D l with hCl
  set σ := site L l with hσ
  have hsm : ∀ u v : Ix S → RadSp P.k P.r z z' π π', (∀ b, u b ∈ Cl) → (∀ b, v b ∈ Cl) →
      SmoothOn (Dens μ l u v c) :=
    fun u v hu hv => (hS Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl u v hu hv c hc).1
  have hBl := hB Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl
  have hbT : ∀ (w' : List (Letter ℂ S)) (u : Ix S → RadSp P.k P.r z z' π π'), (∀ b, u b ∈ Cl) →
      ∀ b, act (bT σ w') u b ∈ Cl := by
    intro w'
    induction w' with
    | nil => intro u hu b; rw [show bT σ ([] : List (Letter ℂ S)) = 1 from rfl, act_one']; exact hu b
    | cons le w' ih =>
      intro u hu b
      rw [show bT σ (le :: w') = vlet σ le * bT σ w' from rfl, act_mul]
      exact (hBl _ (ih u hu)).1 le b
  have hibT : ∀ (w' : List (Letter ℂ S)) (u : Ix S → RadSp P.k P.r z z' π π'), (∀ b, u b ∈ Cl) →
      ∀ b, act (ibT σ w') u b ∈ Cl := by
    intro w'
    induction w' with
    | nil => intro u hu b; rw [show ibT σ ([] : List (Letter ℂ S)) = 1 from rfl, act_one']; exact hu b
    | cons le w' ih =>
      intro u hu b
      rw [show ibT σ (le :: w') = ivlet σ le * ibT σ w' from rfl, act_mul]
      exact (hBl _ (ih u hu)).2.1 le b
  have gen : ∀ w' : List (Letter ℂ S), (w'.map Letter.intersection_update_fsHerm_neg_one).Nodup → (∀ le ∈ w', le.pt.im = 0) →
      ∀ u v : Ix S → RadSp P.k P.r z z' π π', (∀ b, u b ∈ Cl) → (∀ b, v b ∈ Cl) →
      ∃ rest : List (ℂ × List Bool × SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π'))),
        (∀ τ ∈ rest, τ.2.1 ≠ [] ∧ τ.2.1.length ≤ w'.length ∧ IsNum τ.2.2) ∧
        ∀ t, t ≠ 0 → Dens μ l (act (ibT σ w') u) (act (bT σ w') v) c t =
          Dens μ l u v c t + (rest.map fun τ => τ.1 * WD τ.2.1 (Dens μ l u (act τ.2.2 v) c) t).sum := by
    intro w'
    induction w' with
    | nil =>
      intro _ _ u v _ _
      refine ⟨[], by simp, fun t _ => ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      rw [show ibT σ ([] : List (Letter ℂ S)) = 1 from rfl, show bT σ ([] : List (Letter ℂ S)) = 1 from rfl,
        act_one', act_one']
    | cons le w' ih =>
      intro hnd hre u v hu hv
      have hnd' : le.intersection_update_fsHerm_neg_one ∉ w'.map Letter.intersection_update_fsHerm_neg_one ∧ (w'.map Letter.intersection_update_fsHerm_neg_one).Nodup := by
        simpa using hnd
      obtain ⟨e, bb, i, j, hOL⟩ :=
        hO Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' l hl le (hre le List.mem_cons_self)
      have hre' : ∀ le' ∈ w', le'.pt.im = 0 := fun le' h => hre le' (List.mem_cons_of_mem _ h)
      have hev : ∀ b, act (eU le.intersection_update_fsHerm_neg_one i j) v b ∈ Cl := (hBl v hv).2.2 le.intersection_update_fsHerm_neg_one i j
      obtain ⟨rest1, hr1, h1⟩ := ih hnd'.2 hre' u v hu hv
      obtain ⟨rest2, hr2, h2⟩ := ih hnd'.2 hre' u (act (eU le.intersection_update_fsHerm_neg_one i j) v) hu hev
      refine ⟨rest1 ++ (e, [bb], eU le.intersection_update_fsHerm_neg_one i j) ::
        rest2.map (fun τ => (e * τ.1, bb :: τ.2.1, τ.2.2 * eU le.intersection_update_fsHerm_neg_one i j)), ?_, ?_⟩
      · intro τ hτ
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hτ
        rcases hτ with hτ | hτ | ⟨τ', hτ', rfl⟩
        · obtain ⟨a1, a2, a3⟩ := hr1 τ hτ
          exact ⟨a1, by simp only [List.length_cons]; omega, a3⟩
        · subst hτ
          exact ⟨by simp, by simp, isNum_eU _ _ _⟩
        · obtain ⟨a1, a2, a3⟩ := hr2 τ' hτ'
          exact ⟨by simp, by simp only [List.length_cons]; omega, isNum_mul a3 (isNum_eU _ _ _)⟩
      · intro t ht
        have hU' : ∀ b, act (ibT σ w') u b ∈ Cl := hibT w' u hu
        have hV' : ∀ b, act (bT σ w') v b ∈ Cl := hbT w' v hv
        have step1 : Dens μ l (act (ibT σ (le :: w')) u) (act (bT σ (le :: w')) v) c t =
            Dens μ l (act (ivlet σ le) (act (ibT σ w') u)) (act (vlet σ le) (act (bT σ w') v)) c t := by
          rw [show ibT σ (le :: w') = ivlet σ le * ibT σ w' from rfl,
            show bT σ (le :: w') = vlet σ le * bT σ w' from rfl, act_mul, act_mul]
        have hcomm : act (eU le.intersection_update_fsHerm_neg_one i j) (act (bT σ w') v) = act (bT σ w') (act (eU le.intersection_update_fsHerm_neg_one i j) v) := by
          rw [← act_mul, ← act_mul, (comm_eU_bT σ i j w' hnd'.1).eq]
        have hevt : Dens μ l (act (ibT σ w') u) (act (eU le.intersection_update_fsHerm_neg_one i j) (act (bT σ w') v)) c =ᶠ[𝓝 t]
            (fun s => Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one i j) v) c s + (rest2.map fun τ =>
              τ.1 * WD τ.2.1 (Dens μ l u (act τ.2.2 (act (eU le.intersection_update_fsHerm_neg_one i j) v)) c) s).sum) := by
          filter_upwards [isOpen_ne_zero_complex.mem_nhds ht] with s hs
          rw [hcomm]
          exact h2 s hs
        have hd0 : DifferentiableAt ℝ (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one i j) v) c) t := (hsm u _ hu hev).diffAt ht
        have hdτ : ∀ τ ∈ rest2, DifferentiableAt ℝ
            (fun s => τ.1 * WD τ.2.1 (Dens μ l u (act τ.2.2 (act (eU le.intersection_update_fsHerm_neg_one i j) v)) c) s) t := by
          intro τ hτ
          exact (((hsm u _ hu (act_num_mem Cl (hr2 τ hτ).2.2 hev)).wd τ.2.1).diffAt ht).const_mul τ.1
        have hterm : ∀ τ ∈ rest2,
            CutSE.wirt bb (fun s => τ.1 * WD τ.2.1 (Dens μ l u (act τ.2.2 (act (eU le.intersection_update_fsHerm_neg_one i j) v)) c) s) t =
              τ.1 * WD (bb :: τ.2.1) (Dens μ l u (act (τ.2.2 * eU le.intersection_update_fsHerm_neg_one i j) v) c) t := by
          intro τ hτ
          rw [wirt_const_mul bb τ.1 (((hsm u _ hu (act_num_mem Cl (hr2 τ hτ).2.2 hev)).wd τ.2.1).diffAt ht), act_mul]
          rfl
        rw [step1, hOL _ _ hU' hV' c hc t ht, h1 t ht, wirt_congr bb hevt,
          wirt_add bb hd0 (diff_listSum rest2 _ hdτ), wirt_listSum bb rest2 _ hdτ, List.map_congr_left hterm]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        rw [mul_add, ← List.sum_map_mul_left]
        have hW1 : WD [bb] (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one i j) v) c) t =
            CutSE.wirt bb (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one i j) v) c) t := rfl
        rw [hW1]
        simp only [mul_assoc]
        ring
  have hnd : (w.map Letter.intersection_update_fsHerm_neg_one).Nodup := (good_of_adm st w hw.1).1
  have hre : ∀ le ∈ w, le.pt.im = 0 := fun le h => (hw.2.1 le h).1
  have hl0 : l.castSucc = (0 : Fin (P.r + 1)) := Fin.ext (by simp [hl])
  have hbase : ∀ Φ ∈ base0 S P z z' π π' L st l0 D, Φ ∈ Cl := fun Φ h =>
    Submodule.subset_span ⟨[], Φ, h, by simp⟩
  have hX : ∀ b, act (RRi L st l.castSucc w) x b ∈ Cl := by
    intro b
    apply hbase
    simp only [act]
    refine Submodule.sum_mem _ fun b' _ => ?_
    apply Submodule.mem_sup_right
    refine Submodule.subset_span ⟨w, hw, b, b', x b', ?_, ?_⟩
    · have := hx b'
      rw [hl0] at this
      exact this
    · rw [hl0]
  have hy' : ∀ b, y b ∈ Cl := fun b => hbase _ (Submodule.mem_sup_left (by have := hy b; rw [hl0] at this; exact this))
  obtain ⟨rest, hr, hE⟩ := gen w hnd hre _ y hX hy'
  generalize hterms : (((1 : ℂ), ([] : List Bool), (1 : SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π')))) :: rest :
    List (ℂ × List Bool × SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π')))) = terms
  have key : ∀ τ ∈ terms, τ.2.1.length ≤ w.length ∧ IsNum τ.2.2 := by
    rw [← hterms]
    intro τ hτ
    rcases List.mem_cons.mp hτ with h | h
    · rw [h]; exact ⟨by simp, isNum_one⟩
    · exact ⟨(hr _ h).2.1, (hr _ h).2.2⟩
  have hmem : ∀ i : Fin terms.length, (terms.get i).2.1.length ≤ w.length ∧ IsNum (terms.get i).2.2 :=
    fun i => key _ (List.get_mem terms i)
  refine ⟨terms.length, fun i => (terms.get i).1, fun i => (terms.get i).2.1, fun i => act (terms.get i).2.2 y,
    fun i => (hmem i).1, fun i b => act_num_mem _ (hmem i).2 hy b, fun t ht => ?_, ?_⟩
  · rw [sum_fin_list terms (fun τ => τ.1 * WD τ.2.1 (Dens μ l (act (RRi L st l.castSucc w) x) (act τ.2.2 y) c) t)]
    show Dens μ l (act (ibT σ w) (act (RRi L st l.castSucc w) x)) (act (bT σ w) y) c t = _
    rw [hE t ht, ← hterms, List.map_cons, List.sum_cons, act_one']
    simp only [one_mul]
    rfl
  · rw [sum_fin_list terms (fun τ => τ.1 * (if τ.2.1 = [] then form μ l.castSucc (act (RRi L st l.castSucc w) x)
      (act τ.2.2 y) c else 0))]
    rw [← hterms, List.map_cons, List.sum_cons, act_one']
    have h0 : (rest.map fun τ => τ.1 * (if τ.2.1 = [] then form μ l.castSucc (act (RRi L st l.castSucc w) x)
        (act τ.2.2 y) c else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro q hq
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hq
      rw [if_neg (hr τ hτ).1, mul_zero]
    rw [h0, add_zero, if_pos rfl, one_mul]
    rfl
end Formalism.FourierDecayAlt.P.CutSE
