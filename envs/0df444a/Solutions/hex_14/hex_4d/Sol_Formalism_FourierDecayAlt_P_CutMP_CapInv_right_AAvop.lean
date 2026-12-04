-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapInv.right_AAvop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:50:58.08758+00:00
-- url     : https://prove2.me/submissions/f8a63467-541b-4660-bdb8-a5916f6fac1b

import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
import Theorems.hex_6b.hex_89.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_groupingM
import Theorems.hex_1a.hex_ae.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_qm_ev
import Theorems.hex_9a.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_qmc_ev
import Theorems.hex_e1.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutMP_CapInv_qm_right
import Theorems.hex_00.hex_df.Thm_AAInvW_cauchyBinet
import Theorems.hex_6d.hex_09.Thm_AAInvW_collapse
import Theorems.hex_3b.hex_f2.Thm_AAInvW_det_transpose_apply
import Theorems.hex_b2.hex_8e.Thm_AAInvW_esI_inj
import Theorems.hex_11.hex_13.Thm_AAInvW_inv_mul_apply
import Theorems.hex_90.hex_cb.Thm_AAInvW_keyS_inj
import Theorems.hex_e2.hex_cc.Thm_AAInvW_not_inj
import Theorems.hex_d6.hex_35.Thm_AAInvW_q_expansion
import Theorems.hex_48.hex_cf.Thm_AAInvW_subset_row_star
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_d2.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Sset_sub
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_f0.hex_4a.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_unit
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_8b.hex_fd.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HA
import Theorems.hex_ff.hex_ac.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HC
import Theorems.hex_ba.hex_41.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HGl
import Theorems.hex_00.hex_a8.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HL
import Theorems.hex_b0.hex_5a.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HS
import Theorems.hex_53.hex_72.Thm_Formalism_FourierDecayAlt_P_JFxE_ev_fsum
import Theorems.hex_84.hex_1e.Thm_Formalism_FourierDecayAlt_P_JFxE_ev_intCast_mul
import Theorems.hex_17.hex_7f.Thm_Formalism_FourierDecayAlt_P_JFxE_ev_smul
import Theorems.hex_a4.hex_3a.Thm_Formalism_FourierDecayAlt_P_JFxE_sk_zero
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_8e.hex_7c.Thm_Formalism_FourierDecayAlt_P_Qx4_esI_inj
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_6d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx7_esI_inj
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
import Theorems.hex_fc.hex_82.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_keyS_inj
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_e0.hex_a8.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_esI_inj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_16.hex_cd.Thm_Formalism_REAL_quantumMinorRowSkew_holds
import Theorems.hex_d3.hex_9e.Thm_Formalism_REAL_quantumMinor_eq_zero_of_row_eq
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_96.hex_d6.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_esI_inj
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
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapInv
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB Formalism.FourierDecayAlt.P.JFxE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.CapInv
theorem _root_.solution {z' : Fin (2 * r + k + 1) → ℂ} (f : Mat k r → E) (hf : CkOn ((r : ℕ) : ℕ∞) (GV k r) f)
    {s' : Mat k r} (hs' : s' ∈ Sset k r z') (ell : ℂ) {g : Mat k r} (hg : g ∈ GV k r) :
    C3.AAvop k r r le_rfl ell (fun x => f (x * s')) g = C3.AAvop k r r le_rfl ell f (g * s') := by
  classical
  have hs'G : s' ∈ GV k r := Sset_sub hs'
  have hgs : g * s' ∈ GV k r := gv_mul hg hs'G
  have hQP : s' * s'⁻¹ = 1 := Matrix.mul_nonsing_inv _ (gv_unit hs'G)
  set v : ℂ := ell + (r : ℂ) - 1 with hv
  set H : (Fin r → Fin (2 * r + k + 1)) → E :=
    fun c => ev (Q.EH k r) (qminor (Lf k r E) c (C3.sR k r r le_rfl) v) f (g * s') with hHdef
  have hLHS : ∀ B : Fin r → Fin (2 * r + k + 1),
      qminorOp (EabH (Hpk k r)) B (C3.sR k r r le_rfl) v (fun x => f (x * s')) g =
        ∑ c : Fin r → Fin (2 * r + k + 1), (∏ j, (s'⁻¹ : Mat k r) (c j) (B j)) • H c := by
    intro B
    rw [show qminorOp (EabH (Hpk k r)) B (C3.sR k r r le_rfl) v (fun x => f (x * s')) g =
      qminorOp (Q.EH k r) B (C3.sR k r r le_rfl) v (fun x => f (x * s')) g from rfl,
      qm_right hs'G f hf B (C3.sR k r r le_rfl) v g hg, qmc_ev hs'G f hf B (C3.sR k r r le_rfl) v (g * s') hgs,
      show qminor (Ead (Lf k r E) s'⁻¹ s') B (C3.sR k r r le_rfl) v =
        qminor (fun i j => ∑ c, ∑ d, ((s'⁻¹ : Mat k r) c i * s' j d) • Lf k r E c d) B (C3.sR k r r le_rfl) v from rfl,
      AAInvW.q_expansion _ _ r (Lf k r E) s'⁻¹ s' B (C3.sR k r r le_rfl) v hQP, ev_fsum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ev_fsum]
    simp only [ev_smul, mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    exact AAInvW.collapse le_rfl (esI k r) (AAInvW.esI_inj k r) (fun i j => s' j i)
      (AAInvW.subset_row_star k r z' s' hs')
      (fun d => ev (Q.EH k r) (qminor (Lf k r E) c d v) f (g * s'))
      (fun d hd => sk_zero (Q.EH k r) EH_HC EH_HL EH_HA EH_HS EH_HGl c d v f hf hd (g * s') hgs)
  have hRHS : ∀ C : Fin r → Fin (2 * r + k + 1),
      qminorOp (EabH (Hpk k r)) C (C3.sR k r r le_rfl) v f (g * s') = H C :=
    fun C => qm_ev f hf C (C3.sR k r r le_rfl) v (g * s') hgs
  have hskew : ∀ (c : Fin r → Fin (2 * r + k + 1)) (τ : Equiv.Perm (Fin r)),
      H (c ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • H c := by
    intro c τ
    show ev (Q.EH k r) (qminor (Lf k r E) (c ∘ τ) (C3.sR k r r le_rfl) v) f (g * s') = _
    rw [quantumMinorRowSkew_holds _ _ r (Lf k r E) c (C3.sR k r r le_rfl) τ v, ev_intCast_mul]
  have hzero : ∀ c : Fin r → Fin (2 * r + k + 1), ¬ Function.Injective c → H c = 0 := by
    intro c hc
    obtain ⟨p, q, hpq, h⟩ := AAInvW.not_inj hc
    show ev (Q.EH k r) (qminor (Lf k r E) c (C3.sR k r r le_rfl) v) f (g * s') = 0
    rw [quantumMinor_eq_zero_of_row_eq quantumMinorRowSkew_holds (Lf k r E) c (C3.sR k r r le_rfl) v p q hpq h]
    rfl
  unfold C3.AAvop
  rw [← hv]
  simp only [hLHS, hRHS]
  have h1 : ∀ B : Fin r → Fin (2 * r + k + 1),
      (if StrictMono (fun l => C3.keyS k r (B l)) then (Matrix.of fun a l : Fin r =>
          (g⁻¹ *ᵥ bvec (eI k r (Fin.castLE le_rfl a))) (B l)).det •
        ∑ c : Fin r → Fin (2 * r + k + 1), (∏ j, (s'⁻¹ : Mat k r) (c j) (B j)) • H c else 0) =
      ∑ c : Fin r → Fin (2 * r + k + 1), (if StrictMono (fun l => C3.keyS k r (B l)) then
        (Matrix.of fun a l : Fin r => (g⁻¹ *ᵥ bvec (eI k r (Fin.castLE le_rfl a))) (B l)).det *
          ∏ j, (s'⁻¹ : Mat k r) (c j) (B j) else 0) • H c := by
    intro B
    split_ifs
    · rw [Finset.smul_sum]; simp only [smul_smul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [groupingM (C3.keyS k r) (AAInvW.keyS_inj k r) H hskew hzero]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  split_ifs with hC
  · congr 1
    simp only [AAInvW.inv_mul_apply]
    have hM : (Matrix.of fun a l : Fin r => ∑ d, (s'⁻¹ : Mat k r) (C l) d *
          (g⁻¹ *ᵥ bvec (eI k r (Fin.castLE le_rfl a))) d) =
        (Matrix.of fun a d => (g⁻¹ *ᵥ bvec (eI k r (Fin.castLE le_rfl a))) d) *
          (Matrix.of fun d l => (s'⁻¹ : Mat k r) (C l) d) := by
      ext a l; simp [Matrix.mul_apply, mul_comm]
    rw [hM, AAInvW.cauchyBinet (C3.keyS k r) (AAInvW.keyS_inj k r)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    split_ifs with hB
    · simp only [Matrix.of_apply]
      rw [AAInvW.det_transpose_apply (Matrix.of fun i l => (s'⁻¹ : Mat k r) (C l) (B i)), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [Matrix.of_apply, Function.comp_apply]
      ring
    · simp
  · rfl
end Formalism.FourierDecayAlt.P.CutMP.CapInv
