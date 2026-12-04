-- Prove2me | solution 1 for GlobalTheory.LatticeGerm.top_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:46:07.217512+00:00
-- url     : https://prove2.me/submissions/956f75b3-0c93-4761-bbcf-fe8f99fe0729

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
import Theorems.hex_77.hex_67.Thm_GlobalTheory_LatticeGerm_root_ne_zero
import Theorems.hex_b3.hex_f9.Thm_GlobalTheory_LatticeGerm_conj_psi_cStd
import Theorems.hex_51.hex_b7.Thm_GlobalTheory_LatticeGerm_sqrt_nPt_long
import Theorems.hex_cf.hex_d3.Thm_GlobalTheory_LatticeGerm_germ_core_std
import Theorems.hex_22.hex_75.Thm_GlobalTheory_LatticeGerm_sqrt_nPt_pair_top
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
import Theorems.hex_ed.hex_1a.Thm_Formalism_FourierDecayAlt_P_DiagonalPointSigmaFinite_root_ne_zero
import Theorems.hex_99.hex_a8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_card_UT
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_74.hex_d6.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_mem_rootSet4
import Theorems.hex_e9.hex_cd.Thm_Formalism_FourierDecayAlt_P_G1_card_UT
import Theorems.hex_f3.hex_68.Thm_Formalism_FourierDecayAlt_P_G5_card_UT
import Theorems.hex_34.hex_33.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_ptG_Px
import Theorems.hex_07.hex_ea.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_qU_eq
import Theorems.hex_3b.hex_a3.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_qU_pos
import Theorems.hex_57.hex_61.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_rho_bound
import Theorems.hex_84.hex_c7.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_vec_om
import Theorems.hex_3e.hex_fc.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_wPt_Px
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_e8.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBL_wPt_big
import Theorems.hex_05.hex_3f.Thm_Formalism_FourierDecayAlt_P_PBO_vecV_zero_small
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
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
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_93.hex_0b.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_card_UT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_5d.hex_72.Thm_Formalism_FourierDecayAlt_P_Ux6_card_UT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_04.hex_c1.Thm_Formalism_FourierDecayAlt_P_phi_zero_hermitian_curvature
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.LatticeGerm
theorem _root_.solution (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (w : List C.Letter) {F' : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF' : KB.CptCoef p.T.base F') (m : ℕ) (H : C.LPt) (hH : ∀ q ∈ H, 1 ≤ q.1 ∧ q.2 ≠ 0)
    (hn : D.ptSize H + (m + 1 + 1) = P.r + 1) (K : Set ℂ) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) :
    ∃ C : ℝ, ∀ x : ℂ, x ≠ 0 → ∀ D ∈ K,
      ‖∑ j ∈ Finset.insertNone (G.rootSet (m + 2) ((-1) ^ (m + 2 + 1) * D)),
        (conj (co (m + 2) x j) * (omTop p nn w (FormNormSumIdentities.PPt (m + 2) H x D j) : ℂ)) •
          p.V F' (FormNormSumIdentities.PPt (m + 2) H x D j)‖ ≤ C * ‖x‖⁻¹ := by
  obtain ⟨j, hj⟩ : ∃ j, P.k = j + 1 := ⟨P.k - 1, by have := p.hl.2.2; omega⟩
  set TT := TBB.TTp p with hTTdef
  set N := w.length with hN
  have hTT : 0 < TT := mul_pos p.T.base.T_pos p.T.base.T'_pos
  obtain ⟨ε0, hε0, hsupp⟩ := hF'.2.2
  obtain ⟨Φ0, hs0, hc0, hdet0, hV0⟩ := phi_zero_hermitian_curvature _ _ P p F' hF'
  obtain ⟨σh, dh, Ψ0, hdh, hΨ0, hOB, hOL⟩ := GermRateSplit.vec_om (p.V F') Φ0 ⟨hs0, hc0, hdet0⟩ hV0 H hH m hn
  obtain ⟨MK, hMK⟩ := hK.isBounded.exists_norm_le
  obtain ⟨mK, hmK, hmK'⟩ : ∃ mK : ℝ, 0 < mK ∧ ∀ y ∈ K, mK ≤ ‖y‖ := by
    have ho : (Kᶜ : Set ℂ) ∈ 𝓝 (0 : ℂ) := hK.isClosed.isOpen_compl.mem_nhds hK0
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ho
    refine ⟨r, hr, fun y hy => ?_⟩
    by_contra hlt
    exact hball (by simpa [dist_zero_right] using not_le.1 hlt) hy
  set dH0 := Complex.normSq (D.ptMatN H (D.ptSize H)).det with hdH0
  set δ : ℝ := ε0 / (max dH0 1 * ‖(1 : ℂ)‖ ^ (2 * (m + 1)) * (max MK 1) ^ 2) with hδ
  set ρ : ℂ → ℂ → ℝ := fun x y => √((Complex.normSq (x ^ (m + 1) * y) - TT) ^ j) / ‖x ^ (m + 1) * y‖ ^ j *
      √(Top.wPt TT P.r (H ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * y)]) ^ N) with hρdef
  set Ψ := U.PhiTop (p := D.ptSize H) (s := m + 1 + 1) U.betaU σh dh Ψ0 with hΨ
  have hρ : ∀ x y : ℂ, x ≠ 0 → y ∈ K → G.OmBlock U.betaU (m + 1) Ψ x⁻¹ (x ^ (m + 1) * y) ≠ 0 →
      |ρ x y| ≤ √((δ⁻¹) ^ N) ∧
        |ρ x y - 1| ≤ ((j : ℝ) + N * (δ⁻¹) ^ N) * (TT / mK ^ 2) * ‖x‖⁻¹ ^ (2 * (m + 1)) := by
    intro x y hx hy hOm
    have hy0 : y ≠ 0 := fun h0 => hK0 (h0 ▸ hy)
    have hc0 : x ^ (m + 1) * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hy0
    have ht0 : x⁻¹ ≠ 0 := inv_ne_zero hx
    have hV : p.V F' (H ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * y)]) ≠ 0 := by
      rw [hOB _ _ ht0 hc0]
      refine smul_ne_zero ?_ hOm
      exact Complex.ofReal_ne_zero.2 (inv_ne_zero (pow_ne_zero _ GermRateSplit.qU_pos.ne'))
    have hGe : ε0 ≤ D.ptG TT P.r (H ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * y)]) := by
      by_contra hlt
      exact hV (PBO.vecV_zero_small p.T.base p.ν' p.m₀ hsupp _ (not_le.1 hlt))
    have hr : D.ptSize H + (m + 1) + 1 = P.r + 1 := by omega
    have hptG := GermRateSplit.ptG_Px TT H (m + 1) (by omega) P.r hr x⁻¹ (x ^ (m + 1) * y)
    have hwPt := GermRateSplit.wPt_Px TT H (m + 1) (by omega) P.r hr x⁻¹ (x ^ (m + 1) * y) (lt_of_lt_of_le hε0 hGe).ne'
    have hnc : Complex.normSq (x ^ (m + 1) * y) = ‖x‖ ^ (2 * (m + 1)) * ‖y‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (m + 1) 2]
    have hA : ε0 ≤ dH0 * ‖1 * x⁻¹‖ ^ (2 * (m + 1)) * (Complex.normSq (x ^ (m + 1) * y) - TT) := by
      rw [hptG] at hGe; rw [one_mul]; exact hGe
    simp only [hρdef]
    rw [hwPt]
    exact GermRateSplit.rho_bound TT ε0 dH0 MK mK hTT hε0 (Complex.normSq_nonneg _) hmK j N m 1 x y
      (x ^ (m + 1) * y) one_ne_zero hx hy0 hc0 (hMK y hy) (hmK' y hy) hnc hA
  obtain ⟨Cg, hCg⟩ := germ_core_std m (D.ptSize H) σh dh hdh Ψ0 hΨ0 K hK hK0 ρ _ _ hρ
  set qL : ℝ := GermRateSplit.qU ^ Fintype.card (G.UT (m + 1 + 1)) with hqL
  have hqL0 : 0 < qL := pow_pos GermRateSplit.qU_pos _
  have hqB : GermRateSplit.qU ^ ((m + 1) + (Fintype.card (G.UT (m + 1)) + (m + 1))) = Real.pi⁻¹ ^ (m + 1) * qL := by
    have hcard : Fintype.card (G.UT (m + 1 + 1)) = Fintype.card (G.UT (m + 1)) + (m + 1) := by
      rw [StandardCharacterExists.card_UT, StandardCharacterExists.card_UT, Finset.sum_range_succ]
    rw [hqL, hcard, pow_add, GermRateSplit.qU_eq]
  set Kh : ℝ := √(nHead P.k P.r H) / √(TBB.normC nn w) * (Real.pi ^ (m + 1) * qL⁻¹) with hKh
  refine ⟨|Kh| * (max MK 0) ^ j * Cg, fun x hx y hy => ?_⟩
  have hy0 : y ≠ 0 := fun h0 => hK0 (h0 ▸ hy)
  have hc0 : x ^ (m + 1) * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hy0
  have ht0 : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hnone : (conj (co (m + 2) x none) * (omTop p nn w (FormNormSumIdentities.PPt (m + 2) H x y none) : ℂ)) •
      p.V F' (FormNormSumIdentities.PPt (m + 2) H x y none) =
      ((Kh * ‖y‖ ^ j : ℝ) : ℂ) • (((‖x⁻¹‖ ^ ((m + 1) ^ 2) * ρ x y : ℝ) : ℂ) •
          G.OmBlock U.betaU (m + 1) Ψ x⁻¹ (x ^ (m + 1) * y)) := by
    show (conj (((‖x‖ ^ (m + 1) : ℝ) : ℂ)) * (omTop p nn w (H ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * y)]) : ℂ)) •
      p.V F' (H ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * y)]) = _
    rw [hOB _ _ ht0 hc0, Complex.conj_ofReal, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 2
    unfold omTop lam
    rw [← hTTdef, ← hN, sqrt_nPt_pair_top P.k P.r TT H m j _ _ (by omega) hj, hqB, hKh]
    simp only [hρdef]
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
    have hpi := Real.pi_ne_zero
    simp only [norm_mul, norm_pow, norm_inv, inv_pow, mul_pow, ← pow_mul]
    field_simp
    ring
  have hLong : ∀ z : ℂ, z ≠ 0 →
      ((√(Top.wPt TT P.r (H ++ [(m + 2, z)]) ^ N) : ℝ) : ℂ) • G.OmLong U.betaU (m + 1) Ψ z =
        G.OmLong U.betaU (m + 1) Ψ z := by
    intro z hz
    have hOL2 : p.V F' (H ++ [(m + 2, z)]) = ((qL⁻¹ : ℝ) : ℂ) • G.OmLong U.betaU (m + 1) Ψ z := hOL _ hz
    by_cases hG : 0 < D.ptG TT P.r (H ++ [(m + 2, z)])
    · rw [PBL.wPt_big TT H (m + 2) z P.r (by omega) (by omega) hG, one_pow,
        Real.sqrt_one, Complex.ofReal_one, one_smul]
    · have h0 : p.V F' (H ++ [(m + 2, z)]) = 0 := by
        unfold KB.Pl.V D.vecV
        rw [dif_neg]
        rintro ⟨-, hpos⟩
        exact hG hpos
      rw [hOL2] at h0
      have hq : ((qL⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hqL0.ne')
      rw [(smul_eq_zero.1 h0).resolve_left hq, smul_zero]
  have hsome : ∀ z ∈ G.rootSet (m + 2) ((-1) ^ (m + 2 + 1) * y),
      (conj (co (m + 2) x (some z)) * (omTop p nn w (FormNormSumIdentities.PPt (m + 2) H x y (some z)) : ℂ)) •
        p.V F' (FormNormSumIdentities.PPt (m + 2) H x y (some z)) =
      -(((Kh * ‖y‖ ^ j : ℝ) : ℂ) • (((m : ℂ) + 2)⁻¹ •
        ((((‖z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * G.psi U.betaU (((m : ℂ) + 2) * z * x)) •
          G.OmLong U.betaU (m + 1) Ψ z))) := by
    intro z hz
    have hz0 : z ≠ 0 := root_ne_zero (by omega) hy0 hz
    have hzs : ‖y‖ = ‖z‖ ^ (m + 2) := by
      rw [← norm_pow, (FormNormSumIdentities.mem_rootSet4 (by omega)).1 hz]; simp
    have hOL2 : p.V F' (H ++ [(m + 2, z)]) = ((qL⁻¹ : ℝ) : ℂ) • G.OmLong U.betaU (m + 1) Ψ z := hOL _ hz0
    simp only [co, FormNormSumIdentities.PPt, omTop]
    rw [← hTTdef, ← hN, hOL2, smul_smul, Complex.ofReal_mul (lam p nn w (H ++ [(m + 2, z)])),
      show ∀ a b c d : ℂ, a * (b * c) * d = (a * b * d) * c from fun a b c d => by ring, ← smul_smul,
      hLong z hz0, smul_smul, smul_smul, ← neg_smul]
    congr 1
    unfold lam
    rw [map_neg, map_mul, Complex.conj_ofReal, conj_psi_cStd,
      sqrt_nPt_long P.k P.r _ H m (j + m + 1) z (by omega) (by
        rw [show D.ptSize H + (m + 2) = P.r + 1 by omega]; unfold C.Mlev; rw [hj]; push_cast; ring),
      show m + 2 - 1 = m + 1 from rfl, hzs, hKh]
    have hzn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz0
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    push_cast
    field_simp
    ring
  rw [Finset.sum_insertNone, hnone, Finset.sum_congr rfl hsome, Finset.sum_neg_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum, ← sub_eq_add_neg, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖y‖ ^ j)]
  have h1 := hCg x hx y hy
  have h2 : ‖y‖ ^ j ≤ (max MK 0) ^ j :=
    pow_le_pow_left₀ (norm_nonneg _) ((hMK y hy).trans (le_max_left _ _)) _
  have h3 : 0 ≤ Cg * ‖x‖⁻¹ := le_trans (norm_nonneg _) h1
  calc |Kh| * ‖y‖ ^ j * ‖_‖ ≤ |Kh| * ‖y‖ ^ j * (Cg * ‖x‖⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ |Kh| * (max MK 0) ^ j * (Cg * ‖x‖⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h3
    _ = _ := by ring
end GlobalTheory.LatticeGerm
