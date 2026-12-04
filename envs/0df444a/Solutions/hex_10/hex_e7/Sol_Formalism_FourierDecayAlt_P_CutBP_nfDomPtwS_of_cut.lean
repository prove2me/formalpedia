-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfDomPtwS_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:03:13.73605+00:00
-- url     : https://prove2.me/submissions/fb5c75c0-6f4d-48ac-88dd-9f39ab6dcbe5

import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Definitions.hex_59.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtwAsm
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_1a.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomVMul
import Definitions.hex_b1.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCutSup
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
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
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_75.hex_34.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_Gpow_smul
import Theorems.hex_47.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutBP_fpm_id
import Theorems.hex_0c.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutBP_inCC_fpm_id
import Theorems.hex_99.hex_06.Thm_Formalism_FourierDecayAlt_P_CutBP_nfOpOK_mono
import Theorems.hex_74.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_block
import Theorems.hex_fd.hex_33.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_empty_bound
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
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
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_51.hex_48.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_Ew_top
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hU : NFUnfoldTop) (hV : NFVMul) (hC : NFCutSup) (hL : NFLeibV) (hN : NFCoreNS)
    (hE : NFEmptyOps) : NFDomPtwS := by
  intro Cb
  obtain ⟨CcL, HL⟩ := hL Cb
  obtain ⟨CcN, C1N, HN⟩ := hN Cb
  obtain ⟨C1E, HE⟩ := hE
  refine ⟨max (max CcL CcN) 0, max C1N C1E, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p p₀ χ Y N w hw hwN
  by_cases hpre : C6.IsCut0 χ ∧ KB.InDDplus2 P p.l0 p.T.base Cb p.Θ ∧ N ≤ 2 * p₀
  swap
  · refine ⟨0, Fin.elim0, 0, le_rfl, fun t => t.elim0, ?_⟩
    intro f A₀ hH
    exact absurd ⟨hH.1, hH.2.1, hH.2.2.2.2.2⟩ hpre
  obtain ⟨hχ, hΘ, hNp⟩ := hpre
  set Mx := max (max CcL CcN) 0 with hMx
  have thr : ∀ C : ℝ, C ≤ Mx → ∀ n : ℕ, n ≤ N → ∀ A : ℝ,
      Mx * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A →
      C * ((P.r : ℝ) + 1) ^ 4 * ((n : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A := by
    intro C hC n hn A hA
    have hM0 : 0 ≤ Mx := le_max_right _ _
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    have hX : 0 ≤ ((P.r : ℝ) + 1) ^ 4 * ((n : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) := by
      positivity
    have hXN : ((P.r : ℝ) + 1) ^ 4 * ((n : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤
        ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) := by
      gcongr
    have e : ∀ (x : ℝ) (m : ℕ), x * ((P.r : ℝ) + 1) ^ 4 * ((m : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) =
        x * (((P.r : ℝ) + 1) ^ 4 * ((m : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3)) :=
      fun x m => by ring
    rw [e] at hA ⊢
    exact le_trans (mul_le_mul_of_nonneg_right hC hX) (le_trans (mul_le_mul_of_nonneg_left hXN hM0) hA)
  by_cases hw0 : w = []
  · subst hw0
    obtain ⟨Th₀, Th₁, h0, h1, hap⟩ := HE Wp Wq P p N
    obtain ⟨K, hK⟩ := hC χ hχ 0
    refine ⟨2, ![Th₀, Th₁], K ^ 2, sq_nonneg _, Fin.forall_fin_two.mpr
      ⟨nfOpOK_mono h0 (le_max_right _ _), nfOpOK_mono h1 (le_max_right _ _)⟩, ?_⟩
    intro f A₀ hH hJ ε hε c hl hG
    have hK' : |χ (TBB.Gp p (TBB.bigPt P.r c) / ε)| ≤ K := by simpa using hK ε hε _ hG
    exact nf_empty_bound hV p f p₀ N hNp χ K Th₀ Th₁ hap ε c hl hG hK'
  have hcut : KB.CutWord P p.l0 w := hw.1
  choose Q Lq hLs hLS hLe using fun e : Wd.Ix (Fin w.length) => HL Wp Wq P p hΘ w hcut e
  choose m Th Mb hMb hok hb using
    fun e : Wd.Ix (Fin w.length) => HN Wp Wq P p hΘ Y w hw e (Q e) (Lq e) (hLS e) p₀ N hwN hNp
  choose K hK using fun q : ℕ => hC χ hχ q
  set Ke : Wd.Ix (Fin w.length) → ℝ := fun e => ∑ q : Fin (Q e + 1), |K q| with hKe
  set nT : ℝ := ((Finset.univ : Finset (M.Ty P)).card : ℝ) with hnT
  set Cst : Wd.Ix (Fin w.length) → ℝ := fun e => nT * ((((Q e + 1 : ℕ) : ℝ)) ^ 2 * Ke e ^ 2 * Mb e) with hCst
  have hCst0 : ∀ e, 0 ≤ Cst e := fun e => by
    simp only [hCst]; have := hMb e; positivity
  let ι := Σ e : Wd.Ix (Fin w.length), Fin (m e)
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => Th (σ i).1 (σ i).2, ∑ e, Cst e, Finset.sum_nonneg fun e _ => hCst0 e,
    fun i => nfOpOK_mono (hok _ _) (le_max_left _ _), ?_⟩
  intro f A₀ hH hJ ε hε c hl hG
  set γ := TBB.bigPt P.r c with hγ
  set G := TBB.Gp p γ with hGdef
  set F := TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀ with hFdef
  have hF : B.CkOn ⊤ (B.GV P.k P.r) F := by
    rw [hFdef, fpm_id]; exact ckOn_Gpow_smul p.T.base.z p.T.base.z' p₀ hH.2.2.1
  have hFcc := inCC_fpm_id p p₀ hH.2.2.2.1
  have hthrL := thr CcL (le_trans (le_max_left _ _) (le_max_left _ _)) w.length hwN _ hH.2.2.2.2.1
  have hthrN := thr CcN (le_trans (le_max_right _ _) (le_max_left _ _)) N le_rfl _ hH.2.2.2.2.1
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => χ (y / ε)) := hχ.1.comp (contDiff_id.div_const ε)
  set S := Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) γ) * Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) γ) with hS
  have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set B' : Wd.Ix (Fin w.length) → ℝ := fun e => ∑ t, ‖B.hsVec (p.V (B.opApply (Th e t) f) γ)‖ ^ 2 with hB'
  have hB'0 : ∀ e, 0 ≤ B' e := fun e => Finset.sum_nonneg fun t _ => sq_nonneg _
  have hG0 : 0 ≤ G := hG.le
  have key : ∀ e ρ, Top.dH P p.l0 (TBB.TTp p) w γ e ρ ^ 2 *
      ‖B.hsVec ((p.TP.E ρ).comp (p.V (p.Θ.Θ w e (D.cutF p.T.base χ F ε)) γ))‖ ^ 2 ≤
      (((Q e + 1 : ℕ) : ℝ)) ^ 2 * Ke e ^ 2 * Mb e * (G ^ (2 * p₀ - N) * B' e) := by
    intro e ρ
    have hexp := hLe e (fun y => χ (y / ε)) hφ F _ hF hFcc hthrL γ hl hG
    have hc : D.cutF p.T.base χ F ε =
        fun g => (((fun y => χ (y / ε)) (Gf P.k P.r p.T.base.z p.T.base.z' g) : ℝ) : ℂ) • F g := rfl
    rw [hc, hexp]
    have ha : ∀ q : Fin (Q e + 1), |(xD^[(q : ℕ)] (fun y => χ (y / ε))) G| ≤ Ke e := by
      intro q
      refine le_trans (hK q ε hε G hG) ?_
      refine le_trans (le_abs_self _) ?_
      exact Finset.single_le_sum (f := fun q : Fin (Q e + 1) => |K q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
    refine le_trans (nf_block (p.TP.E ρ) (fun q : Fin (Q e + 1) => (xD^[(q : ℕ)] (fun y => χ (y / ε))) G) (Ke e) ha
      (fun q => p.V (B.opApply (Lq e q) F) γ) _) ?_
    have hq : ∀ q : Fin (Q e + 1), Top.dH P p.l0 (TBB.TTp p) w γ e ρ ^ 2 *
        ‖B.hsVec ((p.TP.E ρ).comp (p.V (B.opApply (Lq e q) F) γ))‖ ^ 2 ≤ Mb e * G ^ (2 * p₀ - N) * B' e :=
      fun q => hb e f A₀ hH.2.2.1 hH.2.2.2.1 hthrN hJ q ρ c hl hG
    have hsum := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset (Fin (Q e + 1)))) => hq q
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hK2 : 0 ≤ ((Q e + 1 : ℕ) : ℝ) * Ke e ^ 2 := by positivity
    calc ((Q e + 1 : ℕ) : ℝ) * Ke e ^ 2 * ∑ q : Fin (Q e + 1), Top.dH P p.l0 (TBB.TTp p) w γ e ρ ^ 2 *
          ‖B.hsVec ((p.TP.E ρ).comp (p.V (B.opApply (Lq e q) F) γ))‖ ^ 2
        ≤ ((Q e + 1 : ℕ) : ℝ) * Ke e ^ 2 * (((Q e + 1 : ℕ) : ℝ) * (Mb e * G ^ (2 * p₀ - N) * B' e)) :=
          mul_le_mul_of_nonneg_left hsum hK2
      _ = _ := by ring
  rw [hU Wp Wq P p _ w c hw0 hl hG]
  have hin : ∀ e, 0 ≤ ∑ ρ : M.Ty P, Top.dH P p.l0 (TBB.TTp p) w γ e ρ ^ 2 *
      ‖B.hsVec ((p.TP.E ρ).comp (p.V (p.Θ.Θ w e (D.cutF p.T.base χ F ε)) γ))‖ ^ 2 :=
    fun e => Finset.sum_nonneg fun ρ _ => by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hS0 (Finset.sum_nonneg fun e _ => hin e))]
  have hE : ∀ e t, TBB.Ew p (fun _ => 1) (B.opApply (Th e t) f) (P.r + 1) [] γ =
      S * ‖B.hsVec (p.V (B.opApply (Th e t) f) γ)‖ ^ 2 := fun e t => TBBx2.Tri.Ew_top p _ hl
  have hR : ∑ i : Fin (Fintype.card ι), ‖G‖ ^ (2 * p₀ - N) *
        TBB.Ew p (fun _ => 1) (B.opApply (Th (σ i).1 (σ i).2) f) (P.r + 1) [] γ =
      ∑ e, G ^ (2 * p₀ - N) * (S * B' e) := by
    rw [Equiv.sum_comp σ (fun x : ι => ‖G‖ ^ (2 * p₀ - N) *
      TBB.Ew p (fun _ => 1) (B.opApply (Th x.1 x.2) f) (P.r + 1) [] γ), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hE, Real.norm_of_nonneg hG0, hB', Finset.mul_sum]
  rw [hR]
  have hblock : ∀ e, ∑ ρ : M.Ty P, Top.dH P p.l0 (TBB.TTp p) w γ e ρ ^ 2 *
      ‖B.hsVec ((p.TP.E ρ).comp (p.V (p.Θ.Θ w e (D.cutF p.T.base χ F ε)) γ))‖ ^ 2 ≤
      Cst e * (G ^ (2 * p₀ - N) * B' e) := by
    intro e
    refine le_trans (Finset.sum_le_sum fun ρ _ => key e ρ) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [hCst, hnT]
    exact le_of_eq (by ring)
  have hGB : ∀ e, 0 ≤ G ^ (2 * p₀ - N) * (S * B' e) := fun e => by have := hB'0 e; positivity
  calc S * ∑ e, ∑ ρ : M.Ty P, Top.dH P p.l0 (TBB.TTp p) w γ e ρ ^ 2 *
        ‖B.hsVec ((p.TP.E ρ).comp (p.V (p.Θ.Θ w e (D.cutF p.T.base χ F ε)) γ))‖ ^ 2
      ≤ S * ∑ e, Cst e * (G ^ (2 * p₀ - N) * B' e) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hblock e) hS0
    _ = ∑ e, Cst e * (G ^ (2 * p₀ - N) * (S * B' e)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    _ ≤ ∑ e, (∑ e', Cst e') * (G ^ (2 * p₀ - N) * (S * B' e)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun e' _ => hCst0 e') (Finset.mem_univ e)) (hGB e)
    _ = (∑ e, Cst e) * ∑ e, G ^ (2 * p₀ - N) * (S * B' e) := by rw [Finset.mul_sum]
end Formalism.FourierDecayAlt.P.CutBP
