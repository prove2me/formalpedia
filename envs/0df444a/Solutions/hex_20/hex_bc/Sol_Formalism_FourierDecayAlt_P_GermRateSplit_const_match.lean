-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.const_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:48.543722+00:00
-- url     : https://prove2.me/submissions/7ce04842-fa5d-4b5a-9cce-a81e32c2a51a

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_6e.hex_a4.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_weight_product_append
import Theorems.hex_cd.hex_28.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_weight_product_germ_indep
import Theorems.hex_e6.hex_ff.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_bSt_append
import Theorems.hex_f2.hex_82.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_bSt_cons
import Theorems.hex_48.hex_11.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_bSt_nil
import Theorems.hex_ee.hex_23.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_betaZ_one
import Theorems.hex_bf.hex_ad.Thm_P2M_Formalism_FourierDecayAlt_P_GermRateSplit_betaZ_succ__bae74e16ec02
import Theorems.hex_90.hex_0c.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_weight_product_nonneg
import Theorems.hex_0a.hex_bc.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_betaZ_pos
import Theorems.hex_df.hex_fe.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_A_alg
import Theorems.hex_93.hex_9f.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_B_alg
import Theorems.hex_07.hex_ea.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_qU_eq
import Theorems.hex_6c.hex_7b.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_sqrt_pow_two_mul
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
import Theorems.hex_99.hex_a8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_card_UT
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_e9.hex_cd.Thm_Formalism_FourierDecayAlt_P_G1_card_UT
import Theorems.hex_f3.hex_68.Thm_Formalism_FourierDecayAlt_P_G5_card_UT
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_cd.hex_11.Thm_Formalism_FourierDecayAlt_P_PBD_weight_product_append
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
import Theorems.hex_5d.hex_72.Thm_Formalism_FourierDecayAlt_P_Ux6_card_UT
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_bd.hex_c4.Thm_P2M_Formalism_FourierDecayAlt_P_Jx5_rd_pos__157dd2cb063d
import Theorems.hex_52.hex_df.Thm_P2M_Formalism_FourierDecayAlt_P_PBD_bSt_pos__d344a790c9c8
import Theorems.hex_64.hex_f7.Thm_P2M_Formalism_FourierDecayAlt_P_PBD_rd_pos__cb5bba46fb5e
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.GermRateSplit
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg : 0 < S.g) (b s : ℕ) (hb : 1 ≤ b) (hs : 2 ≤ s)
    (hbs : b + s = S.G.r + 2) (hk : 1 ≤ S.G.k) (h : C.LPt) (hsz : D.ptSize h = b - 1) :
    ∃ Kh : ℝ,
      (∀ x D : ℂ, x ≠ 0 → D ≠ 0 →
        ‖x‖ ^ (s - 1) * (√(KB.dlB S (S.G.r + 1) 1))⁻¹ *
            (√(PBL.nnS S (h ++ [(s - 1, x⁻¹), (1, x ^ (s - 1) * D)])) /
              PBL.bS S (h ++ [(s - 1, x⁻¹), (1, x ^ (s - 1) * D)])) *
            (qU ^ ((s - 1) + (Fintype.card (G.UT (s - 1)) + (s - 1))))⁻¹ =
          Kh * ‖D‖ ^ (S.G.k - 1) * ‖lam1 S s * x⁻¹‖ ^ ((s - 1) ^ 2) *
            (√((Complex.normSq (x ^ (s - 1) * D) - S.T * S.T') ^ (S.G.k - 1)) /
              ‖x ^ (s - 1) * D‖ ^ (S.G.k - 1))) ∧
      (∀ z : ℂ, z ≠ 0 →
        ((s : ℝ) * ‖z‖ ^ (s - 1))⁻¹ * (√(KB.dlB S b s))⁻¹ *
            (√(PBL.nnS S (h ++ [(s, z)])) / PBL.bS S (h ++ [(s, z)])) * (qU ^ Fintype.card (G.UT s))⁻¹ =
          Kh * ‖z ^ s‖ ^ (S.G.k - 1) * ((s : ℝ)⁻¹ * ‖lam2 S s * z‖ ^ ((s - 1) ^ 2))) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, S.G.k = j + 1 := ⟨S.G.k - 1, by omega⟩
  have hn1 : n + 1 - 1 = n := by omega
  simp only [hn1]
  rw [show S.G.k - 1 = j by omega]
  set R := S6.rd E with hRdef
  have hR : 0 < R := PBD.rd_pos' E
  set gg : ℝ := (S.g : ℝ) with hgg
  have hgg0 : 0 < gg := by rw [hgg]; exact_mod_cast hg
  set Gm : ℝ := gg / (2 * Real.pi) with hGm
  have hGm0 : 0 < Gm := by positivity
  set κ := D.kapG gg R with hκdef
  have hκ0 : 0 < κ := by rw [hκdef]; unfold D.kapG; positivity
  have hκ : κ * R * Gm = 1 := by
    rw [hκdef, hGm]; unfold D.kapG; field_simp
  set dG := D.deG gg R with hdG
  have hdG0 : 0 < dG := by rw [hdG]; unfold D.deG; positivity
  have hfr : ∀ b s, 0 ≤ S.fr b s := fun b s => by unfold C.HidaSetting.fr; exact Real.rpow_nonneg hR.le _
  set nh := C.nAux S.G.k S.G.r 0 S.fr 1 h with hnh
  have hnh0 : 0 ≤ nh := weight_product_nonneg _ _ _ hfr _ _
  set bh := D.bSt κ h with hbh
  have hbh0 : 0 < bh := PBD.bSt_pos' κ hκ0 h
  set βn := betaZ κ (n : ℤ) with hβn
  have hβ0 : 0 < βn := betaZ_pos κ hκ0 _
  have hq0 : 0 < qU := by rw [qU_eq]; positivity
  set Kc := √dG * ((R ^ (n + 1))⁻¹) ^ (n * ((j + 1) + n)) * βn⁻¹ * (qU ^ (n + (Fintype.card (G.UT n) + n)))⁻¹ /
    (Gm ^ ((n + 1) * n ^ 2)) with hKc
  refine ⟨√nh / bh * Kc, ?_, ?_⟩
  · intro x Dd hx hD
    have hb0 : D.ptSize h + n = S.G.r := by omega
    have hdl1 : KB.dlB S (S.G.r + 1) 1 = 1 / dG := by
      have e : 2 * S6.nuBlock (S.G.r : ℤ) ((S.G.r + 1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = 0 := by
        unfold S6.nuBlock; push_cast; ring
      unfold KB.dlB
      rw [e, zpow_zero]
    have hfrA : S.fr (1 + D.ptSize h) n = (R ^ (n + 1))⁻¹ := by
      unfold C.HidaSetting.fr
      have e : ((S6.nuBlock (S.G.r : ℤ) ((1 + D.ptSize h : ℕ) : ℤ) (n : ℤ) : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        unfold S6.nuBlock; push_cast
        have : ((D.ptSize h : ℕ) : ℝ) + n = S.G.r := by exact_mod_cast hb0
        linarith
      rw [e, Real.rpow_neg hR.le, Real.rpow_natCast]
    have hM : C.Mlev S.G.k S.G.r (1 + D.ptSize h + n - 1) = (S.G.k : ℤ) + 3 := by
      unfold C.Mlev
      rw [show 1 + D.ptSize h + n - 1 = S.G.r by omega]
      ring
    have hexp : 2 * ((n : ℕ) : ℤ) * (C.Mlev S.G.k S.G.r (1 + D.ptSize h + n - 1) + ((n : ℕ) : ℤ) - 3) =
        ((2 * (n * ((j + 1) + n)) : ℕ) : ℤ) := by
      rw [hM, hj]; push_cast; ring
    have hGG : D.ptGG (S.T * S.T') (h ++ [(n, x⁻¹), (1, x ^ n * Dd)]) = Complex.normSq (x ^ n * Dd) - S.T * S.T' := by
      unfold D.ptGG D.ptLast
      simp
    have hnnA : PBL.nnS S (h ++ [(n, x⁻¹), (1, x ^ n * Dd)]) =
        nh * (((R ^ (n + 1))⁻¹ * ‖x⁻¹‖) ^ (2 * (n * ((j + 1) + n))) *
          ((Complex.normSq (x ^ n * Dd) - S.T * S.T') ^ j * 1)) := by
      unfold PBL.nnS C.nLoc
      rw [hGG, weight_product_append, weight_product_germ_indep S.G.k S.G.r _ 0 S.fr 1 h (by omega)]
      simp only [C.nAux]
      split_ifs with H1 H2 <;> first | (exfalso; omega) | (exfalso; simp only [and_true] at *; omega) | skip
      rw [hfrA, hexp, zpow_natCast, show S.G.k - 1 = j by omega]
    have hbA : PBL.bS S (h ++ [(n, x⁻¹), (1, x ^ n * Dd)]) = bh * βn := by
      unfold PBL.bS
      rw [bSt_append, bSt_cons, bSt_cons, bSt_nil, Nat.cast_one, betaZ_one, mul_one, mul_one]
    have hsq : √(PBL.nnS S (h ++ [(n, x⁻¹), (1, x ^ n * Dd)])) =
        √nh * ((R ^ (n + 1))⁻¹ * ‖x‖⁻¹) ^ (n * ((j + 1) + n)) * √((Complex.normSq (x ^ n * Dd) - S.T * S.T') ^ j) := by
      rw [hnnA, mul_one, ← mul_assoc, Real.sqrt_mul (mul_nonneg hnh0 (pow_nonneg (by positivity) _)),
        Real.sqrt_mul hnh0, sqrt_pow_two_mul _ (by positivity), norm_inv]
    have hl1 : ‖lam1 S (n + 1) * x⁻¹‖ = Gm ^ (n + 1) * ‖x‖⁻¹ := by
      unfold lam1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), norm_inv]
    have hcn : ‖x ^ n * Dd‖ = ‖x‖ ^ n * ‖Dd‖ := by rw [norm_mul, norm_pow]
    rw [hdl1, hsq, hbA, hl1, hcn]
    exact A_alg ‖x‖ R Gm dG βn (qU ^ (n + (Fintype.card (G.UT n) + n))) nh bh _ ‖Dd‖ (norm_pos_iff.2 hx) hR hGm0
      hdG0 hβ0 (by positivity) hbh0 (norm_pos_iff.2 hD) n j
  · intro z hz
    have hb0 : D.ptSize h + n = S.G.r := by omega
    have hdl2 : KB.dlB S b (n + 1) = R ^ (2 * n) / dG := by
      have e : 2 * S6.nuBlock (S.G.r : ℤ) (b : ℤ) ((n + 1 : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) := by
        unfold S6.nuBlock; push_cast; omega
      unfold KB.dlB
      rw [e, zpow_natCast]
    have hfrB : S.fr (1 + D.ptSize h) (n + 1) = (R ^ n)⁻¹ := by
      unfold C.HidaSetting.fr
      have e : ((S6.nuBlock (S.G.r : ℤ) ((1 + D.ptSize h : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((n : ℕ) : ℝ) := by
        unfold S6.nuBlock; push_cast
        have : ((D.ptSize h : ℕ) : ℝ) + n = S.G.r := by exact_mod_cast hb0
        linarith
      rw [e, Real.rpow_neg hR.le, Real.rpow_natCast]
    have hMB : C.Mlev S.G.k S.G.r (1 + D.ptSize h + (n + 1) - 1) = (S.G.k : ℤ) + 1 := by
      unfold C.Mlev
      rw [show 1 + D.ptSize h + (n + 1) - 1 = S.G.r + 1 by omega]
      push_cast; ring
    have hexpB : 2 * ((n + 1 : ℕ) : ℤ) * (C.Mlev S.G.k S.G.r (1 + D.ptSize h + (n + 1) - 1) + ((n + 1 : ℕ) : ℤ) - 3) =
        ((2 * ((n + 1) * ((j + 1) + n - 1)) : ℕ) : ℤ) := by
      rw [hMB, hj, show j + 1 + n - 1 = j + n by omega]; push_cast; ring
    have hnnB : PBL.nnS S (h ++ [(n + 1, z)]) = nh * (((R ^ n)⁻¹ * ‖z‖) ^ (2 * ((n + 1) * ((j + 1) + n - 1))) * 1) := by
      unfold PBL.nnS C.nLoc
      rw [weight_product_append, weight_product_germ_indep S.G.k S.G.r _ 0 S.fr 1 h (by omega)]
      simp only [C.nAux]
      split_ifs with H1 <;> first | (exfalso; omega) | skip
      rw [hfrB, hexpB, zpow_natCast]
    have hsqB : √(PBL.nnS S (h ++ [(n + 1, z)])) = √nh * ((R ^ n)⁻¹ * ‖z‖) ^ ((n + 1) * ((j + 1) + n - 1)) := by
      rw [hnnB, mul_one, Real.sqrt_mul hnh0, sqrt_pow_two_mul _ (by positivity)]
    have hbB : PBL.bS S (h ++ [(n + 1, z)]) = bh * (βn * (κ ^ (n ^ 2))⁻¹ / Real.pi ^ n) := by
      unfold PBL.bS
      rw [bSt_append, bSt_cons, bSt_nil, mul_one, Nat.cast_add, Nat.cast_one, betaZ_succ' κ hκ0.ne' n,
        show (-((n : ℤ) ^ 2)) = -((n ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      ring
    have hl2 : ‖lam2 S (n + 1) * z‖ = Gm ^ n * ‖z‖ := by
      unfold lam2
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), hn1]
    have hzs : ‖z ^ (n + 1)‖ = ‖z‖ ^ (n + 1) := norm_pow _ _
    have hcard : Fintype.card (G.UT (n + 1)) = Fintype.card (G.UT n) + n := by
      rw [StandardCharacterExists.card_UT, StandardCharacterExists.card_UT, Finset.sum_range_succ]
    have hqB : qU ^ (n + (Fintype.card (G.UT n) + n)) = Real.pi⁻¹ ^ n * qU ^ Fintype.card (G.UT (n + 1)) := by
      rw [hcard, pow_add, qU_eq]
    rw [hdl2, hsqB, hbB, hl2, hzs, hKc, hqB]
    exact B_alg ‖z‖ R Gm dG βn (qU ^ Fintype.card (G.UT (n + 1))) nh bh ((n + 1 : ℕ) : ℝ) κ Real.pi
      (norm_pos_iff.2 hz) hR hGm0 hdG0 hβ0 hbh0 (by positivity) n j hκ Real.pi_pos (by positivity)
end Formalism.FourierDecayAlt.P.GermRateSplit
