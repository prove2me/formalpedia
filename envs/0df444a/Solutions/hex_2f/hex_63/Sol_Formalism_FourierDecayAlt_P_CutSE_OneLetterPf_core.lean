-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:49:13.109589+00:00
-- url     : https://prove2.me/submissions/cc47c016-1415-431a-8ffa-ea9c96d3c265

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_89.hex_59.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_sumPt_plus
import Theorems.hex_10.hex_93.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_sumPt_minus
import Theorems.hex_5f.hex_39.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_form_comb
import Theorems.hex_2b.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_wirt_mul
import Theorems.hex_8d.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_hasFDerivAt_q
import Theorems.hex_40.hex_88.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_wirt_q
import Theorems.hex_e3.hex_c4.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_q_wt
import Theorems.hex_36.hex_05.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_act_letter_lc
import Theorems.hex_15.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_glue_succ_self
import Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_eU_mem
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_91.hex_1a.Thm_Formalism_FourierDecayAlt_P5_HerA_eU_mem
import Theorems.hex_5a.hex_72.Thm_Formalism_FourierDecayAlt_P5_eU_mem
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_77.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_mul
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9d.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_eU_mem
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_d1.hex_4c.Thm_Formalism_FourierDecayAlt_P_NFRO_wirt_mul
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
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
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
theorem _root_.solution (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r) (hAL : IsActualLevel X L)
    (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (l : Fin r) (le : Letter ℂ S)
    (hY : conj le.pt = le.pt) (K : Submodule ℂ (RadSp k r z z' π π'))
    (hKop : ∀ (j : Fin 6) Φ, Φ ∈ K → X.op l j Φ ∈ K) (hKlc : K ≤ lcSub k r z z' π π')
    (c : Fin r → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hL2 : ∀ x y : Ix S → RadSp k r z z' π π', (∀ b, x b ∈ K) → (∀ b, y b ∈ K) →
      ∀ b, LevelSquareIntegrable μ l.succ (x b) (Function.update c l t) ∧ LevelSquareIntegrable μ l.succ (y b) (Function.update c l t))
    (hDf : ∀ x y : Ix S → RadSp k r z z' π π', (∀ b, x b ∈ K) → (∀ b, y b ∈ K) →
      DifferentiableAt ℝ (Dens μ l x y c) t)
    (hLb : ∀ x y : Ix S → RadSp k r z z' π π', (∀ b, x b ∈ K) → (∀ b, y b ∈ K) →
      wirt true (fun t => form μ l.succ x y (Function.update c l t)) t =
        form μ l.succ (fun b => X.op l 2 (X.op l 0 (x b))) y (Function.update c l t) +
          form μ l.succ x (fun b => X.op l 5 (X.op l 3 (y b))) (Function.update c l t) ∧
      wirt false (fun t => form μ l.succ x y (Function.update c l t)) t =
        form μ l.succ (fun b => X.op l 5 (X.op l 3 (x b))) y (Function.update c l t) +
          form μ l.succ x (fun b => X.op l 2 (X.op l 0 (y b))) (Function.update c l t))
    (u v : Ix S → RadSp k r z z' π π') (hu : ∀ b, u b ∈ K) (hv : ∀ b, v b ∈ K) :
    Dens μ l (act (ivlet (site L l) le) u) (act (vlet (site L l) le) v) c t =
      Dens μ l u v c t + (if le.plus then (-1 : ℂ) else 1) *
        wirt (!le.plus) (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c) t := by
  have hE : ∀ b, act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v b ∈ K := eU_mem K le.intersection_update_fsHerm_neg_one 1 0 v hv
  have hop2 : ∀ (i j : Fin 6) (x : Ix S → RadSp k r z z' π π'), (∀ b, x b ∈ K) →
      ∀ b, X.op l i (X.op l j (x b)) ∈ K := fun i j x hx b => hKop i _ (hKop j _ (hx b))
  have LC : ∀ x y : Ix S → RadSp k r z z' π π', (∀ b, x b ∈ K) → (∀ b, y b ∈ K) →
      ∀ b, x b ∈ lcSub k r z z' π π' ∧ y b ∈ lcSub k r z z' π π' := fun x y hx hy b => ⟨hKlc (hx b), hKlc (hy b)⟩
  have h0 : ∀ b, act (ivlet (site L l) le) u b ∈ lcSub k r z z' π π' ∧
      act (vlet (site L l) le) v b ∈ lcSub k r z z' π π' := fun b =>
    ⟨(act_letter_lc X L hAL l le u (fun b => hKlc (hu b)) b).1, (act_letter_lc X L hAL l le v (fun b => hKlc (hv b)) b).2⟩
  have hq := q_wt t ht
  have hev : (fun s => form μ l.succ u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      (Function.update c l s)) =ᶠ[𝓝 t]
      (fun s => s * conj s * Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c s) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds ht] with s hs
    simp only [Dens]
    rw [← mul_assoc, q_wt s hs, one_mul]
  have hprod : ∀ bb : Bool, wirt bb (fun s => form μ l.succ u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      (Function.update c l s)) t = (if bb then conj t else t) * Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0) v) c t +
        t * conj t * wirt bb (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c) t := by
    intro bb
    have e1 : wirt bb (fun s => form μ l.succ u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
        (Function.update c l s)) t =
        wirt bb (fun s => s * conj s * Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c s) t := by
      unfold wirt; rw [hev.fderiv_eq]
    have e2 := wirt_mul bb (f := fun s : ℂ => s * conj s)
      (g := Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c)
      (hasFDerivAt_q t).differentiableAt (hDf u _ hu hE)
    beta_reduce at e2
    rw [e1, e2, wirt_q]
  cases hp : le.plus
  ·
    have hform := form_comb μ hμ l.succ (Function.update c l t) (act (ivlet (site L l) le) u)
      (act (vlet (site L l) le) v) u v u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      (fun b => X.op l 2 (X.op l 0 (u b))) (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      u (fun b => X.op l 5 (X.op l 3 (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v b))) (-t⁻¹) 1 h0
      (LC _ _ hu hv) (LC _ _ hu hE) (LC _ _ (hop2 2 0 u hu) hE) (LC _ _ hu (hop2 5 3 _ hE))
      (hL2 _ _ hu hv) (hL2 _ _ hu hE) (hL2 _ _ (hop2 2 0 u hu) hE) (hL2 _ _ hu (hop2 5 3 _ hE))
      (fun c' g => by
        simp only [hsSum]
        rw [sumPt_minus X L hAL l le hp hY u v _ (by rw [glue_succ_self]; exact ht) (Matrix.of g), glue_succ_self]
        ring)
    have hleib := (hLb u _ hu hE).1
    have hpr := hprod true
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul] at hpr ⊢
    generalize wirt true (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c) t = wD at hpr ⊢
    simp only [Dens] at hpr ⊢
    rw [hform]
    generalize ((‖t‖ ^ (-2 : ℤ) : ℝ) : ℂ) = W at hpr hq ⊢
    generalize form μ l.succ u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      (Function.update c l t) = F at hpr hleib ⊢
    have hct2 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
    linear_combination W * hpr - W * hleib + wD * hq + W * F * t⁻¹ * hq - W * F * conj t * W * hct2
  ·
    have hform := form_comb μ hμ l.succ (Function.update c l t) (act (ivlet (site L l) le) u)
      (act (vlet (site L l) le) v) u v u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      (fun b => X.op l 5 (X.op l 3 (u b))) (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      u (fun b => X.op l 2 (X.op l 0 (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v b))) (conj t)⁻¹ (-1) h0
      (LC _ _ hu hv) (LC _ _ hu hE) (LC _ _ (hop2 5 3 u hu) hE) (LC _ _ hu (hop2 2 0 _ hE))
      (hL2 _ _ hu hv) (hL2 _ _ hu hE) (hL2 _ _ (hop2 5 3 u hu) hE) (hL2 _ _ hu (hop2 2 0 _ hE))
      (fun c' g => by
        simp only [hsSum]
        rw [sumPt_plus X L hAL l le hp hY u v _ (by rw [glue_succ_self]; exact ht) (Matrix.of g), glue_succ_self]
        ring)
    have hleib := (hLb u _ hu hE).2
    have hpr := hprod false
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr ⊢
    generalize wirt false (Dens μ l u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v) c) t = wD at hpr ⊢
    simp only [Dens] at hpr ⊢
    rw [hform]
    generalize ((‖t‖ ^ (-2 : ℤ) : ℝ) : ℂ) = W at hpr hq ⊢
    generalize form μ l.succ u (act (eU le.intersection_update_fsHerm_neg_one 1 0 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v)
      (Function.update c l t) = F at hpr hleib ⊢
    have hct : (conj t)⁻¹ * conj t = 1 := inv_mul_cancel₀ ((map_ne_zero _).mpr ht)
    linear_combination -W * hpr + W * hleib - wD * hq - W * F * (conj t)⁻¹ * hq + W * F * t * W * hct
end Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
