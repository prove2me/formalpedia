-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBASM.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:39.100634+00:00
-- url     : https://prove2.me/submissions/5a9e58c1-57bd-4471-9ca6-cbb4467ab31e

import Definitions.hex_2c.hex_ff.Def_Formalism_HermitianCurvature_ArchimedeanUniformConstantsCompactSupport
import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal
import Definitions.hex_f8.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNormNonneg
import Definitions.hex_a5.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfLocal
import Definitions.hex_27.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopOfLocal
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_e5.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralFormulaPassesToLimits
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Theorems.hex_53.hex_4a.Thm_Formalism_FourierDecayAlt_P_PBASM_psd_of_tendsto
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
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_ff.hex_80.Thm_Formalism_FourierDecayAlt_P_PBA_len_le_cnt
import Theorems.hex_81.hex_39.Thm_Formalism_FourierDecayAlt_P_PBA_liftOfLoc_statement
import Theorems.hex_58.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBA_limit_closed
import Theorems.hex_40.hex_cb.Thm_Formalism_FourierDecayAlt_P_PBA_top_of_local
import Theorems.hex_38.hex_42.Thm_Formalism_FourierDecayAlt_P_PBB_len_le_cnt
import Theorems.hex_da.hex_8d.Thm_Formalism_FourierDecayAlt_P_PBCut_cutInside_of_built
import Theorems.hex_65.hex_02.Thm_Formalism_FourierDecayAlt_P_PBD_cutWord_of_adm
import Theorems.hex_eb.hex_36.Thm_Formalism_FourierDecayAlt_P_PBJoint_built_setting_to_model_place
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
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_ae.hex_51.Thm_Formalism_FourierDecayAlt_P_integral_formula_passes_to_limits
import Theorems.hex_53.hex_86.Thm_Formalism_FourierDecayAlt_P_limit_of_module_forms
import Theorems.hex_f0.hex_9a.Thm_Formalism_FourierDecayAlt_P_plane_wave_bound_of_local_bounds
import Theorems.hex_3b.hex_ab.Thm_Formalism_FourierDecayAlt_P_sum_form_of_local_statements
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
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField MeasureTheory Filter Topology Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBASM
theorem _root_.solution (hW : WaveLocB) (hL : LiftLocB) (hTL : PBL.TopLocB) (hDT : KB.DegTop) (hVT : Top.VecVTypes)
    (hTR : PBL.TopRatio) (hG : GermLocB) (hP : PosB) (hI : IntB) (hD : DecayUnif) (hTh : ThresholdsPositive) (Cb : ℝ) :
    ∃ Cc C₄ : ℝ, 1 ≤ C₄ ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
      [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
      [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
      [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
      (S : C.HidaSetting E Wp Wq) (p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v)))
      (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ) (A₀ : ℝ),
      KB.IsLeadingFormSetting Cb Cc S p f χ A₀ →
        C.ThmPPos S ∧ KB.IntAll S ∧ (∃ Lw, JC.WaveByPlaces S Lw ∧ JC.HidaCurvatureBarriers S Lw) ∧
        (∃ Ll Ll', JC.LiftBelowTop S Ll ∧ JC.LiftTopDiag S Ll' ∧ JC.ThresholdsLift S Ll Ll') ∧
        JC.SumFormConcrete S C₄ := by
  obtain ⟨c1, h1⟩ := limit_of_module_forms Cb
  obtain ⟨C₄, hC₄, hSF⟩ := sum_form_of_local_statements
  obtain ⟨c2, h2⟩ := hW Cb
  obtain ⟨c3, h3⟩ := hL Cb
  obtain ⟨c4, h4⟩ := hG Cb
  obtain ⟨c5, h5⟩ := hP Cb
  obtain ⟨c6, h6⟩ := hI Cb
  obtain ⟨c7, h7⟩ := hD Cb
  obtain ⟨c8, h8⟩ := hTh Cb
  set Cc : ℝ := max (max (max c1 c2) (max c3 c4)) (max (max c5 c6) (max c7 (max c8 (28 * Real.exp 1)))) with hCc
  refine ⟨Cc, C₄, hC₄, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S p f χ A₀ hB
  have le1 : c1 ≤ Cc := by simp [hCc]
  have le2 : c2 ≤ Cc := by simp [hCc]
  have le3 : c3 ≤ Cc := by simp [hCc]
  have le4 : c4 ≤ Cc := by simp [hCc]
  have le5 : c5 ≤ Cc := by simp [hCc]
  have le6 : c6 ≤ Cc := by simp [hCc]
  have le7 : c7 ≤ Cc := by simp [hCc]
  have le8 : c8 ≤ Cc := by simp [hCc]
  have le9 : 28 * Real.exp 1 ≤ Cc := by simp [hCc]
  have hB' := hB
  obtain ⟨hg1, hg2, hU, hcut, -, -, -, -, -, -, hGo, -, -, -, hA, hv⟩ := hB'
  have hCI : KB.CutInside S := PBCut.cutInside_of_built hB

  have hFL : ∀ v ε, 0 < ε → (∀ n, KB.CptCoef (p v).T.base (cutSeq S p f χ n v ε)) ∧
      ∀ i w, KB.CutWord (D.parOf S v) (p v).l0 w → w.length ≤ S.Ntop → ∀ a b,
        Tendsto (fun n => (p v).RR (cutSeq S p f χ n v ε) i w a b) atTop
          (𝓝 ((p v).RR (D.cutF (p v).T.base χ (f v) ε) i w a b)) := by
    intro v ε hε
    obtain ⟨hl0, hInD, -, hCk, hCC⟩ := hv v
    refine h1 (Wp (S.pl v)) (Wq (S.pl v)) (D.parOf S v) (p v) (f v) χ ε A₀ S.Ntop cutN (by rw [hl0]; exact hInD)
      hcut hε hCk hCC (le_trans ?_ hA) (fun n g => rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le1 (by positivity)) (by positivity)
  have hcpt : ∀ n v ε, 0 < ε → KB.CptCoef (p v).T.base (cutSeq S p f χ n v ε) := fun n v ε hε => (hFL v ε hε).1 n
  have hconv : ∀ v ε, 0 < ε → ∀ i a, D.AdmAt S v a → ∀ P Q,
      Tendsto (fun n => PBL.rrC S p (cutSeq S p f χ n) v ε i a P Q) atTop (𝓝 ((S.pd v).RR ε i a P Q)) := by
    intro v ε hε i a ha P Q
    obtain ⟨hl0, -, hpd, -, -⟩ := hv v
    obtain ⟨w, rfl⟩ := ha
    have hcw : KB.CutWord (D.parOf S v) (p v).l0 (w.1 v) := by rw [hl0]; exact PBD.cutWord_of_adm S hGo hCI w v
    have hlen : (w.1 v).length ≤ S.Ntop := le_trans (PBB.len_le_cnt S w v) w.2.2
    have ht := ((hFL v ε hε).2 i (w.1 v) hcw hlen (D.toStd S.G.r (S.g : ℝ) 1 P) (D.toStd S.G.r (S.g : ℝ) 1 Q)).const_mul
      (((1 / (D.bSt (D.kapG (S.g : ℝ) (S6.rd E)) P * D.bSt (D.kapG (S.g : ℝ) (S6.rd E)) Q *
        D.GamLev S.G.k S.G.r (D.kapG (S.g : ℝ) (S6.rd E)) (D.deG (S.g : ℝ) (S6.rd E)) i) : ℝ) : ℂ))
    have hval : (S.pd v).RR ε i (w.1 v) P Q = (((1 / (D.bSt (D.kapG (S.g : ℝ) (S6.rd E)) P *
        D.bSt (D.kapG (S.g : ℝ) (S6.rd E)) Q *
        D.GamLev S.G.k S.G.r (D.kapG (S.g : ℝ) (S6.rd E)) (D.deG (S.g : ℝ) (S6.rd E)) i) : ℝ) : ℂ)) *
        (p v).RR (D.cutF (p v).T.base χ (f v) ε) i (w.1 v) (D.toStd S.G.r (S.g : ℝ) 1 P)
          (D.toStd S.G.r (S.g : ℝ) 1 Q) := by
      rw [hpd]
      simp only [D.componentFamilySetting_ofSetting, KB.Pl.RR, hl0, one_pow]
    rw [hval]
    exact ht

  set RR : ℕ → Fin S.f → ℝ → ℕ → List C.Letter → C.LPt → C.LPt → ℂ := fun n => PBL.rrC S p (cutSeq S p f χ n)
    with hRR
  have hIn : ∀ n, KB.IntAll (KB.withRR S (RR n)) := h6 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le6 hB)
  have hPn : ∀ n, C.ThmPPos (KB.withRR S (RR n)) := fun n =>
    h5 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le5 hB) _ (hcpt n)
  obtain ⟨hIS, hWL⟩ := integral_formula_passes_to_limits E Wp Wq S RR hg1 hg2 hU hconv hIn
    (h7 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le7 hB))
  obtain ⟨hLC1, hLC2, hLC3⟩ := PBA.limit_closed E Wp Wq S RR hconv
  obtain ⟨X0, hXt0, hXl0⟩ := h2 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le2 hB)

  set X : ℕ → Fin S.f → ℝ := fun i v => if 1 ≤ i ∧ i ≤ S.G.r + 1 then X0 i v else 0 with hXdef
  have hX0 : ∀ i v, 0 ≤ X i v := by
    intro i v
    by_cases hi : 1 ≤ i ∧ i ≤ S.G.r + 1
    · simp only [hXdef, if_pos hi]; exact (hXt0 i hi.1 hi.2 v).1
    · simp only [hXdef, if_neg hi, le_refl]
  have hXt : JC.HidaCurvatureBarriers S X := by
    intro i hi1 hi2 v
    simp only [hXdef, if_pos (And.intro hi1 hi2)]
    exact hXt0 i hi1 hi2 v
  have hXl : ∀ F : ∀ v : Fin S.f, ℝ → B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v)),
      (∀ v ε, 0 < ε → KB.CptCoef (p v).T.base (F v ε)) → ∀ v, KB.WaveLoc (PBL.setC S p F) v fun i => X i v := by
    intro F hF v i hi1 hi2
    have hXi : X i v = X0 i v := by rw [hXdef]; exact if_pos ⟨hi1, hi2⟩
    simp only [hXi]
    exact hXl0 F hF v i hi1 hi2
  obtain ⟨Λ, hΛ0, hΛs, hΛl⟩ := h3 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le3 hB)
  obtain ⟨hTt, hTl⟩ := hTL hDT hVT hTR Cb Cc E Wp Wq S p f χ A₀ le9 hB
  have hGL := h4 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le4 hB)
  have hthr := h8 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le8 hB)
  have hWn : ∀ n, JC.WaveByPlaces (KB.withRR S (RR n)) X := fun n =>
    plane_wave_bound_of_local_bounds E Wp Wq (KB.withRR S (RR n)) X hg1 hg2 hU hGo (hIn n) hX0 (hXl _ (hcpt n))
  have hLn : ∀ n, JC.LiftBelowTop (KB.withRR S (RR n)) Λ := fun n =>
    PBA.liftOfLoc_statement E Wp Wq (KB.withRR S (RR n)) Λ (hPn n) hGo hΛ0 (hΛl _ (hcpt n))
  have hTn : ∀ n, JC.LiftTopDiag (KB.withRR S (RR n)) (fun b _ v => PBL.lamTop S b v) := fun n =>
    PBA.top_of_local E Wp Wq (KB.withRR S (RR n)) _ (hPn n) hGo (hTl _ (hcpt n))
  have hSn : ∀ n, JC.SumFormConcrete (KB.withRR S (RR n)) C₄ := fun n =>
    hSF E Wp Wq (KB.withRR S (RR n)) X Λ hg1 hg2 hU (hPn n) hGo (hIn n) (hXl _ (hcpt n)) hXt (hΛl _ (hcpt n))
      (fun b s hb hs hbs v => ⟨hΛ0 b s v, hΛs b s hb hs hbs v⟩) hthr (hGL n)

  have hpos : C.ThmPPos S := by
    intro v ε hε i hi w Y
    refine psd_of_tendsto Y (fun n => (KB.withRR S (RR n)).gramLoc v ε i (w.1 v)) _ (fun n => hPn n v ε hε i hi w Y)
      fun x y => ?_
    exact (hconv v ε hε i (w.1 v) ⟨w, rfl⟩ x y).const_mul _
  exact ⟨hpos, hIS, ⟨X, hWL X hWn, hXt⟩, ⟨Λ, fun b _ v => PBL.lamTop S b v, hLC1 Λ hLn, hLC2 _ hTn,
    fun b s hb hs hbs v => ⟨hΛ0 b s v, hΛs b s hb hs hbs v⟩, hTt⟩, hLC3 C₄ hPn hGo hSn⟩
end Formalism.FourierDecayAlt.P.PBASM
