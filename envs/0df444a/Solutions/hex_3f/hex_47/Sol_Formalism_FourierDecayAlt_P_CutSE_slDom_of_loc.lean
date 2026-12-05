-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.slDom_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:47.48268+00:00
-- url     : https://prove2.me/submissions/bd9109dc-e271-403c-ac8e-f4636aa0becc

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
import Theorems.hex_ff.hex_77.Thm_Formalism_FourierDecayAlt_P_CutSE_sl_hasFDerivAt
import Theorems.hex_2e.hex_19.Thm_Formalism_FourierDecayAlt_P_CutSE_seven_derivatives_preserve_compact
import Theorems.hex_0a.hex_be.Thm_Formalism_FourierDecayAlt_P_CutSE_norm_fs_self
import Theorems.hex_b1.hex_44.Thm_Formalism_FourierDecayAlt_P_CutSE_norm_hsInner_self
import Theorems.hex_a2.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutSE_pt_sob
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_43.hex_af.Thm_Formalism_FourierDecayAlt_P5_HerC_int_lc
import Theorems.hex_89.hex_7c.Thm_Formalism_FourierDecayAlt_P5_HerD_norm_pairAt_selfI
import Theorems.hex_6e.hex_2e.Thm_Formalism_FourierDecayAlt_P5_HerD_wtI_measurable
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_f7.hex_a3.Thm_Formalism_FourierDecayAlt_P5_sfinite_of_isHaarOn
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_03.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutSE_glue_succ_update_eq
import Theorems.hex_75.hex_65.Thm_Formalism_FourierDecayAlt_P_CutSE_omX_update_any
import Theorems.hex_25.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutSE_pairAt_hasFDerivAt
import Theorems.hex_e6.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutSE_pairAt_off
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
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
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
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
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp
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
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hS : JSSob2) (hM : JSMeas) (X : ActualOps k r z z' π π') (μ : Measure (Mt k r))
    (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (l : Fin r) (c : Fin r → ℂ) (Φ : RadSp k r z z' π π')
    (hΦ : Φ ∈ lcSub k r z z' π π') (t0 : ℂ) (ht0 : t0 ≠ 0)
    (hloc : ∀ i : Fin 7, ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, ∀ t ∈ Metric.ball t0 ε,
      LevelSquareIntegrable μ l.succ (wd7 X l Φ i) (Function.update c l t) ∧ ‖fs μ l (wd7 X l Φ i) (wd7 X l Φ i) c t‖ ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : Cf r l.succ → ℝ, Integrable F ∧
      ∀ t ∈ Metric.ball t0 ε, ∀ c' : Cf r l.succ,
        ‖wtI l.succ c' * pairAt μ Φ Φ (glue l.succ (Function.update c l t) c')‖ ≤ F c' := by
  have : SFinite μ := sfinite_of_isHaarOn _ μ hμ
  choose ε hε M hMb using hloc
  set ε0 := Finset.univ.inf' Finset.univ_nonempty ε with hε0def
  have hε0 : 0 < ε0 := (Finset.lt_inf'_iff _).2 fun i _ => hε i
  have hε0i : ∀ i, ε0 ≤ ε i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have ht0n : 0 < ‖t0‖ := norm_pos_iff.2 ht0
  set δ : ℝ := min (‖t0‖ / 4) (ε0 / 4) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ ‖t0‖ / 4 := min_le_left _ _
  have hδ2 : δ ≤ ε0 / 4 := min_le_right _ _
  set B' := Metric.closedBall t0 (2 * δ) with hB'
  have hB : ∀ s ∈ B', s ≠ 0 := by
    intro s hs h0
    rw [h0, Metric.mem_closedBall, dist_zero_left] at hs
    linarith
  have hBε : ∀ s ∈ B', ∀ i, s ∈ Metric.ball t0 (ε i) := by
    intro s hs i
    rw [Metric.mem_closedBall] at hs
    rw [Metric.mem_ball]
    linarith [hε0i i]
  obtain ⟨K, hK0, hK⟩ := pt_sob (k := k) (r := r) (z := z) (z' := z') (π := π) (π' := π') hS t0 δ hδ hB
  have hwlc := seven_derivatives_preserve_compact X l hΦ

  set P : Fin 7 → ℂ × Cf r l.succ → ℂ := fun i q =>
    pairAt μ (wd7 X l Φ i) (wd7 X l Φ i) (glue l.succ (Function.update c l q.1) q.2) with hPdef
  have hPm : ∀ i, StronglyMeasurable (P i) := fun i =>
    (hM k r z z' Wp Wq π π' l c (wd7 X l Φ i) (wd7 X l Φ i)).stronglyMeasurable.integral_prod_right'
  have hPcont : ∀ i c', ContinuousOn (fun s => ‖P i (s, c')‖) B' := by
    intro i c' s hs
    simp only [hPdef, glue_succ_update_eq]
    by_cases hyO : Function.update (glue l.succ c c') l s ∈ OmX r
    · exact ((pairAt_hasFDerivAt X μ hμ l _ _ (hwlc i) (hwlc i) _ (hB s hs) hyO).continuousAt.norm).continuousWithinAt
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s' _ => ?_) ?_
      · rw [pairAt_off _ _ _ _ (omX_update_any _ l (hB s hs) hyO s'), norm_zero]
      · rw [pairAt_off _ _ _ _ hyO, norm_zero]
  have hPint : ∀ i c', IntegrableOn (fun s => ‖P i (s, c')‖) B' := fun i c' =>
    (hPcont i c').integrableOn_compact (isCompact_closedBall _ _)
  set F : Cf r l.succ → ℝ := fun c' => 4 * K * (‖wtI l.succ c'‖ * ∑ i, ∫ s in B', ‖P i (s, c')‖) with hF
  have hS0 : ∀ c', 0 ≤ ∑ i, ∫ s in B', ‖P i (s, c')‖ := fun c' =>
    Finset.sum_nonneg fun i _ => setIntegral_nonneg measurableSet_closedBall fun s _ => norm_nonneg _
  have hF0 : ∀ c', 0 ≤ F c' := fun c' => by
    have := hS0 c'
    simp only [hF]
    positivity
  refine ⟨δ, hδ, F, ?_, ?_⟩
  ·
    have hFm : Measurable F := by
      simp only [hF]
      refine measurable_const.mul ((wtI_measurable l.succ).norm.mul (Finset.measurable_sum _ fun i _ => ?_))
      exact ((hPm i).norm.integral_prod_left (μ := volume.restrict B')).measurable
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    have hper : ∀ c', ENNReal.ofReal (F c') = ENNReal.ofReal (4 * K) *
        ∑ i, ∫⁻ s in B', ENNReal.ofReal ‖wtI l.succ c' * P i (s, c')‖ := by
      intro c'
      simp only [hF]
      rw [ENNReal.ofReal_mul (by positivity), Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (norm_nonneg _)
          (setIntegral_nonneg measurableSet_closedBall fun s _ => norm_nonneg _)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hPint i c').const_mul _)
        (Eventually.of_forall fun _ => by positivity)]
      simp only [norm_mul]
    have hswap : ∀ i, ∫⁻ c', ∫⁻ s in B', ENNReal.ofReal ‖wtI l.succ c' * P i (s, c')‖ =
        ∫⁻ s in B', ∫⁻ c', ENNReal.ofReal ‖wtI l.succ c' * P i (s, c')‖ := by
      intro i
      refine lintegral_lintegral_swap ?_
      have hm : Measurable (fun q : Cf r l.succ × ℂ => ENNReal.ofReal ‖wtI l.succ q.1 * P i (q.2, q.1)‖) :=
        ENNReal.measurable_ofReal.comp
          (((wtI_measurable l.succ).comp measurable_fst).mul ((hPm i).measurable.comp measurable_swap)).norm
      exact hm.aemeasurable
    have hinner : ∀ i, ∀ s ∈ B', ∫⁻ c', ENNReal.ofReal ‖wtI l.succ c' * P i (s, c')‖ ≤ ENNReal.ofReal (M i) := by
      intro i s hs
      have hL := (hMb i s (hBε s hs i)).1
      rw [← ofReal_integral_eq_lintegral_ofReal hL.norm (Eventually.of_forall fun _ => norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← norm_fs_self]
      exact (hMb i s (hBε s hs i)).2
    calc ∫⁻ c', ENNReal.ofReal (F c') = ENNReal.ofReal (4 * K) *
          ∑ i, ∫⁻ s in B', ∫⁻ c', ENNReal.ofReal ‖wtI l.succ c' * P i (s, c')‖ := by
          simp_rw [hper]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [lintegral_finsetSum']
          · exact Finset.sum_congr rfl fun i _ => hswap i
          · intro i _
            exact ((ENNReal.measurable_ofReal.comp (((wtI_measurable l.succ).comp measurable_fst).mul
              ((hPm i).measurable.comp measurable_swap)).norm).lintegral_prod_right'
                (ν := volume.restrict B')).aemeasurable
      _ ≤ ENNReal.ofReal (4 * K) * ∑ i, ∫⁻ s in B', ENNReal.ofReal (M i) := by
          exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ =>
            setLIntegral_mono' measurableSet_closedBall fun s hs => hinner i s hs)
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun i _ => ?_)
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  ·
    intro t ht c'
    rw [glue_succ_update_eq, norm_mul]
    set y := glue l.succ c c' with hy
    by_cases hyO : Function.update y l t ∈ OmX r
    swap
    · rw [pairAt_off _ _ _ _ hyO, norm_zero, mul_zero]; exact hF0 c'
    have hP : ‖pairAt μ Φ Φ (Function.update y l t)‖ ≤ 4 * K * ∑ i, ∫ s in B', ‖P i (s, c')‖ := by
      have hx_int : ∀ Ξ ∈ lcSub k r z z' π π', ∀ s, Integrable (fun x : Mt k r =>
          ‖hsVecR ((Ξ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of x))‖ ^ 2) μ := by
        intro Ξ hΞ s
        have := (int_lc μ hμ hΞ hΞ (Function.update y l s)).norm
        simpa only [norm_hsInner_self] using this
      have hpair : ∀ Ξ : RadSp k r z z' π π', ∀ s, ‖pairAt μ Ξ Ξ (Function.update y l s)‖ =
          ∫ x, ‖hsVecR ((Ξ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of x))‖ ^ 2 ∂μ := by
        intro Ξ s; rw [norm_pairAt_selfI]; simp only [norm_hsInner_self]
      have hPy : ∀ i s, ‖P i (s, c')‖ = ‖pairAt μ (wd7 X l Φ i) (wd7 X l Φ i) (Function.update y l s)‖ := by
        intro i s; simp only [hPdef, glue_succ_update_eq, hy]
      have hsint : ∀ x : Mt k r, IntegrableOn (fun s => 4 * ∑ i, ‖hsVecR ((wd7 X l Φ i : Fn k r (Wq →L[ℂ] Wp))
          (Function.update y l s) (Matrix.of x))‖ ^ 2) B' := fun x =>
        (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => fun s hs =>
          ((sl_hasFDerivAt X l (wd7 X l Φ i) y (Matrix.of x) (hB s hs)).continuousAt.norm.pow 2).continuousWithinAt)
          ).integrableOn_compact (isCompact_closedBall _ _)
      have hmeas : Measurable (fun q : Mt k r × ℂ => ENNReal.ofReal (4 * ∑ i, ‖hsVecR ((wd7 X l Φ i :
          Fn k r (Wq →L[ℂ] Wp)) (Function.update y l q.2) (Matrix.of q.1))‖ ^ 2)) := by
        refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_))
        have hm := hM k r z z' Wp Wq π π' l c (wd7 X l Φ i) (wd7 X l Φ i)
        have hc : Measurable (fun q : Mt k r × ℂ => (((q.2, c') : ℂ × Cf r l.succ), q.1)) := by fun_prop
        have e : (fun q : Mt k r × ℂ => ‖hsVecR ((wd7 X l Φ i : Fn k r (Wq →L[ℂ] Wp))
            (Function.update y l q.2) (Matrix.of q.1))‖ ^ 2) = fun q => ‖B.hsInner
              ((wd7 X l Φ i : Fn k r (Wq →L[ℂ] Wp)) (glue l.succ (Function.update c l q.2) c') (Matrix.of q.1))
              ((wd7 X l Φ i : Fn k r (Wq →L[ℂ] Wp)) (glue l.succ (Function.update c l q.2) c') (Matrix.of q.1))‖ := by
          funext q; rw [glue_succ_update_eq, norm_hsInner_self]
        rw [e]
        exact (hm.comp hc).norm
      have hinner : ∀ s, ∫⁻ x, ENNReal.ofReal (4 * ∑ i, ‖hsVecR ((wd7 X l Φ i : Fn k r (Wq →L[ℂ] Wp))
          (Function.update y l s) (Matrix.of x))‖ ^ 2) ∂μ = ENNReal.ofReal (4 * ∑ i, ‖P i (s, c')‖) := by
        intro s
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_finsetSum _ fun i _ => hx_int _ (hwlc i) s).const_mul 4)
          (Eventually.of_forall fun _ => by positivity)]
        congr 1
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hx_int _ (hwlc i) s]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hPy, hpair]
      have hRHS0 : 0 ≤ 4 * K * ∑ i, ∫ s in B', ‖P i (s, c')‖ := by
        have := hS0 c'
        positivity
      rw [← ENNReal.ofReal_le_ofReal_iff hRHS0, hpair Φ t,
        ofReal_integral_eq_lintegral_ofReal (hx_int Φ hΦ t) (Eventually.of_forall fun _ => by positivity)]
      calc ∫⁻ x, ENNReal.ofReal (‖hsVecR ((Φ : Fn k r (Wq →L[ℂ] Wp)) (Function.update y l t) (Matrix.of x))‖ ^ 2) ∂μ
          ≤ ∫⁻ x, (ENNReal.ofReal K * ∫⁻ s in B', ENNReal.ofReal (4 * ∑ i, ‖hsVecR ((wd7 X l Φ i :
              Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of x))‖ ^ 2)) ∂μ := by
            refine lintegral_mono fun x => ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (hsint x) (Eventually.of_forall fun _ => by positivity),
              ← ENNReal.ofReal_mul hK0]
            exact ENNReal.ofReal_le_ofReal (hK X l Φ y (Matrix.of x) t ht)
        _ = ENNReal.ofReal K * ∫⁻ s in B', ∫⁻ x, ENNReal.ofReal (4 * ∑ i, ‖hsVecR ((wd7 X l Φ i :
              Fn k r (Wq →L[ℂ] Wp)) (Function.update y l s) (Matrix.of x))‖ ^ 2) ∂μ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            exact lintegral_lintegral_swap hmeas.aemeasurable
        _ = ENNReal.ofReal K * ∫⁻ s in B', ENNReal.ofReal (4 * ∑ i, ‖P i (s, c')‖) := by
            simp_rw [hinner]
        _ = ENNReal.ofReal (4 * K * ∑ i, ∫ s in B', ‖P i (s, c')‖) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              ((integrable_finsetSum _ fun i _ => hPint i c').const_mul 4)
              (Eventually.of_forall fun _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => norm_nonneg _)),
              ← ENNReal.ofReal_mul hK0]
            congr 1
            rw [integral_const_mul, integral_finsetSum _ fun i _ => hPint i c']
            ring
    calc ‖wtI l.succ c'‖ * ‖pairAt μ Φ Φ (Function.update y l t)‖
        ≤ ‖wtI l.succ c'‖ * (4 * K * ∑ i, ∫ s in B', ‖P i (s, c')‖) :=
          mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = F c' := by simp only [hF]; ring
end Formalism.FourierDecayAlt.P.CutSE
