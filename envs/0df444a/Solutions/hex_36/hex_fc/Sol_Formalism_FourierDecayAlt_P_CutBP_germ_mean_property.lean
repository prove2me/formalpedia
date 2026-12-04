-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.germ_mean_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:43.747378+00:00
-- url     : https://prove2.me/submissions/fa04c1e7-5297-426e-a97a-45c1b109fd3e

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_80.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AverageOne
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
import Theorems.hex_16.hex_26.Thm_Formalism_FourierDecayAlt_P_CutBP_meanInf_le_limsup
import Theorems.hex_73.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutBP_dual_sub_span
import Theorems.hex_fe.hex_fb.Thm_Formalism_FourierDecayAlt_P_CutBP_inDual_neg
import Theorems.hex_31.hex_62.Thm_Formalism_FourierDecayAlt_P_CutBP_pdDual_of_pdOn
import Theorems.hex_6d.hex_de.Thm_Formalism_FourierDecayAlt_P_CutBP_inner_uL_uL
import Theorems.hex_ce.hex_06.Thm_Formalism_FourierDecayAlt_P_CutBP_inner_uL_aL
import Theorems.hex_74.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutBP_inner_aL_aL
import Theorems.hex_04.hex_9d.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_uL_le
import Theorems.hex_4e.hex_5a.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_aL_le
import Theorems.hex_4d.hex_91.Thm_Formalism_FourierDecayAlt_P_CutBP_enn_nnnorm
import Theorems.hex_8a.hex_ab.Thm_Formalism_FourierDecayAlt_P_CutBP_limsup_link
import Theorems.hex_1e.hex_16.Thm_Formalism_FourierDecayAlt_P_CutBP_tendsto_inv_shift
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
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_ec.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBK_GermBlockL2_propG
import Theorems.hex_3a.hex_fb.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_propG
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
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
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_1e.hex_78.Thm_Formalism_FourierDecayAlt_P_invariantMeanExists
import Theorems.hex_ea.hex_45.Thm_Formalism_FourierDecayAlt_P_mean_split_identity
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_21.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_enn_nnnorm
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
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.crystallineComparison Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : PropGMean := by
  intro H _ _ _ s β ε' η ut bt SS κ₁ κ₂ E Nk hs hκ₂ hκ hη hGD hpsi hNk hE
  have hmem : () ∈ ({()} : Finset Unit) := Finset.mem_singleton_self _
  obtain ⟨hb, -, ⟨B', hB'⟩, hlim⟩ := PBK.GermD.propG hGD
  have hbz : MemLp (PBK.bz s bt) 2 volume := (hb () hmem).1
  have hsq : Integrable (fun z => ‖PBK.bz s bt z‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hbz.1).1 hbz
  have hae : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simp [measure_singleton]
  have hEae : (fun z => κ₂ * ‖PBK.bz s bt z‖ ^ 2) =ᵐ[volume] E := by
    filter_upwards [hae] with z hz
    exact (hE z hz).symm
  have hEint : Integrable E := (hsq.const_mul κ₂).congr hEae
  refine ⟨hEint, fun ω₁ ω₂ hω => ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos

  set Nh : ℂ → ℂ := fun σ => PBK.Nhat s β (fun _ => bt) σ () () with hNh
  have hT : ∀ σ : ℂ, (Real.pi⁻¹ : ℂ) * (∫ z, P5.fsv σ z * (E z : ℂ)) =
      ((κ₂ / Real.pi : ℝ) : ℂ) * Nh (η * σ) := by
    intro σ
    have e0 : Nh (η * σ) = ∫ z, G.psi β (η * σ * z) • ⟪PBK.bz s bt z, PBK.bz s bt z⟫_ℂ := rfl
    have e1 : (∫ z, P5.fsv σ z * (E z : ℂ)) =
        (κ₂ : ℂ) * ∫ z, G.psi β (η * σ * z) • ⟪PBK.bz s bt z, PBK.bz s bt z⟫_ℂ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      have hin : ⟪PBK.bz s bt z, PBK.bz s bt z⟫_ℂ = ((‖PBK.bz s bt z‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hE z hz, hpsi, hin, smul_eq_mul]
      push_cast
      ring
    rw [e1, e0]
    push_cast
    ring

  set La := Submodule.span ℤ (Set.range (TBBx5.lp_b ω₁ ω₂ hω)) with hLa
  set Λs := Submodule.span ℤ (Set.range (bD La)) with hΛs
  obtain ⟨LIM, hLIM⟩ := Formalism.FourierDecayAlt.P.invariantMeanExists 1 Λs
  set X : V 1 → ℂ := fun y => 2 * Real.pi * Complex.I * y 0 with hX
  have hXadd : ∀ y y' : V 1, X (y + y') = X y + X y' := by
    intro y y'
    simp only [hX, Pi.add_apply]
    ring
  have hXt : Tendsto X (atInfAll 1) (cocompact ℂ) := by
    have hn0 : Tendsto (fun y : V 1 => ‖y 0‖) (atInfAll 1) atTop := by
      unfold atInfAll
      exact tendsto_iInf' 0 tendsto_comap
    have hn : Tendsto (fun y : V 1 => ‖X y‖) (atInfAll 1) atTop := by
      have e : (fun y : V 1 => ‖X y‖) = fun y => (2 * Real.pi) * ‖y 0‖ := by
        funext y
        simp only [hX, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi,
          Complex.norm_ofNat, mul_one]
      rw [e]
      exact hn0.const_mul_atTop (by positivity)
    refine (Filter.hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hn.eventually_gt_atTop R] with x hx hxK
    have := hR hxK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hne : ∀ c : ℂ, ∀ᶠ y in atInfAll 1, X y + c ≠ 0 := by
    intro c
    filter_upwards [hXt (isCompact_singleton (x := -c)).compl_mem_cocompact] with y hy
    exact fun e => hy (Set.mem_singleton_iff.2 (eq_neg_of_add_eq_zero_left e))
  have hne0 : ∀ᶠ y in atInfAll 1, X y ≠ 0 := by
    filter_upwards [hne 0] with y hy
    simpa using hy
  set a : V 1 → Lp H 2 (volume : Measure ℂ) := fun y => aL hGD (X y) with ha
  set u : V 1 → Lp H 2 (volume : Measure ℂ) := fun y => uL hGD (X y) with hu
  set r : V 1 → Lp H 2 (volume : Measure ℂ) := fun y => u y - a y with hr
  have hau : ∀ y, a y + r y = u y := fun y => by simp only [hr]; abel
  have hBa : ∀ y, ‖a y‖ ≤ √B' := fun y => norm_aL_le hGD (fun x hx => hB' () hmem x hx) (X y)
  have hBu : ∀ y, ‖u y‖ ≤ √SS := fun y => norm_uL_le hGD (X y)
  have hbnd : ∀ y, ‖a y‖ ≤ √SS + √B' ∧ ‖r y‖ ≤ √SS + √B' := by
    intro y
    refine ⟨(hBa y).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)), ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hBu y) (hBa y))
  set Nh' : V 1 → ℂ := fun σ => Nh (X σ) with hNh'
  have hAA : ∀ σ ∈ Λs.toAddSubgroup, Tendsto (fun x => ⟪a x, a (x + σ)⟫_ℂ) (atInfAll 1) (𝓝 (Nh' σ)) := by
    intro σ _
    refine ((hlim () hmem () hmem (X σ)).1.comp hXt).congr' ?_
    filter_upwards [hne0, hne (X σ)] with y h1 h2
    simp only [Function.comp_apply, ha, hXadd]
    exact (inner_aL_aL hGD h1 h2).symm
  have hAR : ∀ σ ∈ Λs.toAddSubgroup, Tendsto (fun x => ⟪a x, r (x + σ)⟫_ℂ) (atInfAll 1) (𝓝 0) := by
    intro σ _
    have h3 := ((hlim () hmem () hmem (X σ)).2.2.comp hXt)
    have h1 := ((hlim () hmem () hmem (X σ)).1.comp hXt)
    rw [← sub_self (Nh' σ)]
    refine (h3.sub h1).congr' ?_
    filter_upwards [hne0, hne (X σ)] with y hy1 hy2
    simp only [Function.comp_apply, hr, ha, hu, hXadd, inner_sub_right]
    rw [← inner_aL_aL hGD hy1 hy2, ← inner_uL_aL hGD hy2 hy1, inner_conj_symm]
  have hRA : ∀ σ ∈ Λs.toAddSubgroup, Tendsto (fun x => ⟪r x, a (x + σ)⟫_ℂ) (atInfAll 1) (𝓝 0) := by
    intro σ _
    have h2 := ((hlim () hmem () hmem (X σ)).2.1.comp hXt)
    have h1 := ((hlim () hmem () hmem (X σ)).1.comp hXt)
    rw [← sub_self (Nh' σ)]
    refine (h2.sub h1).congr' ?_
    filter_upwards [hne0, hne (X σ)] with y hy1 hy2
    simp only [Function.comp_apply, hr, ha, hu, hXadd, inner_sub_left]
    rw [← inner_aL_aL hGD hy1 hy2, ← inner_uL_aL hGD hy1 hy2]
  obtain ⟨hsplit, hpd⟩ := Formalism.FourierDecayAlt.P.mean_split_identity 1 Λs.toAddSubgroup LIM (Lp H 2 (volume : Measure ℂ)) a r
    Nh' (√SS + √B') hLIM hbnd hAA hAR hRA
  set A0 : V 1 → ℂ := fun σ => LIM (fun x : Λs.toAddSubgroup => ⟪r x, r ((x : V 1) + σ)⟫_ℂ) with hA0

  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := TBBx5.lp_ne
  have hη0 : η ≠ 0 := by rcases hη with h | h <;> simp [h]
  set φ : ℂ → V 1 := fun σ => fun _ => η * σ / (2 * Real.pi * Complex.I) with hφ
  have hXφ : ∀ σ, X (φ σ) = η * σ := by
    intro σ
    simp only [hX, hφ]
    field_simp
  have hφmem : ∀ σ, TBB.InDual ω₁ ω₂ σ → φ σ ∈ Λs := by
    intro σ hσ
    refine dual_sub_span La (φ σ) ((TBBx5.lp_dual ω₁ ω₂ hω (φ σ)).2 ?_)
    have e : 2 * Real.pi * Complex.I * φ σ 0 = η * σ := hXφ σ
    rw [e]
    rcases hη with h | h
    · simpa [h] using hσ
    · simpa [h] using inDual_neg hσ
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have := congrFun hxy 0
    simp only [hφ] at this
    have := (div_left_inj' h2pi).1 this
    exact mul_left_cancel₀ hη0 this
  have hφlin : ∀ x y, φ (x - y) = φ x - φ y := by
    intro x y
    funext i
    simp only [hφ, Pi.sub_apply]
    ring
  have hc0 : 0 ≤ κ₂ / Real.pi := div_nonneg hκ₂ hpi.le
  refine ⟨fun σ => ((κ₂ / Real.pi : ℝ) : ℂ) * A0 (φ σ),
    pdDual_of_pdOn ω₁ ω₂ (Λs.toAddSubgroup : Set (V 1)) A0 hpd φ hφinj hφlin hφmem _ hc0, fun σ hσ => ?_⟩

  have hΛφ : φ σ ∈ Λs.toAddSubgroup := hφmem σ hσ
  have hLg := hsplit (φ σ) hΛφ
  simp_rw [hau] at hLg
  set g : Λs.toAddSubgroup → ℂ := fun x => ⟪u x, u ((x : V 1) + φ σ)⟫_ℂ with hg
  have hgB : Bdd g := ⟨√SS * √SS, fun x => (norm_inner_le_norm _ _).trans
    (mul_le_mul (hBu _) (hBu _) (norm_nonneg _) (Real.sqrt_nonneg _))⟩
  have hmean := meanInf_le_limsup Λs.toAddSubgroup LIM hLIM g hgB
  have hsum : (Real.pi⁻¹ : ℂ) * (∫ z, P5.fsv σ z * (E z : ℂ)) + ((κ₂ / Real.pi : ℝ) : ℂ) * A0 (φ σ) =
      ((κ₂ / Real.pi : ℝ) : ℂ) * LIM g := by
    rw [hT σ, hLg, ← hXφ σ]
    ring
  rw [hsum, enn_nnnorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0,
    ENNReal.ofReal_mul hc0, ← enn_nnnorm]

  have hκ₁ : 0 ≤ κ₁ := by
    have := hκ₂.trans hκ
    exact nonneg_of_mul_nonneg_right (by linarith) hpi
  have hcle : ENNReal.ofReal (κ₂ / Real.pi) ≤ ENNReal.ofReal κ₁ :=
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpi).2 (by linarith))
  set F : Filter Λs.toAddSubgroup := Filter.comap (fun x : Λs.toAddSubgroup => (x : V 1)) (atInfAll 1) with hF
  have hXtF : Tendsto (fun x : Λs.toAddSubgroup => X x) F (cocompact ℂ) := hXt.comp tendsto_comap
  have hneF : ∀ c : ℂ, ∀ᶠ x : Λs.toAddSubgroup in F, X x + c ≠ 0 := fun c => tendsto_comap.eventually (hne c)
  set δ : ℂ := if η = 1 then 0 else -σ with hδ
  have hlink : ∀ᶠ x : Λs.toAddSubgroup in F, ‖Nk ((X x + δ)⁻¹) (((X x + δ)⁻¹)⁻¹ + σ)⁻¹‖ = κ₁ * ‖g x‖ := by
    filter_upwards [hneF δ, hneF (δ + σ), hneF 0, hneF (η * σ)] with x h1 h2 h3 h4
    rw [inv_inv]
    have h3' : X x ≠ 0 := by simpa using h3
    rw [hNk _ _ (inv_ne_zero h1) (inv_ne_zero (by rwa [add_assoc])), inv_inv, inv_inv]
    congr 1
    simp only [hg, hu]
    rw [hXadd, hXφ σ]
    rcases hη with h | h
    · have hd : δ = 0 := by simp [hδ, h]
      simp only [hd, add_zero, h, one_mul]
      rw [inner_uL_uL hGD h3' (by simpa [h] using h4)]
    · have hd : δ = -σ := by rw [hδ, if_neg (by rw [h]; norm_num)]
      simp only [hd, h, neg_one_mul, neg_add_cancel_right]
      have h4' : X x + -σ ≠ 0 := by simpa [h] using h4
      rw [← sub_eq_add_neg, ← inner_uL_uL hGD (by rwa [sub_eq_add_neg]) h3', sub_eq_add_neg, norm_inner_symm]
  have hfin := limsup_link g (fun x => (X x + δ)⁻¹) Nk σ κ₁ hκ₁ (tendsto_inv_shift _ δ hXtF) hlink
  calc ENNReal.ofReal (κ₂ / Real.pi) * (‖LIM g‖₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal κ₁ * limsup (fun x => (‖g x‖₊ : ℝ≥0∞)) F := mul_le_mul' hcle hmean
    _ ≤ _ := hfin
end Formalism.FourierDecayAlt.P.CutBP
