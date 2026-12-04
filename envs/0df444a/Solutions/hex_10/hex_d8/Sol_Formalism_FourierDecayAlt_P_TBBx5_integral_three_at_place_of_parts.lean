-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.integral_three_at_place_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:59:54.712996+00:00
-- url     : https://prove2.me/submissions/7a8d2cfe-f06e-413c-a7dc-6ac51fac9644

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_69.hex_62.Thm_Formalism_FourierDecayAlt_P_TBBx5_form_cs
import Theorems.hex_9b.hex_a0.Thm_Formalism_FourierDecayAlt_P_TBBx5_form_re_nonneg
import Theorems.hex_d7.hex_ec.Thm_Formalism_FourierDecayAlt_P_TBBx5_normC_plusW
import Theorems.hex_81.hex_61.Thm_Formalism_FourierDecayAlt_P_TBBx5_normC_minusW
import Theorems.hex_f1.hex_ee.Thm_Formalism_FourierDecayAlt_P_TBBx5_normC_pos
import Theorems.hex_ff.hex_bc.Thm_Formalism_FourierDecayAlt_P_TBBx5_prod_map_pos
import Theorems.hex_f1.hex_15.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_self
import Theorems.hex_11.hex_a7.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_plusW
import Theorems.hex_0e.hex_66.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_minusW
import Theorems.hex_d8.hex_00.Thm_Formalism_FourierDecayAlt_P_TBBx5_ysOf_mem
import Theorems.hex_4e.hex_d7.Thm_Formalism_FourierDecayAlt_P_TBBx5_scal_cs
import Theorems.hex_c5.hex_d5.Thm_Formalism_FourierDecayAlt_P_TBBx5_sqrt_mul_le_max
import Theorems.hex_80.hex_1e.Thm_Formalism_FourierDecayAlt_P_TBBx5_mn_pick
import Theorems.hex_06.hex_69.Thm_Formalism_FourierDecayAlt_P_TBBx5_sum_le_max
import Theorems.hex_8b.hex_cb.Thm_Formalism_FourierDecayAlt_P_TBBx5_weighted_auxiliary_norm_nonneg
import Theorems.hex_bd.hex_d8.Thm_Formalism_FourierDecayAlt_P_TBBx5_wv_np
import Theorems.hex_1e.hex_5e.Thm_Formalism_FourierDecayAlt_P_TBBx5_wv_ew
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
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
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_cd.hex_da.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_fp
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_f2.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBL_ae_ne_zero_complex
import Theorems.hex_2e.hex_ca.Thm_Formalism_FourierDecayAlt_P_PBL_nv_mono
import Theorems.hex_6f.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBL_onOld_id
import Theorems.hex_12.hex_50.Thm_Formalism_FourierDecayAlt_P_PBL_slv_nv
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_c9.hex_e7.Thm_Formalism_FourierDecayAlt_P_TBBx1_isExt_self
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (hA : P5.ThmPActual) (hPS : KB.PStd) (hVI : KB.VIso) (hSS : KB.SizeStd) (hDW : KB.DegWave)
    (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (Λ : ℝ) (K N : ℕ)
    (Cb : ℝ) (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hpos : FormNonneg p) (hF : KB.CptCoef p.T.base F)
    (hnn : ∀ y, 0 < nn y) (hgrid : WaveGrid p nn Y Λ K N) : TBB.KernelFourierIntegralBound p nn F Y Λ K N := by
  intro j hj h hh w hw hN s
  obtain ⟨grid, hinj, hY, hcut, hsum⟩ := hgrid j hj w hw hN
  simp only [ysOf] at hsum hcut
  set A := C.nAux P.k P.r 0 (fun _ _ => 1) 1 h with hAdef
  have hA0 : 0 ≤ A := weighted_auxiliary_norm_nonneg P j hj h hh
  set n := TBB.normC nn w with hndef
  have hn : 0 < n := normC_pos nn hnn w
  have hα : 0 ≤ A / n := div_nonneg hA0 hn.le
  set x := KB.slv p.T F j hj w h hh.2 with hxdef
  obtain ⟨φ, -, -, hφ, hφs⟩ := hPS hA Wp Wq P p F j hj w h h hh hh Cb hCb hF hw.1

  have hint : ∫ c : ℂ, P5.fsv s c * TBB.NP p nn F (j + 1) w (h ++ [(1, c)]) (h ++ [(1, c)]) =
      ((A / n : ℝ) : ℂ) * p.form j hj w (KB.waveG (p.T.bs j) s w x) x := by
    rw [← hφs s, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [PBL.ae_ne_zero_complex] with c hc
    rw [← wv_np p nn F j hj h hh w c, ← hφ c hc]
    ring
  set I := ‖∫ c : ℂ, P5.fsv s c * TBB.NP p nn F (j + 1) w (h ++ [(1, c)]) (h ++ [(1, c)])‖ with hIdef
  have hI : I = A / n * ‖p.form j hj w (KB.waveG (p.T.bs j) s w x) x‖ := by
    rw [hIdef, hint, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]

  have hEnn : ∀ w' : List C.Letter, KB.CutWord P p.l0 w' → 0 ≤ TBB.Ew p nn F j w' h := by
    intro w' hw'
    rw [wv_ew p nn F j hj w' h hh]
    obtain ⟨ε, hε, hxa⟩ := PBL.slv_nv p hF j hj w' h hh
    exact mul_nonneg (div_nonneg hA0 (normC_pos nn hnn w').le) (form_re_nonneg p hpos j hj w' hw' hε _ hxa)

  have c1 : I ≤ TBB.Ew p nn F j w h := by
    obtain ⟨ε, hε, hx⟩ := PBL.slv_nv p hF j hj w h hh
    obtain ⟨hVn, hVeq⟩ := hVI hA Wp Wq P p j hj w hw.1 s x x ε hε hx hx
    have hcs := form_cs p hpos j hj w hw.1 hε (KB.waveG (p.T.bs j) s w x) x hVn hx
    rw [hVeq] at hcs
    have hf := form_re_nonneg p hpos j hj w hw.1 hε x hx
    have key := scal_cs (A / n) (A / n) (A / n) ‖p.form j hj w (KB.waveG (p.T.bs j) s w x) x‖ 1 1 1
      (p.form j hj w x x).re (p.form j hj w x x).re hα (by ring) hα hα one_pos one_pos one_pos (norm_nonneg _)
      hf hf (by rw [mul_one]; exact hcs)
    rw [hI, wv_ew p nn F j hj w h hh]
    refine key.trans (le_of_eq ?_)
    simp only [mul_one, div_one, Real.sqrt_one, one_mul]
    exact Real.sqrt_mul_self (mul_nonneg hα hf)

  have hdeg := hDW Wp Wq P p F j hj w h h hh hh K grid s LinearMap.id (fun ε x hx => hx) hF hinj
  simp only [PBL.onOld_id] at hdeg
  simp only [LinearMap.id_coe, id] at hdeg
  have hper : ∀ m : Fin K → Fin (2 * j + 1),
      (A / n) * ‖KB.pairJ (p.form j hj w) (List.ofFn fun a => grid a (m a))
          (KB.waveG (p.T.bs j) s (KB.plusW (List.ofFn fun a => grid a (m a)) w)
            (KB.slv p.T F j hj (KB.plusW (List.ofFn fun a => grid a (m a)) w) h hh.2))
          (KB.slv p.T F j hj (KB.minusW (List.ofFn fun a => grid a (m a)) w) h hh.2)‖ ≤
        Real.sqrt (((List.ofFn fun a => grid a (m a)).map nn).prod *
          ((List.ofFn fun a => grid a (m a)).map fun y => nn (y + 1)).prod /
          ((List.ofFn fun a => grid a (m a)).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod) *
        max (TBB.Ew p nn F j (KB.plusW (List.ofFn fun a => grid a (m a)) w) h)
          (TBB.Ew p nn F j (KB.minusW (List.ofFn fun a => grid a (m a)) w) h) := by
    intro m
    set ys := List.ofFn fun a => grid a (m a) with hys
    obtain ⟨hqpos, hSSm⟩ := hSS hA Wp Wq P p j hj w ys (hcut m).1 (hcut m).2.1 (hcut m).2.2
    obtain ⟨ε₁, hε₁, hx⟩ := PBL.slv_nv p hF j hj (KB.plusW ys w) h hh
    obtain ⟨ε₂, hε₂, hx'⟩ := PBL.slv_nv p hF j hj (KB.minusW ys w) h hh
    obtain ⟨hVn, hVeq⟩ := hVI hA Wp Wq P p j hj (KB.plusW ys w) (hcut m).1 s _ _ ε₁ hε₁ hx hx
    have hxm := PBL.nv_mono hVn (min_le_left ε₁ ε₂)
    have hx'm := PBL.nv_mono hx' (min_le_right ε₁ ε₂)
    have hcs := hSSm _ _ _ (lt_min hε₁ hε₂) hxm hx'm
    rw [hVeq] at hcs
    set fp := (p.form j hj (KB.plusW ys w) (KB.slv p.T F j hj (KB.plusW ys w) h hh.2)
      (KB.slv p.T F j hj (KB.plusW ys w) h hh.2)).re with hfp
    set fm := (p.form j hj (KB.minusW ys w) (KB.slv p.T F j hj (KB.minusW ys w) h hh.2)
      (KB.slv p.T F j hj (KB.minusW ys w) h hh.2)).re with hfm
    have hf : 0 ≤ fp := form_re_nonneg p hpos j hj _ (hcut m).1 hε₁ _ hx
    have hf' : 0 ≤ fm := form_re_nonneg p hpos j hj _ (hcut m).2.1 hε₂ _ hx'
    have hq : 0 < (ys.map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod := by
      refine List.prod_pos fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact hqpos y hy
    have hQ₁ := prod_map_pos nn hnn ys
    have hQ₂ := prod_map_pos (fun y => nn (y + 1)) (fun y => hnn _) ys
    have key := scal_cs (A / n) (A / n) (A / n) _ _ _ _ fp fm hα (by ring) hα hα hq hQ₁ hQ₂ (norm_nonneg _)
      hf hf' hcs
    refine key.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [wv_ew p nn F j hj _ h hh, wv_ew p nn F j hj _ h hh, normC_plusW, normC_minusW, ← hfp, ← hfm]
    have e₁ : A / n * fp / (ys.map nn).prod = A / ((ys.map nn).prod * n) * fp := by
      field_simp
    have e₂ : A / n * fm / (ys.map fun y => nn (y + 1)).prod =
        A / ((ys.map fun y => nn (y + 1)).prod * n) * fm := by
      field_simp
    rw [e₁, e₂]
    exact sqrt_mul_le_max _ _ (by positivity) (by positivity)
  set g : (Fin K → Fin (2 * j + 1)) → ℝ := fun m =>
    max (TBB.Ew p nn F j (KB.plusW (List.ofFn fun a => grid a (m a)) w) h)
      (TBB.Ew p nn F j (KB.minusW (List.ofFn fun a => grid a (m a)) w) h) with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m => le_max_of_le_left (hEnn _ (hcut m).1)
  obtain ⟨m₀, hm₀⟩ := sum_le_max (fun m => |∏ a, F7.lagCo (grid a) (m a)| *
      Real.sqrt (((List.ofFn fun a => grid a (m a)).map nn).prod *
        ((List.ofFn fun a => grid a (m a)).map fun y => nn (y + 1)).prod /
        ((List.ofFn fun a => grid a (m a)).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod))
    g (Λ ^ K) (fun m => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hg0 hsum
  have c2 : ‖s‖ ^ K * I ≤ Λ ^ K * g m₀ := by
    rw [hI]
    calc ‖s‖ ^ K * (A / n * ‖p.form j hj w (KB.waveG (p.T.bs j) s w x) x‖)
        = A / n * ‖s ^ K * p.form j hj w (KB.waveG (p.T.bs j) s w x) x‖ := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ A / n * ∑ m : Fin K → Fin (2 * j + 1), ‖((∏ a, F7.lagCo (grid a) (m a) : ℝ) : ℂ)‖ *
          ‖KB.pairJ (p.form j hj w) (List.ofFn fun a => grid a (m a))
            (KB.waveG (p.T.bs j) s (KB.plusW (List.ofFn fun a => grid a (m a)) w)
              (KB.slv p.T F j hj (KB.plusW (List.ofFn fun a => grid a (m a)) w) h hh.2))
            (KB.slv p.T F j hj (KB.minusW (List.ofFn fun a => grid a (m a)) w) h hh.2)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hα
          rw [hxdef, hdeg]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun m _ => norm_mul _ _
      _ = ∑ m : Fin K → Fin (2 * j + 1), |∏ a, F7.lagCo (grid a) (m a)| *
          (A / n * ‖KB.pairJ (p.form j hj w) (List.ofFn fun a => grid a (m a))
            (KB.waveG (p.T.bs j) s (KB.plusW (List.ofFn fun a => grid a (m a)) w)
              (KB.slv p.T F j hj (KB.plusW (List.ofFn fun a => grid a (m a)) w) h hh.2))
            (KB.slv p.T F j hj (KB.minusW (List.ofFn fun a => grid a (m a)) w) h hh.2)‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          ring
      _ ≤ ∑ m : Fin K → Fin (2 * j + 1), |∏ a, F7.lagCo (grid a) (m a)| *
          (Real.sqrt (((List.ofFn fun a => grid a (m a)).map nn).prod *
            ((List.ofFn fun a => grid a (m a)).map fun y => nn (y + 1)).prod /
            ((List.ofFn fun a => grid a (m a)).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod) *
            g m) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hper m) (abs_nonneg _)
      _ = ∑ m : Fin K → Fin (2 * j + 1), |∏ a, F7.lagCo (grid a) (m a)| *
          Real.sqrt (((List.ofFn fun a => grid a (m a)).map nn).prod *
            ((List.ofFn fun a => grid a (m a)).map fun y => nn (y + 1)).prod /
            ((List.ofFn fun a => grid a (m a)).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod) *
            g m := Finset.sum_congr rfl fun m _ => by ring
      _ ≤ Λ ^ K * g m₀ := hm₀
  rcases mn_pick Λ ‖s‖ I _ (g m₀) K (norm_nonneg _) c1 (fun _ => c2) with hc | hc
  · exact ⟨w, isExt_self P p.l0 Y N K w hw (by omega), hc⟩
  · rcases le_total (TBB.Ew p nn F j (KB.minusW (List.ofFn fun a => grid a (m₀ a)) w) h)
      (TBB.Ew p nn F j (KB.plusW (List.ofFn fun a => grid a (m₀ a)) w) h) with hle | hle
    · refine ⟨KB.plusW (List.ofFn fun a => grid a (m₀ a)) w,
        isExt_plusW P p.l0 Y N K w _ hN (by simp) (ysOf_mem grid hY m₀) (hcut m₀).1, ?_⟩
      have : g m₀ = TBB.Ew p nn F j (KB.plusW (List.ofFn fun a => grid a (m₀ a)) w) h := max_eq_left hle
      rw [← this]; exact hc
    · refine ⟨KB.minusW (List.ofFn fun a => grid a (m₀ a)) w,
        isExt_minusW P p.l0 Y N K w _ hN (by simp) (ysOf_mem grid hY m₀) (hcut m₀).2.1, ?_⟩
      have : g m₀ = TBB.Ew p nn F j (KB.minusW (List.ofFn fun a => grid a (m₀ a)) w) h := max_eq_right hle
      rw [← this]; exact hc
end Formalism.FourierDecayAlt.P.TBBx5
