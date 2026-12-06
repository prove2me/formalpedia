-- Prove2me | Definitions.hex_a9.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPPSCalc
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPPSCalc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:54:03.578496+00:00
-- url     : https://prove2.me/theorems/a938cdfe-939a-5387-bd92-b23499f9c818
-- title:
--   Cut JAPRCPPSCalc
-- statement:
--   Definitions and structural lemmas for Cut JAPRCPPSCalc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPPSCalc.lean

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_45.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRAsmPS
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_43.hex_1d.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_const
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_a7.hex_76.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Asm_PS_add
import Theorems.hex_b8.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Asm_PS_congr
import Theorems.hex_47.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Asm_PS_const
import Theorems.hex_c3.hex_10.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Asm_PS_mul
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_67.hex_1a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_const
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_e7.hex_52.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_const
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_c5.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_ne
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_3d.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_const
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_d9.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_const
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_24.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx2_gg_ne
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_8b.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx4_gg_ne
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_1c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_36.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_const
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_4a.hex_86.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_congr
import Theorems.hex_d6.hex_5c.Thm_Formalism_FourierDecayAlt_P_NFx4_dZb_congr
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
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
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_5f.hex_20.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
namespace PSC
open Asm
variable {TT : ℝ}
theorem ev_ann {ζ : ℂ} (h : TT < Complex.normSq ζ) : ∀ᶠ w in nhds ζ, TT < Complex.normSq w :=
  (isOpen_lt continuous_const Complex.continuous_normSq).mem_nhds h
theorem fderiv_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℂ → V}
    (h : ∀ ζ : ℂ, TT < Complex.normSq ζ → f ζ = g ζ) {ζ : ℂ} (hζ : TT < Complex.normSq ζ) :
    fderiv ℝ f ζ = fderiv ℝ g ζ :=
  Filter.EventuallyEq.fderiv_eq ((ev_ann hζ).mono h)
theorem dZ_congr {f g : ℂ → ℂ} (h : ∀ ζ : ℂ, TT < Complex.normSq ζ → f ζ = g ζ) {ζ : ℂ}
    (hζ : TT < Complex.normSq ζ) : NF.dZ f ζ = NF.dZ g ζ := by
  simp only [NF.dZ, fderiv_congr h hζ]
theorem dZb_congr {f g : ℂ → ℂ} (h : ∀ ζ : ℂ, TT < Complex.normSq ζ → f ζ = g ζ) {ζ : ℂ}
    (hζ : TT < Complex.normSq ζ) : NF.dZb f ζ = NF.dZb g ζ := by
  simp only [NF.dZb, fderiv_congr h hζ]
theorem dZ_add {f g : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    NF.dZ (fun w => f w + g w) ζ = NF.dZ f ζ + NF.dZ g ζ := by
  have h : HasFDerivAt (fun w => f w + g w) (fderiv ℝ f ζ + fderiv ℝ g ζ) ζ := hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [NF.dZ, h.fderiv, add_apply]
  ring
theorem dZb_add {f g : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    NF.dZb (fun w => f w + g w) ζ = NF.dZb f ζ + NF.dZb g ζ := by
  have h : HasFDerivAt (fun w => f w + g w) (fderiv ℝ f ζ + fderiv ℝ g ζ) ζ := hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [NF.dZb, h.fderiv, add_apply]
  ring
theorem dZ_mul {f g : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    NF.dZ (fun w => f w * g w) ζ = f ζ * NF.dZ g ζ + g ζ * NF.dZ f ζ := by
  have h : HasFDerivAt (fun w => f w * g w) (f ζ • fderiv ℝ g ζ + g ζ • fderiv ℝ f ζ) ζ :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [NF.dZ, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  ring
theorem dZb_mul {f g : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    NF.dZb (fun w => f w * g w) ζ = f ζ * NF.dZb g ζ + g ζ * NF.dZb f ζ := by
  have h : HasFDerivAt (fun w => f w * g w) (f ζ • fderiv ℝ g ζ + g ζ • fderiv ℝ f ζ) ζ :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [NF.dZb, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  ring
theorem dZ_const (c ζ : ℂ) : NF.dZ (fun _ => c) ζ = 0 := by
  have h : HasFDerivAt (fun _ : ℂ => c) (0 : ℂ →L[ℝ] ℂ) ζ := hasFDerivAt_const c ζ
  simp [NF.dZ, h.fderiv]
theorem dZb_const (c ζ : ℂ) : NF.dZb (fun _ => c) ζ = 0 := by
  have h : HasFDerivAt (fun _ : ℂ => c) (0 : ℂ →L[ℝ] ℂ) ζ := hasFDerivAt_const c ζ
  simp [NF.dZb, h.fderiv]
theorem dZ_id (ζ : ℂ) : NF.dZ id ζ = 1 := by
  have h : HasFDerivAt (id : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) ζ := hasFDerivAt_id ζ
  simp only [NF.dZ, h.fderiv, ContinuousLinearMap.id_apply, Complex.I_mul_I]
  norm_num
theorem dZb_id (ζ : ℂ) : NF.dZb id ζ = 0 := by
  have h : HasFDerivAt (id : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) ζ := hasFDerivAt_id ζ
  simp only [NF.dZb, h.fderiv, ContinuousLinearMap.id_apply, Complex.I_mul_I]
  norm_num
theorem conj_hasFDerivAt (ζ : ℂ) : HasFDerivAt (fun w : ℂ => conj w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ζ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
theorem dZ_conj (ζ : ℂ) : NF.dZ (fun w : ℂ => conj w) ζ = 0 := by
  simp only [NF.dZ, (conj_hasFDerivAt ζ).fderiv, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one,
    Complex.conj_I, mul_neg, Complex.I_mul_I]
  norm_num
theorem dZb_conj (ζ : ℂ) : NF.dZb (fun w : ℂ => conj w) ζ = 1 := by
  simp only [NF.dZb, (conj_hasFDerivAt ζ).fderiv, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one,
    Complex.conj_I, mul_neg, Complex.I_mul_I]
  norm_num
structure DPS (TT : ℝ) (f : ℂ → ℂ) : Prop where
  diff : ∀ ζ : ℂ, TT < Complex.normSq ζ → DifferentiableAt ℝ f ζ
  ps : PS TT f
  dz : PS TT (NF.dZ f)
  dzb : PS TT (NF.dZb f)
theorem DPS.congr {f g : ℂ → ℂ} (hf : DPS TT f) (h : ∀ ζ : ℂ, TT < Complex.normSq ζ → g ζ = f ζ) : DPS TT g where
  diff := fun ζ hζ => (hf.diff ζ hζ).congr_of_eventuallyEq ((ev_ann hζ).mono h)
  ps := PS.congr hf.ps h
  dz := PS.congr hf.dz fun _ hζ => dZ_congr h hζ
  dzb := PS.congr hf.dzb fun _ hζ => dZb_congr h hζ
theorem DPS.const (TT : ℝ) (c : ℂ) : DPS TT (fun _ => c) where
  diff := fun _ _ => differentiableAt_const c
  ps := PS.const TT c
  dz := PS.congr (PS.const TT 0) fun ζ _ => dZ_const c ζ
  dzb := PS.congr (PS.const TT 0) fun ζ _ => dZb_const c ζ
theorem PS.id (TT : ℝ) : PS TT id := ⟨0, MvPolynomial.X 0, fun ζ _ => by simp⟩
theorem PS.conj (TT : ℝ) : PS TT (fun ζ => conj ζ) := ⟨0, MvPolynomial.X 1, fun ζ _ => by simp⟩
theorem PS.sig (TT : ℝ) : PS TT (sig TT) := ⟨0, MvPolynomial.X 2, fun ζ _ => by simp⟩
theorem gg_ne {ζ : ℂ} (h : TT < Complex.normSq ζ) : gg TT ζ ≠ 0 := by
  simp only [gg, ne_eq, Complex.ofReal_eq_zero]
  exact (sub_pos.2 h).ne'
theorem PS.ggi (TT : ℝ) : PS TT (fun ζ => (gg TT ζ)⁻¹) :=
  ⟨1, 1, fun ζ hζ => by rw [pow_one, mul_inv_cancel₀ (gg_ne hζ), map_one]⟩
theorem DPS.id (TT : ℝ) : DPS TT id where
  diff := fun _ _ => differentiableAt_id
  ps := PS.id TT
  dz := PS.congr (PS.const TT 1) fun ζ _ => dZ_id ζ
  dzb := PS.congr (PS.const TT 0) fun ζ _ => dZb_id ζ
theorem DPS.conj (TT : ℝ) : DPS TT (fun ζ => conj ζ) where
  diff := fun ζ _ => (conj_hasFDerivAt ζ).differentiableAt
  ps := PS.conj TT
  dz := PS.congr (PS.const TT 0) fun ζ _ => dZ_conj ζ
  dzb := PS.congr (PS.const TT 1) fun ζ _ => dZb_conj ζ
theorem DPS.add {f g : ℂ → ℂ} (hf : DPS TT f) (hg : DPS TT g) : DPS TT (fun ζ => f ζ + g ζ) where
  diff := fun ζ hζ => (hf.diff ζ hζ).add (hg.diff ζ hζ)
  ps := PS.add hf.ps hg.ps
  dz := PS.congr (PS.add hf.dz hg.dz) fun ζ hζ => dZ_add (hf.diff ζ hζ) (hg.diff ζ hζ)
  dzb := PS.congr (PS.add hf.dzb hg.dzb) fun ζ hζ => dZb_add (hf.diff ζ hζ) (hg.diff ζ hζ)
theorem DPS.mul {f g : ℂ → ℂ} (hf : DPS TT f) (hg : DPS TT g) : DPS TT (fun ζ => f ζ * g ζ) where
  diff := fun ζ hζ => (hf.diff ζ hζ).mul (hg.diff ζ hζ)
  ps := PS.mul hf.ps hg.ps
  dz := PS.congr (PS.add (PS.mul hf.ps hg.dz) (PS.mul hg.ps hf.dz)) fun ζ hζ => dZ_mul (hf.diff ζ hζ) (hg.diff ζ hζ)
  dzb := PS.congr (PS.add (PS.mul hf.ps hg.dzb) (PS.mul hg.ps hf.dzb))
    fun ζ hζ => dZb_mul (hf.diff ζ hζ) (hg.diff ζ hζ)
theorem gg_eq (TT : ℝ) (ζ : ℂ) : gg TT ζ = id ζ * conj ζ + (-(TT : ℂ)) := by
  simp only [gg, id, Complex.mul_conj]
  push_cast
  ring
theorem dZ_gg (TT : ℝ) (ζ : ℂ) : NF.dZ (gg TT) ζ = conj ζ := by
  have h : gg TT = fun w => id w * conj w + (-(TT : ℂ)) := funext (gg_eq TT)
  rw [h, dZ_add (f := fun w => id w * conj w) (g := fun _ => -(TT : ℂ))
    (differentiableAt_id.mul (conj_hasFDerivAt ζ).differentiableAt) (differentiableAt_const _),
    dZ_mul (f := id) (g := fun w => conj w) differentiableAt_id (conj_hasFDerivAt ζ).differentiableAt,
    dZ_const, dZ_id, dZ_conj]
  ring
theorem dZb_gg (TT : ℝ) (ζ : ℂ) : NF.dZb (gg TT) ζ = ζ := by
  have h : gg TT = fun w => id w * conj w + (-(TT : ℂ)) := funext (gg_eq TT)
  rw [h, dZb_add (f := fun w => id w * conj w) (g := fun _ => -(TT : ℂ))
    (differentiableAt_id.mul (conj_hasFDerivAt ζ).differentiableAt) (differentiableAt_const _),
    dZb_mul (f := id) (g := fun w => conj w) differentiableAt_id (conj_hasFDerivAt ζ).differentiableAt,
    dZb_const, dZb_id, dZb_conj]
  simp
theorem normSq_diff (ζ : ℂ) : DifferentiableAt ℝ (fun w : ℂ => Complex.normSq w) ζ := by
  have h : (fun w : ℂ => Complex.normSq w) =
      fun w => Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w := by
    funext w
    simp [Complex.normSq_apply]
  rw [h]
  exact (Complex.reCLM.differentiableAt.mul Complex.reCLM.differentiableAt).add
    (Complex.imCLM.differentiableAt.mul Complex.imCLM.differentiableAt)
theorem sig_diff {ζ : ℂ} (h : TT < Complex.normSq ζ) : DifferentiableAt ℝ (sig TT) ζ := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => Real.sqrt (Complex.normSq w - TT)) ζ :=
    ((normSq_diff ζ).sub_const TT).sqrt (sub_pos.2 h).ne'
  exact Complex.ofRealCLM.differentiableAt.comp ζ h1
theorem sig_sq {ζ : ℂ} (h : TT < Complex.normSq ζ) : sig TT ζ * sig TT ζ = gg TT ζ := by
  simp only [sig, gg, ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (sub_pos.2 h).le]
theorem sig_ne {ζ : ℂ} (h : TT < Complex.normSq ζ) : sig TT ζ ≠ 0 := fun h0 =>
  gg_ne h (by rw [← sig_sq h, h0, mul_zero])
theorem dZ_sig {ζ : ℂ} (h : TT < Complex.normSq ζ) :
    NF.dZ (sig TT) ζ = (1 / 2 : ℂ) * (conj ζ * (sig TT ζ * (gg TT ζ)⁻¹)) := by
  have h1 : NF.dZ (fun w => sig TT w * sig TT w) ζ = conj ζ := by
    rw [dZ_congr (fun w hw => sig_sq hw) h, dZ_gg]
  rw [dZ_mul (sig_diff h) (sig_diff h)] at h1
  have hs := sig_ne h
  rw [← sig_sq h, ← h1]
  field_simp
  ring
theorem dZb_sig {ζ : ℂ} (h : TT < Complex.normSq ζ) :
    NF.dZb (sig TT) ζ = (1 / 2 : ℂ) * (ζ * (sig TT ζ * (gg TT ζ)⁻¹)) := by
  have h1 : NF.dZb (fun w => sig TT w * sig TT w) ζ = ζ := by
    rw [dZb_congr (fun w hw => sig_sq hw) h, dZb_gg]
  rw [dZb_mul (sig_diff h) (sig_diff h)] at h1
  have hs := sig_ne h
  rw [← sig_sq h]
  nth_rewrite 2 [← h1]
  field_simp
  ring
theorem DPS.sig (TT : ℝ) : DPS TT (sig TT) where
  diff := fun _ hζ => sig_diff hζ
  ps := PS.sig TT
  dz := PS.congr (PS.mul (PS.const TT (1 / 2)) (PS.mul (PS.conj TT) (PS.mul (PS.sig TT) (PS.ggi TT))))
    fun _ hζ => dZ_sig hζ
  dzb := PS.congr (PS.mul (PS.const TT (1 / 2)) (PS.mul (PS.id TT) (PS.mul (PS.sig TT) (PS.ggi TT))))
    fun _ hζ => dZb_sig hζ
end PSC
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP


