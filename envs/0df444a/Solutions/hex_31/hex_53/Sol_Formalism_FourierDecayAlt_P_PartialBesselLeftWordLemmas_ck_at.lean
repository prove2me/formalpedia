-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ck_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:53.482959+00:00
-- url     : https://prove2.me/submissions/f031fb80-b578-45d9-a6b1-e139b3fa8d67

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_4a.hex_4e.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_iotL_iotL
import Theorems.hex_29.hex_10.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_iotL_mul
import Theorems.hex_33.hex_6a.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_iotL_mem
import Theorems.hex_93.hex_b7.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_lw_rtransl
import Theorems.hex_d2.hex_09.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_lw_post
import Theorems.hex_30.hex_d9.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_pi_leftInv
import Theorems.hex_e6.hex_f8.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_ckOn_iot
import Theorems.hex_f7.hex_ed.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_ckOn_rtransl
import Theorems.hex_16.hex_1c.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_ckOn_post
import Theorems.hex_6a.hex_c5.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_cast_leftFactor_eq_of_good
import Theorems.hex_97.hex_b6.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_sxF_GV
import Theorems.hex_13.hex_eb.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_isClosed_good
import Theorems.hex_79.hex_f1.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_cont_sxF
import Theorems.hex_8a.hex_b2.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_norm_cP
import Theorems.hex_87.hex_c7.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_continuous_characterProduct
import Theorems.hex_92.hex_a2.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_chart_zero
import Theorems.hex_83.hex_80.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_muXP_lt_top_of_isCompact
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_af.hex_0a.Thm_CCRuleCW_dLR_eq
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
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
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
import Theorems.hex_a9.hex_be.Thm_Formalism_FourierDecayAlt_P_B4_allLie_lr
import Theorems.hex_67.hex_a0.Thm_Formalism_FourierDecayAlt_P_B4_ckOn_mono
import Theorems.hex_db.hex_59.Thm_Formalism_FourierDecayAlt_P_B4_dLR_eq
import Theorems.hex_60.hex_f0.Thm_Formalism_FourierDecayAlt_P_B4_smooth_on_of_word_derivatives
import Theorems.hex_17.hex_79.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_continuousOn
import Theorems.hex_ab.hex_04.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_mono
import Theorems.hex_ec.hex_c9.Thm_Formalism_FourierDecayAlt_P_B7_norm_pi_le
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_0c.hex_53.Thm_Formalism_FourierDecayAlt_P_ChartIntegralLocal_ck_at_of_chart
import Theorems.hex_0f.hex_1a.Thm_Formalism_FourierDecayAlt_P_ChartIntegralLocal_int_chart_loc
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b8.hex_c6.Thm_Formalism_FourierDecayAlt_P_ListSumInequalities_ckOn_zero
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_0f.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBG_W_zero_near
import Theorems.hex_3d.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBG_ae_inR
import Theorems.hex_ce.hex_46.Thm_Formalism_FourierDecayAlt_P_PBG_kr_loc_cpt
import Theorems.hex_41.hex_bc.Thm_Formalism_FourierDecayAlt_P_PBQ_ae_goodP
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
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
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_ad.hex_8e.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_ckOn_zero
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_c4.hex_45.Thm_Formalism_FourierDecayAlt_P_Ux10_Lt_unit
import Theorems.hex_28.hex_97.Thm_Formalism_FourierDecayAlt_P_Ux10_chart_cd
import Theorems.hex_40.hex_6c.Thm_Formalism_FourierDecayAlt_P_Ux10_chart_mem
import Theorems.hex_da.hex_cf.Thm_Formalism_FourierDecayAlt_P_Ux10_dom_open
import Theorems.hex_e6.hex_57.Thm_Formalism_FourierDecayAlt_P_Ux10_zero_mem_dom
import Theorems.hex_84.hex_14.Thm_Formalism_FourierDecayAlt_P_Ux1_Lt_unit
import Theorems.hex_5b.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux1_chart_cd
import Theorems.hex_e7.hex_a9.Thm_Formalism_FourierDecayAlt_P_Ux1_chart_mem
import Theorems.hex_16.hex_30.Thm_Formalism_FourierDecayAlt_P_Ux1_dom_open
import Theorems.hex_0e.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux1_zero_mem_dom
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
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
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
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
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n)
    {H : Mat k n → (Wq →L[ℂ] Wp)} {Cs : Set (Mat k n)} (hH : CkOn ⊤ (GV k n) H) (hCs : IsCompact Cs)
    (hHC : ∀ g ∈ GV k n, g ∉ Cs → H g = 0) {Ω : Set (Mat k n)} (hP : PartialBesselProperness.Proper Bj B0 e Cs Ω)
    (m : ℕ) {g0 : Mat k n} (hg0 : g0 ∈ GV k n) (hgU : iotL k n g0 ∈ Ω) :
    ∃ (U' : Set (Mat k n)) (F' : Mat k n → (Wq →L[ℂ] Wp)), IsOpen U' ∧ g0 ∈ U' ∧
      ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞) F' U' ∧
      ∀ g ∈ U', g ∈ GV k n → Gt Bj e (fun y => PBG.Kr B0 H (iotL k n y)) g = F' g := by
  classical
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  have : BorelSpace (PBQ.XP k p ρ) := by
    have : BorelSpace (U.RC k p ρ) := Prod.borelSpace
    have : BorelSpace (Mt k ρ × Mt k ρ) := Prod.borelSpace
    exact Prod.borelSpace
  set Φ : Mat k n → (Wq →L[ℂ] Wp) := PBG.Kr B0 H with hΦdef
  set Φt : Mat k n → (Wq →L[ℂ] Wp) := fun y => Φ (iotL k n y) with hΦtdef
  have hΦ : CkOn ⊤ (GV k n) Φ := fun g hg => PBG.kr_loc_cpt B0 hH hCs hHC g hg
  have hΦt : CkOn ⊤ (GV k n) Φt := ckOn_iot hΦ
  set μ := PBQ.muXP (p := p) Bj with hμ

  obtain ⟨V, hV, K, hK, hKp⟩ := hP _ hgU
  set O := interior (iotL k n ⁻¹' V) with hOdef
  have hOo : IsOpen O := isOpen_interior
  have hgO : g0 ∈ O := by
    rw [hOdef, mem_interior_iff_mem_nhds]
    exact (iotL k n).continuous.continuousAt.preimage_mem_nhds hV

  have hzero : ∀ x, (x ∉ K ∨ ¬ PBQ.GoodP Bj x) → ∀ g ∈ GV k n, g ∈ O → fam Bj e Φt x g = 0 := by
    intro x hx g hg hgO'
    unfold fam
    split_ifs with hxg
    · have hxK : x ∉ K := hx.resolve_right (not_not.2 hxg)
      have hgV : iotL k n g ∈ V := (interior_subset hgO' : g ∈ iotL k n ⁻¹' V)
      have hiG := iotL_mem hg
      have h0 : Φt (g * iotL k n (sxF e x)) = 0 := by
        show PBG.Kr B0 H (iotL k n (g * iotL k n (sxF e x))) = 0
        rw [iotL_mul, iotL_iotL]
        unfold PBG.Kr
        refine integral_eq_zero_of_ae ?_
        filter_upwards [PBG.ae_inR B0] with ξ hξ
        have hnot := hKp _ hgV hiG x hxg hxK ξ hξ
        rw [cast_leftFactor_eq_of_good hxg e] at hnot
        have hmem : sxF e x * iotL k n g * Matrix.of ξ.2 * Matrix.of ξ.1 ∈ GV k n :=
          Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (sxF_GV e hxg) hiG) hξ.2.1) hξ.1.1
        simp only [hHC _ hmem hnot, ContinuousLinearMap.zero_comp, smul_zero, Pi.zero_apply]
      rw [h0, ContinuousLinearMap.comp_zero]
    · rfl

  obtain ⟨δ1, hδ1, hsub⟩ := Metric.mem_nhds_iff.1
    (Formalism.FourierDecayAlt.P.Ux10.dom_open.mem_nhds (Formalism.FourierDecayAlt.P.Ux10.zero_mem_dom (k := k) (r := n)))
  have hcc : ContinuousAt (Formalism.FourierDecayAlt.P.Ux10.chart g0) 0 :=
    (Formalism.FourierDecayAlt.P.Ux10.chart_cd g0).continuousOn.continuousAt
      (Formalism.FourierDecayAlt.P.Ux10.dom_open.mem_nhds Formalism.FourierDecayAlt.P.Ux10.zero_mem_dom)
  obtain ⟨δ2, hδ2, hsub2⟩ := Metric.mem_nhds_iff.1
    (hcc.preimage_mem_nhds (by rw [chart_zero]; exact hOo.mem_nhds hgO))
  set δ := min δ1 δ2 / 2 with hδ
  have hδp : 0 < δ := by rw [hδ]; positivity
  have hδ1' : δ < δ1 := by rw [hδ]; have := min_le_left δ1 δ2; linarith
  have hδ2' : δ < δ2 := by rw [hδ]; have := min_le_right δ1 δ2; linarith
  have hcl : Metric.closedBall (0 : Formalism.FourierDecayAlt.P.Ux10.J k n → ℝ) δ ⊆ Formalism.FourierDecayAlt.P.Ux10.Dom k n :=
    fun Y hY => hsub (Metric.closedBall_subset_ball hδ1' hY)
  have hclO : ∀ Y ∈ Metric.closedBall (0 : Formalism.FourierDecayAlt.P.Ux10.J k n → ℝ) δ, Formalism.FourierDecayAlt.P.Ux10.chart g0 Y ∈ O :=
    fun Y hY => hsub2 (Metric.closedBall_subset_ball hδ2' hY)
  set Kc := Formalism.FourierDecayAlt.P.Ux10.chart g0 '' Metric.closedBall (0 : Formalism.FourierDecayAlt.P.Ux10.J k n → ℝ) δ with hKcdef
  have hKc : IsCompact Kc :=
    (isCompact_closedBall _ _).image_of_continuousOn ((Formalism.FourierDecayAlt.P.Ux10.chart_cd g0).continuousOn.mono hcl)
  have hKcG : Kc ⊆ GV k n := by
    rintro _ ⟨Y, hY, rfl⟩; exact Formalism.FourierDecayAlt.P.Ux10.chart_mem hg0 (hcl hY)
  have hmemKc : ∀ Y ∈ Metric.ball (0 : Formalism.FourierDecayAlt.P.Ux10.J k n → ℝ) δ, Formalism.FourierDecayAlt.P.Ux10.chart g0 Y ∈ Kc :=
    fun Y hY => ⟨Y, Metric.ball_subset_closedBall hY, rfl⟩
  have hmemO : ∀ Y ∈ Metric.ball (0 : Formalism.FourierDecayAlt.P.Ux10.J k n → ℝ) δ, Formalism.FourierDecayAlt.P.Ux10.chart g0 Y ∈ O :=
    fun Y hY => hclO Y (Metric.ball_subset_closedBall hY)

  set Kx := K ∩ {x : PBQ.XP k p ρ | PBQ.GoodP Bj x} with hKxdef
  have hKx : IsCompact Kx := hK.inter_right (isClosed_good Bj)
  set KImage := (fun q : PBQ.XP k p ρ × Mat k n => q.2 * iotL k n (sxF e q.1)) '' (Kx ×ˢ Kc) with hKimdef
  have hKim : IsCompact KImage := by
    refine (hKx.prod hKc).image_of_continuousOn ?_
    refine continuous_snd.continuousOn.mul ?_
    exact (iotL k n).continuous.comp_continuousOn
      ((cont_sxF Bj e).comp continuous_fst.continuousOn fun q hq => hq.1.2)
  have hKimG : KImage ⊆ GV k n := by
    rintro _ ⟨q, hq, rfl⟩
    exact Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (hKcG hq.2) (iotL_mem (sxF_GV e hq.1.2))

  have hunit : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k n), ∀ X ∈ w.map Formalism.FourierDecayAlt.P.Ux10.Lt, unitLie k n X := by
    intro w X hX
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hX
    exact Formalism.FourierDecayAlt.P.Ux10.Lt_unit i
  have hΨ : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k n),
      ContinuousOn (dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] Φt) (GV k n) := by
    intro w
    rw [Formalism.FourierDecayAlt.P.B4.dLR_eq]
    exact Formalism.FourierDecayAlt.P.B5.ckOn_continuousOn (m := ((0 : ℕ) : ℕ∞))
      (smooth_on_of_word_derivatives _ (allLie_lr (hunit w) (by simp)) 0 (Formalism.FourierDecayAlt.P.B5.ckOn_mono le_top hΦt))
  have hbw : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k n), ∃ C : ℝ,
      ∀ y ∈ KImage, ‖dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] Φt y‖ ≤ C :=
    fun w => hKim.exists_bound_of_continuousOn ((hΨ w).mono hKimG)
  choose Cw hCw using hbw
  set Wm := (List.finite_length_le (Formalism.FourierDecayAlt.P.Ux10.J k n) m).toFinset with hWm
  set c : ℝ := ∑ w ∈ Wm, max (Cw w) 0 with hcdef
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun w _ => le_max_right _ _
  have hcw : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k n), w.length ≤ m → ∀ y ∈ KImage,
      ‖dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] Φt y‖ ≤ c := by
    intro w hw y hy
    have hwm : w ∈ Wm := by rw [hWm, Set.Finite.mem_toFinset]; exact hw
    calc _ ≤ Cw w := hCw w y hy
      _ ≤ max (Cw w) 0 := le_max_left _ _
      _ ≤ c := Finset.single_le_sum (f := fun w => max (Cw w) 0) (fun w _ => le_max_right _ _) hwm

  set β : PBQ.XP k p ρ → ℝ := Kx.indicator (fun _ => c) with hβ
  have hβ0 : ∀ x, 0 ≤ β x := fun x => Set.indicator_nonneg (fun _ _ => hc0) x
  have hβI : Integrable β μ :=
    (integrableOn_const (μ := μ) (s := Kx) (C := c) (muXP_lt_top_of_isCompact Bj hKx).ne).integrable_indicator
      hKx.isClosed.measurableSet

  have hwords : ∀ (w : List (Formalism.FourierDecayAlt.P.Ux10.J k n)) x, PBQ.GoodP Bj x → ∀ y,
      dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] (fam Bj e Φt x) y =
        (Bj.π (Matrix.of x.1.1)).comp (dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] Φt (y * iotL k n (sxF e x))) := by
    intro w x hx y
    have hf : fam Bj e Φt x = fun g => (Bj.π (Matrix.of x.1.1)).comp (Φt (g * iotL k n (sxF e x))) := by
      funext g; unfold fam; rw [if_pos hx]
    rw [hf]
    show (w.map Formalism.FourierDecayAlt.P.Ux10.Lt).foldr LdV
      (fun g => (Bj.π (Matrix.of x.1.1)).comp (Φt (g * iotL k n (sxF e x)))) y = _
    rw [lw_post (pi_leftInv Bj hx.1)]
    show (Bj.π (Matrix.of x.1.1)).comp ((w.map Formalism.FourierDecayAlt.P.Ux10.Lt).foldr LdV
      (fun g => Φt (g * iotL k n (sxF e x))) y) =
      (Bj.π (Matrix.of x.1.1)).comp ((w.map Formalism.FourierDecayAlt.P.Ux10.Lt).foldr LdV Φt (y * iotL k n (sxF e x)))
    rw [lw_rtransl]
  have hbd : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k n), w.length ≤ m →
      ∀ Y ∈ Metric.ball (0 : Formalism.FourierDecayAlt.P.Ux10.J k n → ℝ) δ, ∀ x,
        ‖dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] (fam Bj e Φt x) (Formalism.FourierDecayAlt.P.Ux10.chart g0 Y)‖ ≤ β x := by
    intro w hw Y hY x
    set y := Formalism.FourierDecayAlt.P.Ux10.chart g0 Y with hydef
    have hyG : y ∈ GV k n := hKcG (hmemKc Y hY)
    by_cases hxK : x ∈ Kx
    · rw [hwords w x hxK.2 y, hβ, Set.indicator_of_mem hxK]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (Formalism.FourierDecayAlt.P.B7.norm_pi_le Bj hxK.2.1)).trans ?_
      exact hcw w hw _ ⟨(x, y), ⟨hxK, hmemKc Y hY⟩, rfl⟩
    · have hx' : x ∉ K ∨ ¬ PBQ.GoodP Bj x := by
        by_contra hc
        push_neg at hc
        exact hxK ⟨hc.1, hc.2⟩
      have h0 : dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] (fam Bj e Φt x) y = 0 := by
        rw [Formalism.FourierDecayAlt.P.B4.dLR_eq]
        exact Formalism.FourierDecayAlt.P.PBG.W_zero_near _ (allLie_lr (hunit w) (by simp)) hOo
          (fun g hg hgO' => hzero x hx' g hg hgO') y hyG (hmemO Y hY)
      rw [h0, norm_zero]
      exact hβ0 x

  have hgood : μ.restrict {x : PBQ.XP k p ρ | PBQ.GoodP Bj x} = μ :=
    Measure.restrict_eq_self_of_ae_mem (PBQ.ae_goodP (p := p) Bj)
  have hM : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k n), w.length ≤ m →
      ∀ Y ∈ Metric.ball (0 : Formalism.FourierDecayAlt.P.Ux10.J k n → ℝ) δ,
        AEStronglyMeasurable (fun x => dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] (fam Bj e Φt x)
          (Formalism.FourierDecayAlt.P.Ux10.chart g0 Y)) μ := by
    intro w hw Y hY
    set y := Formalism.FourierDecayAlt.P.Ux10.chart g0 Y with hydef
    have hyG : y ∈ GV k n := hKcG (hmemKc Y hY)
    have hs : ContinuousOn (fun x : PBQ.XP k p ρ => y * iotL k n (sxF e x)) {x | PBQ.GoodP Bj x} :=
      continuousOn_const.mul ((iotL k n).continuous.comp_continuousOn (cont_sxF Bj e))
    have hmap : Set.MapsTo (fun x : PBQ.XP k p ρ => y * iotL k n (sxF e x)) {x | PBQ.GoodP Bj x} (GV k n) :=
      fun x hx => Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul hyG (iotL_mem (sxF_GV e hx))
    have hπ : ContinuousOn (fun x : PBQ.XP k p ρ => Bj.π (Matrix.of x.1.1)) {x | PBQ.GoodP Bj x} :=
      Bj.π_cont.comp (continuous_fst.comp continuous_fst).continuousOn fun x hx => hx.1
    have hG : ContinuousOn (fun x : PBQ.XP k p ρ => (Bj.π (Matrix.of x.1.1)).comp
        (dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] Φt (y * iotL k n (sxF e x)))) {x | PBQ.GoodP Bj x} :=
      hπ.clm_comp ((hΨ w).comp hs hmap)
    have hGm := hG.aestronglyMeasurable (μ := μ) (isClosed_good Bj).measurableSet
    rw [hgood] at hGm
    refine hGm.congr ?_
    filter_upwards [PBQ.ae_goodP (p := p) Bj] with x hx
    exact (hwords w x hx y).symm

  have hh : ∀ x, CkOn ((m : ℕ) : ℕ∞) (GV k n) (fam Bj e Φt x) := by
    intro x
    by_cases hx : PBQ.GoodP Bj x
    · have hf : fam Bj e Φt x = fun g => (Bj.π (Matrix.of x.1.1)).comp (Φt (g * iotL k n (sxF e x))) := by
        funext g; unfold fam; rw [if_pos hx]
      rw [hf]
      exact ckOn_post (ckOn_rtransl (Formalism.FourierDecayAlt.P.B5.ckOn_mono le_top hΦt) (iotL_mem (sxF_GV e hx))) _
    · have hf : fam Bj e Φt x = fun _ => 0 := by
        funext g; unfold fam; rw [if_neg hx]
      rw [hf]
      exact Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet.ckOn_zero _
  have hAL := Formalism.FourierDecayAlt.P.ChartIntegralLocal.int_chart_loc (μ := μ) (fun x => PBQ.cP Bj x) (norm_cP Bj)
    (continuous_characterProduct Bj).aestronglyMeasurable (fam Bj e Φt) m hh hg0 hδp hcl hM β hβI hbd
  exact Formalism.FourierDecayAlt.P.ChartIntegralLocal.ck_at_of_chart hg0 hδp hAL
end Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
