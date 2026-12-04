-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.nfTieGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:45:57.432144+00:00
-- url     : https://prove2.me/submissions/df75be63-d3ef-45f6-862b-2e75a631aab0

import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Definitions.hex_ae.hex_36.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_Vander
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Definitions.hex_a0.hex_45.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NfTieHatSOf
import Theorems.hex_a1.hex_d6.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_opOrder_le
import Theorems.hex_59.hex_5f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_thr_arith
import Theorems.hex_e5.hex_4a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_sum_trunc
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
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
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
import Theorems.hex_e6.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutBP_inCC_Gpow_smul
import Theorems.hex_5b.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutBP_leibniz_vector_estimate_holds
import Theorems.hex_2c.hex_79.Thm_Formalism_FourierDecayAlt_P_CutBP_nfLeib_domL_eq
import Theorems.hex_4d.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_scoef_unique
import Theorems.hex_b4.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_xD_iter_pow
import Theorems.hex_cb.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutBP_vector_multiplication_holds
import Theorems.hex_3f.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_hsV_zero
import Theorems.hex_d5.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_tc_hsVec_smul
import Theorems.hex_5a.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_tc_hsVec_sum
import Theorems.hex_cb.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutMP_jdc_om_sub_gpos
import Theorems.hex_e3.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_jdc_thrW
import Theorems.hex_a0.hex_17.Thm_Formalism_FourierDecayAlt_P_DifferentialOperatorClasses_opOrder_le
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_73.hex_50.Thm_Formalism_FourierDecayAlt_P_HLsc_parseval
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2f.hex_7b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Loc_congr
import Theorems.hex_88.hex_ee.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_congr
import Theorems.hex_88.hex_50.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_pow
import Theorems.hex_49.hex_c9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_pow
import Theorems.hex_de.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cW
import Theorems.hex_59.hex_46.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_evQ_trJB_FF
import Theorems.hex_db.hex_ce.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_jf_Gpow
import Theorems.hex_b0.hex_85.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_nfs
import Theorems.hex_e6.hex_bb.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_nf
import Theorems.hex_9c.hex_4b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_normal_form_model_point
import Theorems.hex_c1.hex_01.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_scoef_zero
import Theorems.hex_fe.hex_f9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tie_FF
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_58.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBE_thr_arith
import Theorems.hex_fb.hex_91.Thm_Formalism_FourierDecayAlt_P_PBE_vecV_congrGPos
import Theorems.hex_e9.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBN_jf_congr_pos
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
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
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_20.hex_84.Thm_Formalism_FourierDecayAlt_P_Topx2_thr_arith
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_33.hex_da.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic
import Theorems.hex_e0.hex_6b.Thm_Formalism_FourierDecayAlt_P_orbital_commutes_on_open_set
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
import Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_52.hex_51.Thm_Formalism_MainStatements_NFTie_cpt_Gpow
import Theorems.hex_c7.hex_42.Thm_Formalism_MainStatements_NFTie_dH_sq_le
import Theorems.hex_55.hex_83.Thm_Formalism_MainStatements_NFTie_evQ_trJB
import Theorems.hex_89.hex_00.Thm_Formalism_MainStatements_NFTie_gp_eq
import Theorems.hex_3e.hex_f6.Thm_Formalism_MainStatements_NFTie_hsVec_proj_le
import Theorems.hex_95.hex_9d.Thm_Formalism_MainStatements_NFTie_parseval
import Theorems.hex_aa.hex_1e.Thm_Formalism_MainStatements_NFTie_rawJ_Gpow
import Theorems.hex_45.hex_58.Thm_Formalism_MainStatements_NFTie_sxV
import Theorems.hex_9e.hex_cb.Thm_Formalism_MainStatements_NFTie_tie_cpt
import Theorems.hex_ea.hex_69.Thm_NFOne_nf
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_19.hex_05.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_vander__fab4b06acbc2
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
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hK : GCore) : NFTieGen := by
  intro Cb
  obtain ⟨CcL, HL⟩ := leibniz_vector_estimate_holds Cb
  refine ⟨|CcL| + 12 + 8 * |Cb|, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p hInD
  obtain ⟨hl1, hlk, hk⟩ := p.hl
  obtain ⟨fr, hfr, hga⟩ := hK Wp Wq P p.T.base p.hP hk
  obtain ⟨Lv, hml, -⟩ := model_frame_analytic P p.hP.1 p.l0 hl1 hlk
  refine ⟨fr, Lv, hfr, hga, hml, fun Y w hw a Q Lq hSq => ?_⟩
  obtain ⟨nf, fib, o, κ, Dop, -, hIn, ho, -, hΘ⟩ := hInD w hw.1 a
  have hwo : ∀ T ∈ Dop, T.word.length ≤ o := fun T hT => by
    obtain ⟨_, _, _, _, _, -, -, h, -⟩ := hIn.2.2 T hT
    omega
  have hSm : B.SmoothCoef (B.GPos p.T.base) Dop := by rw [← nfLeib_domL_eq]; exact hIn.1
  have hCm : B.Commutes p.T.base (B.GPos p.T.base) Dop := by rw [← nfLeib_domL_eq]; exact hIn.2.1
  obtain ⟨Q', L', -, hS', hLe⟩ := HL Wp Wq P p hInD w hw.1 a
  have hloc : Loc (gM P p.l0 Lv (D.positionted w) a) := loc_nfs hml (model_nf p.hP.1 hml hl1 hlk hw.1 a).2
  choose m b u Ct hCt hb hu hpt using fun s : Fin (o + 1) => normal_form_model_point P Lv p.hP.1 hml p.l0 hl1 hlk w hw.1 a s
  obtain ⟨lam, hlam⟩ := vander' o
  let ι := Σ s : Fin (o + 1), Fin (m s)
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  set Λ : ℝ := ∑ q, ∑ s, ‖lam q s‖ ^ 2 with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Cs : ℝ := ∑ s, Ct s with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun s _ => hCt s
  set Cw : ℝ := ∑ ρ' : M.Ty P, |(Top.cW P p.l0 w a ρ').re| with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Fintype.card ι, fun t => b (σ t).1 (σ t).2, fun t => u (σ t).1 (σ t).2, Cw * (Λ * Cs),
    fun t => hb _ _, fun t => hu _ _, ?_⟩
  intro F A hF hcc hA hOr hJ qq ρ c q hq hl hG
  set γ := TBB.bigPt P.r c with hγ
  have hGq : TBB.Gp p γ = MA.Gq P q := gp_eq p c q hq
  have hd : ∀ a, c a ≠ 0 := fun a => (hl.1 (1, c a) (by rw [hγ]; unfold TBB.bigPt; exact List.mem_ofFn.2 ⟨a, rfl⟩)).2
  set X : ℝ := ∏ l : Fin P.r, Complex.normSq (c l.castSucc) with hXdef
  set S : ℝ := Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) γ) * Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) γ) with hSdef
  have hXS : 0 ≤ X * S := mul_nonneg (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _) (mul_self_nonneg _)
  set Dn : ℝ := Complex.normSq ((∏ l : Fin P.r, c l.castSucc) * c (Fin.last P.r)) with hDn
  have hDn0 : 0 < Dn := Complex.normSq_pos.2 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hd _) (hd _))
  set Rs : Fin (o + 1) → ℝ := fun s => ∑ j, ∑ ρ', ‖MA.evQ P (MA.actA P (b s j * (u s j).prod)
    (trJKB p fr (B.JF p.T.base F)) ρ') q‖ ^ 2 with hRs
  have hRs0 : ∀ s, 0 ≤ Rs s := fun s => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∑ t, ∑ ρ', ‖MA.evQ P (MA.actA P (b (σ t).1 (σ t).2 * (u (σ t).1 (σ t).2).prod)
      (trJKB p fr (B.JF p.T.base F)) ρ') q‖ ^ 2 = ∑ s, Rs s := by
    rw [Equiv.sum_comp σ (fun x : ι => ∑ ρ', ‖MA.evQ P (MA.actA P (b x.1 x.2 * (u x.1 x.2).prod)
      (trJKB p fr (B.JF p.T.base F)) ρ') q‖ ^ 2), Fintype.sum_sigma]
  rw [hsum]
  have hn1 : (1 : ℝ) ≤ 2 * (P.r : ℝ) + P.k + 1 := by
    have := Nat.cast_nonneg (α := ℝ) P.r
    have := Nat.cast_nonneg (α := ℝ) P.k
    linarith
  have hthr := fun s : Fin (o + 1) => thr_arith CcL Cb P.r (2 * (P.r : ℝ) + P.k + 1) w.length o s (B.opOrder Dop) A
    (Nat.cast_nonneg _) hn1 (Nat.cast_nonneg _) (by push_cast at ho; exact ho)
    (by exact_mod_cast Nat.lt_succ_iff.1 s.2) (by exact_mod_cast opOrder_le Dop hwo) hA

  set Vs : Fin (o + 1) → (Wq →L[ℂ] Wp) := fun s =>
    p.V (p.Θ.Θ w a fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ (s : ℕ) : ℝ) : ℂ) • F g) γ with hVs
  have hG0 : 0 < MA.Gq P q := MA.Gq_pos P q
  have key : ∀ s : Fin (o + 1), X * S * ‖B.hsVec (Vs s)‖ ^ 2 ≤
      Ct s * MA.Gq P q ^ (2 * (s : ℕ)) * Dn⁻¹ ^ w.length * Rs s := by
    intro s
    set Fs : B.Mat P.k P.r → (Wq →L[ℂ] Wp) :=
      fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ (s : ℕ) : ℝ) : ℂ) • F g with hFs
    have hJs : B.JF p.T.base Fs ∈ FFKB p := jf_Gpow p s hJ
    have hT : WeakThresholdClauses.WeakDominationThreshold P.k P.r (A - (((2 * P.r + 2) * (s : ℕ) : ℕ) : ℝ)) (B.opOrder Dop) := by
      refine jdc_thrW _ _ 0 le_rfl ?_
      unfold nDim
      push_cast
      exact (hthr s).2
    have hH : ∀ g ∈ JF.Om P.k P.r p.T.base.z p.T.base.z',
        B.opApply Dop (B.JF p.T.base Fs) g = B.JF p.T.base (p.Θ.Θ w a Fs) g := fun g hg => by
      rw [PBN.jf_congr_pos p.T.base (hΘ Fs) (by rw [nfLeib_domL_eq]; exact jdc_om_sub_gpos _ hg)]
      exact orbital_commutes_on_open_set _ _ _ _ p.T.base _ (B.opOrder Dop) Fs Dop _ subset_rfl le_rfl hT
        (inCC_Gpow_smul _ _ s hcc _) (fun p' hp' f' hf' g hg => hCm p' hp' f' hf' g (jdc_om_sub_gpos _ hg)) g hg
    have e1 := sxV p (p.Θ.Θ w a Fs) c hd hG q hq
    have hR0 : 0 ≤ Ct s * MA.Gq P q ^ (2 * (s : ℕ)) * Dn⁻¹ ^ w.length * Rs s :=
      mul_nonneg (mul_nonneg (mul_nonneg (hCt s) (by positivity)) (by positivity)) (hRs0 s)
    rw [mul_assoc X]
    refine le_of_eq_of_le e1 ?_
    by_cases h0 : B.JF p.T.base (p.Θ.Θ w a Fs) (B.gq p.T.base q.1) = 0
    · rw [h0, VLem.hsV_zero, norm_zero]; simpa using hR0
    · rw [← parseval hfr]
      have ht : ∀ ρ', rawJ P p.T.base fr (B.JF p.T.base (p.Θ.Θ w a Fs)) ρ' q = MA.evQ P (MA.actA P
          (gM P p.l0 Lv (D.positionted w) a) (trJB P p.T.base fr (B.JF p.T.base Fs)) ρ') q := by
        rcases hOr with hLL | hFc
        · exact tie_FF hLL p hfr hga hml hw.1 a hloc hSm hCm hΘ hJs hH q h0
        · obtain ⟨⟨Φ, hΦ⟩, ht⟩ := tie_cpt p hfr hga hml hw.1 a (cpt_Gpow p s hFc)
          intro ρ'
          rw [← ht, evQ_trJB p.hP hk hfr hΦ]
      simp only [ht]
      have h2 := hpt s (trJB P p.T.base fr (B.JF p.T.base F)) (trJB P p.T.base fr (B.JF p.T.base Fs)) (fun ρ' q' => by
        rw [evQ_trJB_FF p hfr hJs, evQ_trJB_FF p hfr hJ]; exact rawJ_Gpow p.hP s F ρ' q') q
      have e2 : Complex.normSq ((∏ l, q.1.1 l) * q.1.2) = Dn := by rw [hDn, hq]
      rw [e2] at h2
      exact h2

  set v : Fin (Q' + 1) → (Wq →L[ℂ] Wp) := fun j => p.V (B.opApply (L' j) F) γ with hv
  have hz : p.V (fun _ => 0) γ = 0 := by
    have := vector_multiplication_holds Wp Wq P p (fun _ => 0) F γ hl hG
    simpa using this
  have hv0 : ∀ j : Fin (Q' + 1), o < j → v j = 0 := fun j hj => by
    rw [← hz]
    exact PBE.vecV_congrGPos _ _ _ _ fun g hg =>
      scoef_zero p hS' hwo hΘ hF (by rw [nfLeib_domL_eq]; exact hg) j hj
  have hVv : ∀ s : Fin (o + 1), ∑ j : Fin (o + 1), (((s : ℕ) : ℂ) ^ (j : ℕ)) •
      (if h : (j : ℕ) < Q' + 1 then v ⟨j, h⟩ else 0) = ((MA.Gq P q ^ (s : ℕ) : ℝ) : ℂ)⁻¹ • Vs s := by
    intro s
    have h1 := hLe (fun x => x ^ (s : ℕ)) (contDiff_id.pow _) F A hF hcc (hthr s).1 γ hl hG
    have hne : ((MA.Gq P q ^ (s : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hG0 _).ne'
    rw [← sum_trunc _ v hv0, eq_inv_smul_iff₀ hne, Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1.symm
    rw [nf_xD_iter_pow, hGq, smul_smul]
    congr 1
    push_cast; ring
  have hbd : ‖B.hsVec (p.V (B.opApply (Lq qq) F) γ)‖ ^ 2 ≤
      Λ * ∑ s : Fin (o + 1), (MA.Gq P q ^ (2 * (s : ℕ)))⁻¹ * ‖B.hsVec (Vs s)‖ ^ 2 := by
    have hS0 : 0 ≤ ∑ s : Fin (o + 1), (MA.Gq P q ^ (2 * (s : ℕ)))⁻¹ * ‖B.hsVec (Vs s)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    by_cases hqo : (qq : ℕ) < o + 1
    · have e1 : p.V (B.opApply (Lq qq) F) γ = if h : (qq : ℕ) < Q' + 1 then v ⟨qq, h⟩ else 0 := by
        split_ifs with h
        · exact PBE.vecV_congrGPos _ _ _ _ fun g hg => by
            rw [nf_scoef_unique p w a hSq hS' F hF g (by rw [nfLeib_domL_eq]; exact hg) qq, dif_pos (by omega)]
        · rw [← hz]
          exact PBE.vecV_congrGPos _ _ _ _ fun g hg => by
            rw [nf_scoef_unique p w a hSq hS' F hF g (by rw [nfLeib_domL_eq]; exact hg) qq, dif_neg (by omega)]
      have e2 := hlam _ (fun j : Fin (o + 1) => if h : (j : ℕ) < Q' + 1 then v ⟨j, h⟩ else 0) ⟨qq, hqo⟩
      simp only [hVv] at e2
      rw [e1, e2, tc_hsVec_sum]
      simp only [tc_hsVec_smul]
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
      simp only [norm_smul]
      refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (mul_le_mul ?_ (le_of_eq ?_) ?_ hΛ0)
      · exact Finset.single_le_sum (f := fun q => ∑ s, ‖lam q s‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hG0.le _), inv_pow, ← pow_mul,
          mul_comm (s : ℕ) 2]
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have e1 : p.V (B.opApply (Lq qq) F) γ = 0 := by
        rw [← hz]
        exact PBE.vecV_congrGPos _ _ _ _ fun g hg =>
          scoef_zero p hSq hwo hΘ hF (by rw [nfLeib_domL_eq]; exact hg) qq (by omega)
      rw [e1, VLem.hsV_zero, norm_zero]
      simpa using mul_nonneg hΛ0 hS0
  have h3 : X * S * ‖B.hsVec (p.V (B.opApply (Lq qq) F) γ)‖ ^ 2 ≤ Λ * Cs * Dn⁻¹ ^ w.length * ∑ s, Rs s := by
    refine le_trans (mul_le_mul_of_nonneg_left hbd hXS) ?_
    rw [mul_left_comm, mul_assoc Λ, mul_assoc Λ]
    refine mul_le_mul_of_nonneg_left ?_ hΛ0
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hp : 0 < MA.Gq P q ^ (2 * (s : ℕ)) := pow_pos hG0 _
    rw [mul_left_comm, inv_mul_le_iff₀ hp]
    refine le_trans (key s) ?_
    have : Ct s ≤ Cs := Finset.single_le_sum (f := Ct) (fun s _ => hCt s) (Finset.mem_univ s)
    have h4 : 0 ≤ MA.Gq P q ^ (2 * (s : ℕ)) * Dn⁻¹ ^ w.length * Rs s :=
      mul_nonneg (by positivity) (hRs0 s)
    nlinarith [mul_le_mul_of_nonneg_right this h4]
  have h5 := dH_sq_le p w a ρ c hG
  have h6 := hsVec_proj_le (p.TP.E ρ) (p.TP.idem ρ) (p.TP.selfAdj ρ) (p.V (B.opApply (Lq qq) F) γ)
  have hW0 : 0 ≤ Cw * (Dn / TBB.Gp p γ) ^ w.length := by positivity
  calc S * X * (Top.dH P p.l0 (TBB.TTp p) w γ a ρ ^ 2 *
        ‖B.hsVec ((p.TP.E ρ).comp (p.V (B.opApply (Lq qq) F) γ))‖ ^ 2)
      ≤ S * X * (Cw * (Dn / TBB.Gp p γ) ^ w.length * ‖B.hsVec (p.V (B.opApply (Lq qq) F) γ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 (sq_nonneg _) hW0) (by rw [mul_comm]; exact hXS)
    _ = Cw * (Dn / TBB.Gp p γ) ^ w.length * (X * S * ‖B.hsVec (p.V (B.opApply (Lq qq) F) γ)‖ ^ 2) := by ring
    _ ≤ Cw * (Dn / TBB.Gp p γ) ^ w.length * (Λ * Cs * Dn⁻¹ ^ w.length * ∑ s, Rs s) :=
        mul_le_mul_of_nonneg_left h3 hW0
    _ = _ := by
        rw [zpow_neg, zpow_natCast, div_pow, inv_pow]
        have := (pow_pos hDn0 w.length).ne'
        have := (pow_pos hG w.length).ne'
        field_simp
end Formalism.FourierDecayAlt.P.NormalFormRelations
