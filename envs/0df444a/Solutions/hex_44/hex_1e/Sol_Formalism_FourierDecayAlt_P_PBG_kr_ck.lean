-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.kr_ck
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:21:57.998089+00:00
-- url     : https://prove2.me/submissions/1f073e96-5a2f-4197-a0d6-ec2997a62897

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_af.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothWordsAll
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_da.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDomainMeasurable
import Definitions.hex_f7.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Theorems.hex_e8.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBG_inSS_pR
import Theorems.hex_21.hex_c5.Thm_Formalism_FourierDecayAlt_P_PBG_rho_pR
import Theorems.hex_e2.hex_66.Thm_Formalism_FourierDecayAlt_P_PBG_AdL_pR
import Theorems.hex_a9.hex_42.Thm_Formalism_FourierDecayAlt_P_PBG_kr_eq
import Theorems.hex_3d.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBG_ae_inR
import Theorems.hex_77.hex_fa.Thm_Formalism_FourierDecayAlt_P_PBG_isClosed_InR
import Theorems.hex_0f.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBG_W_zero_near
import Theorems.hex_33.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBG_inv_cont_GV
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
import Theorems.hex_8c.hex_02.Thm_Formalism_FourierDecayAlt_P_A6x4_psi_one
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
import Theorems.hex_81.hex_5f.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_rho
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_70.hex_be.Thm_Formalism_FourierDecayAlt_P_B6_inv_eq_hermitian_form_conjTranspose
import Theorems.hex_94.hex_51.Thm_Formalism_FourierDecayAlt_P_BesselCapelliCommutation_psi_one
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_45.hex_77.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_dLR_zero
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_4c.hex_6e.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_one
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_0c.hex_53.Thm_Formalism_FourierDecayAlt_P_ChartIntegralLocal_ck_at_of_chart
import Theorems.hex_0f.hex_1a.Thm_Formalism_FourierDecayAlt_P_ChartIntegralLocal_int_chart_loc
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_17.hex_fa.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_psi_one
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_7d.hex_15.Thm_Formalism_FourierDecayAlt_P_JFxG_cptInCC_G
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_b8.hex_c6.Thm_Formalism_FourierDecayAlt_P_ListSumInequalities_ckOn_zero
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_a0.hex_e9.Thm_Formalism_FourierDecayAlt_P_Qx4_psi_one
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_b1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Qx8_psi_one
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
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
import Theorems.hex_76.hex_c2.Thm_Formalism_FourierDecayAlt_P_SandwichRhoAction_dLR_rho
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_e7.hex_69.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_ckOn_rho
import Theorems.hex_ad.hex_8e.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_ckOn_zero
import Theorems.hex_36.hex_74.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_continuous_xiP
import Theorems.hex_92.hex_94.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_dLR_zero
import Theorems.hex_a9.hex_a9.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_norm_xiP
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
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a2.hex_cd.Thm_Formalism_QuantumDeterminants_BesselUnipotentEquiv_psi_one
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_3c.hex_d3.Thm_P2M_Formalism_FourierDecayAlt_P_B7_norm_pi__le_53d20754f3c3
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_8d.hex_03.Thm_PI_UnitaryGroupMassFormula_QnFFZero_psi_one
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : RealPlaceData k r Wp Wq) {F : Mat k r → (Wq →L[ℂ] Wp)} (hF : CkOn ⊤ (GV k r) F)
    {C : Set (Mat k r)} (hC : IsCompact C) (hz : ∀ g ∈ GV k r, g ∉ C → F g = 0) (m : ℕ) {x0 : Mat k r}
    (hx0 : x0 ∈ GV k r) :
    ∃ (U : Set (Mat k r)) (F' : Mat k r → (Wq →L[ℂ] Wp)), IsOpen U ∧ x0 ∈ U ∧
      ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞) F' U ∧ ∀ g ∈ U, g ∈ GV k r → Kr Bs F g = F' g := by
  classical
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarW'
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarN
  set μ := Bs.μW'.prod Bs.μN with hμ
  have hFm : CkOn (m : ℕ∞) (GV k r) F := Formalism.FourierDecayAlt.P.B5.ckOn_mono le_top hF

  obtain ⟨δ1, hδ1, hsub⟩ := Metric.mem_nhds_iff.1
    (Formalism.FourierDecayAlt.P.Ux10.dom_open.mem_nhds (Formalism.FourierDecayAlt.P.Ux10.zero_mem_dom (k := k) (r := r)))
  set δ := δ1 / 2 with hδ
  have hδp : 0 < δ := by rw [hδ]; linarith
  have hcl : Metric.closedBall (0 : Formalism.FourierDecayAlt.P.Ux10.J k r → ℝ) δ ⊆ Formalism.FourierDecayAlt.P.Ux10.Dom k r :=
    fun Y hY => hsub (Metric.closedBall_subset_ball (by rw [hδ]; linarith) hY)
  set K := Formalism.FourierDecayAlt.P.Ux10.chart x0 '' Metric.closedBall (0 : Formalism.FourierDecayAlt.P.Ux10.J k r → ℝ) δ with hKdef
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn ((Formalism.FourierDecayAlt.P.Ux10.chart_cd x0).continuousOn.mono hcl)
  have hKG : K ⊆ GV k r := by
    rintro _ ⟨Y, hY, rfl⟩
    exact Formalism.FourierDecayAlt.P.Ux10.chart_mem hx0 (hcl hY)
  have hmemK : ∀ Y ∈ Metric.ball (0 : Formalism.FourierDecayAlt.P.Ux10.J k r → ℝ) δ, Formalism.FourierDecayAlt.P.Ux10.chart x0 Y ∈ K :=
    fun Y hY => ⟨Y, Metric.ball_subset_closedBall hY, rfl⟩

  obtain ⟨c, hc⟩ := Formalism.FourierDecayAlt.P.JFxG.cptInCC_G hF hC hz 0 m
  have hbnd : ∀ u : List (Mat k r), (∀ X ∈ u, unitLie k r X) → u.length ≤ m → ∀ g ∈ GV k r,
      ‖dLR u [] F g‖ ≤ c := by
    intro u hu hl g hg
    have := hc.2 u [] hu (by simp) (by simpa using hl) g hg
    rwa [Real.rpow_zero, one_mul] at this

  have hW := Formalism.FourierDecayAlt.P.weyl_subgroup_compact k r Bs.z' Bs.z'_mem Bs.T'_pos
  set φ : Mat k r × Mat k r × Mat k r → Mat k r :=
    fun t => (Hpk k r * t.1ᴴ * Hpk k r) * t.2.1 * (Hpk k r * t.2.2ᴴ * Hpk k r) with hφ
  have hφc : Continuous φ :=
    ((continuous_const.matrix_mul continuous_fst.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
      (continuous_snd.fst) |>.matrix_mul
      ((continuous_const.matrix_mul continuous_snd.snd.matrix_conjTranspose).matrix_mul continuous_const)
  set Kn := φ '' (K ×ˢ C ×ˢ UWset k r Bs.z') with hKn
  have hKnc : IsCompact Kn := (hK.prod (hC.prod hW)).image hφc
  set S' : Set (Mt k r × Mt k r) := {ξ | (Matrix.of ξ.2 : Mat k r) ∈ Kn} with hS'
  have hS'c : IsClosed S' :=
    hKnc.isClosed.preimage (show Continuous (fun ξ : Mt k r × Mt k r => (Matrix.of ξ.2 : Mat k r)) from continuous_snd)
  have hS'm : MeasurableSet S' := hS'c.measurableSet

  have hWm : Bs.μW' Set.univ < ⊤ := by
    have h1 : Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'} < ⊤ :=
      Bs.haarW'.finite_compact _ hW
    calc Bs.μW' Set.univ ≤ Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'} +
          Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'}ᶜ := by
          rw [← Set.union_compl_self {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'}]
          exact measure_union_le _ _
      _ < ⊤ := by
          have h2 : Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'}ᶜ = 0 := Bs.haarW'.conc
          rw [h2, add_zero]; exact h1
  have hNm : Bs.μN {x : Mt k r | (Matrix.of x : Mat k r) ∈ Kn} < ⊤ := Bs.haarN.finite_compact _ hKnc
  have hS'fin : μ S' < ⊤ := by
    have e : S' = Set.univ ×ˢ {x : Mt k r | (Matrix.of x : Mat k r) ∈ Kn} := by
      ext ξ; simp [hS']
    rw [e, hμ, Measure.prod_prod]
    exact ENNReal.mul_lt_top hWm hNm
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hbnd [] (by simp) (by simp) 1 Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_one)
  set β : Mt k r × Mt k r → ℝ := S'.indicator (fun _ => c) with hβ
  have hβI : Integrable β μ :=
    (integrableOn_const (μ := μ) (s := S') (C := c) hS'fin.ne).integrable_indicator hS'm

  set hfam : Mt k r × Mt k r → Mat k r → (Wq →L[ℂ] Wp) :=
    fun ξ => if InR Bs ξ then rho Bs (pR ξ) F else fun _ => 0 with hfamdef
  have hsel : ∀ ξ (u v : List (Mat k r)),
      dLR u v (hfam ξ) = if InR Bs ξ then dLR u v (rho Bs (pR ξ) F) else fun _ => 0 := by
    intro ξ u v
    by_cases hξ : InR Bs ξ
    · simp only [hfamdef, if_pos hξ]
    · simp only [hfamdef, if_neg hξ]; exact Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet.dLR_zero u v
  have hunit : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), ∀ X ∈ w.map Formalism.FourierDecayAlt.P.Ux10.Lt, unitLie k r X := by
    intro w X hX
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hX
    exact Formalism.FourierDecayAlt.P.Ux10.Lt_unit i
  have hmapAd : ∀ ξ (u : List (Mat k r)), u.map (AdL (pR ξ)) = u := by
    intro ξ u
    have e : AdL (pR ξ) = id := funext (AdL_pR ξ)
    rw [e, List.map_id]

  have hform : ∀ (w : List (Formalism.FourierDecayAlt.P.Ux10.J k r)) ξ (y : Mat k r), InR Bs ξ →
      dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] (hfam ξ) y =
        (dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F (y * Matrix.of ξ.2 * Matrix.of ξ.1)).comp
          (Bs.π' (Matrix.of ξ.1)⁻¹) := by
    intro w ξ y hξ
    rw [hsel, if_pos hξ, Formalism.FourierDecayAlt.P.SandwichRhoAction.dLR_rho Bs (inSS_pR Bs hξ), hmapAd, List.map_nil, rho_pR]
  have hSm : MeasurableSet {ξ : Mt k r × Mt k r | InR Bs ξ} := (isClosed_InR Bs).measurableSet
  have hres : μ.restrict {ξ : Mt k r × Mt k r | InR Bs ξ} = μ := Measure.restrict_eq_self_of_ae_mem (ae_inR Bs)
  have hSGV : ∀ ξ, InR Bs ξ → (Matrix.of ξ.1 : Mat k r) ∈ GV k r ∧ (Matrix.of ξ.2 : Mat k r) ∈ GV k r :=
    fun ξ h => ⟨h.1.1, h.2.1⟩

  have hM : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length ≤ m → ∀ Y ∈ Metric.ball (0 : Formalism.FourierDecayAlt.P.Ux10.J k r → ℝ) δ,
      AEStronglyMeasurable (fun ξ => dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] (hfam ξ) (Formalism.FourierDecayAlt.P.Ux10.chart x0 Y)) μ := by
    intro w hw Y hY
    set y := Formalism.FourierDecayAlt.P.Ux10.chart x0 Y with hydef
    have hy : y ∈ GV k r := hKG (hmemK Y hY)
    have hd : ContinuousOn (dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F) (GV k r) := by
      rw [Formalism.FourierDecayAlt.P.B4.dLR_eq]
      refine Formalism.FourierDecayAlt.P.B5.ckOn_continuousOn (m := ((0 : ℕ) : ℕ∞)) ?_
      exact smooth_on_of_word_derivatives _ (allLie_lr (hunit w) (by simp)) 0 (Formalism.FourierDecayAlt.P.B5.ckOn_mono le_top hF)
    have hf1 : Continuous (fun ξ : Mt k r × Mt k r => y * (Matrix.of ξ.2 : Mat k r) * (Matrix.of ξ.1 : Mat k r)) :=
      (continuous_const.matrix_mul continuous_snd).matrix_mul continuous_fst
    have hmap1 : Set.MapsTo (fun ξ : Mt k r × Mt k r => y * (Matrix.of ξ.2 : Mat k r) * (Matrix.of ξ.1 : Mat k r))
        {ξ | InR Bs ξ} (GV k r) := fun ξ h =>
      Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul hy (hSGV ξ h).2) (hSGV ξ h).1
    have hg1 : ContinuousOn (fun ξ : Mt k r × Mt k r => Bs.π' ((Matrix.of ξ.1 : Mat k r))⁻¹) {ξ | InR Bs ξ} := by
      refine Bs.π'_cont.comp (inv_cont_GV.comp continuous_fst.continuousOn fun ξ h => (hSGV ξ h).1) ?_
      intro ξ h
      exact Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv h.1
    have hG : ContinuousOn (fun ξ : Mt k r × Mt k r =>
        (dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F (y * Matrix.of ξ.2 * Matrix.of ξ.1)).comp
          (Bs.π' (Matrix.of ξ.1)⁻¹)) {ξ | InR Bs ξ} :=
      (hd.comp hf1.continuousOn hmap1).clm_comp hg1
    have hGm := hG.aestronglyMeasurable (μ := μ) hSm
    rw [hres] at hGm
    refine hGm.congr ?_
    filter_upwards [ae_inR Bs] with ξ hξ
    exact (hform w ξ y hξ).symm

  have hβ0 : ∀ ξ, 0 ≤ β ξ := fun ξ => Set.indicator_nonneg (fun _ _ => hc0) ξ
  have hbd : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length ≤ m → ∀ Y ∈ Metric.ball (0 : Formalism.FourierDecayAlt.P.Ux10.J k r → ℝ) δ,
      ∀ ξ, ‖dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] (hfam ξ) (Formalism.FourierDecayAlt.P.Ux10.chart x0 Y)‖ ≤ β ξ := by
    intro w hw Y hY ξ
    set y := Formalism.FourierDecayAlt.P.Ux10.chart x0 Y with hydef
    have hyK : y ∈ K := hmemK Y hY
    have hy : y ∈ GV k r := hKG hyK
    by_cases hξ : InR Bs ξ
    · rw [hform w ξ y hξ]
      set q := y * (Matrix.of ξ.2 : Mat k r) * (Matrix.of ξ.1 : Mat k r) with hq
      have hqG : q ∈ GV k r :=
        Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul hy (hSGV ξ hξ).2) (hSGV ξ hξ).1
      have h1 : ‖(dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F q).comp (Bs.π' (Matrix.of ξ.1 : Mat k r)⁻¹)‖ ≤
          ‖dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F q‖ := by
        calc _ ≤ ‖dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F q‖ * ‖Bs.π' (Matrix.of ξ.1 : Mat k r)⁻¹‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F q‖ * 1 :=
              mul_le_mul_of_nonneg_left (Formalism.FourierDecayAlt.P.B7.norm_pi'_le Bs (Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hξ.1))
                (norm_nonneg _)
          _ = _ := mul_one _
      refine h1.trans ?_
      by_cases hqC : q ∈ C
      · have hmem : ξ ∈ S' := by
          show (Matrix.of ξ.2 : Mat k r) ∈ Kn
          refine ⟨(y, q, (Matrix.of ξ.1 : Mat k r)), ⟨hyK, hqC, hξ.1⟩, ?_⟩
          have hyu : IsUnit y.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hy
          have hhu : IsUnit (Matrix.of ξ.1 : Mat k r).det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hξ.1.1
          simp only [hφ]
          rw [← Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hy, ← Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hξ.1.1, hq]
          rw [show y⁻¹ * (y * (Matrix.of ξ.2 : Mat k r) * (Matrix.of ξ.1 : Mat k r)) * (Matrix.of ξ.1 : Mat k r)⁻¹ =
            (y⁻¹ * y) * (Matrix.of ξ.2 : Mat k r) * ((Matrix.of ξ.1 : Mat k r) * (Matrix.of ξ.1 : Mat k r)⁻¹) by
              simp only [Matrix.mul_assoc]]
          rw [Matrix.nonsing_inv_mul _ hyu, Matrix.mul_nonsing_inv _ hhu, Matrix.one_mul, Matrix.mul_one]
        rw [hβ, Set.indicator_of_mem hmem]
        exact hbnd _ (hunit w) (by simpa using hw) q hqG
      · have h0 : dLR (w.map Formalism.FourierDecayAlt.P.Ux10.Lt) [] F q = 0 := by
          rw [Formalism.FourierDecayAlt.P.B4.dLR_eq]
          exact W_zero_near _ (allLie_lr (hunit w) (by simp)) hC.isClosed.isOpen_compl
            (fun g hg hgC => hz g hg hgC) q hqG hqC
        rw [h0, norm_zero]
        exact hβ0 ξ
    · rw [hsel, if_neg hξ, norm_zero]
      exact hβ0 ξ
  have hh : ∀ ξ, CkOn ((m : ℕ) : ℕ∞) (GV k r) (hfam ξ) := by
    intro ξ
    by_cases hξ : InR Bs ξ
    · simp only [hfamdef, if_pos hξ]; exact ckOn_rho Bs (inSS_pR Bs hξ) hFm
    · simp only [hfamdef, if_neg hξ]; exact Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet.ckOn_zero _
  have hpRc : Continuous (fun ξ : Mt k r × Mt k r => pR ξ) := continuous_const.prodMk continuous_id
  have hAL := int_chart_loc (fun ξ => Formalism.FourierDecayAlt.JF.xiP Bs (pR ξ)) (fun ξ => Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet.norm_xiP Bs _)
    ((Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet.continuous_xiP Bs).comp hpRc).aestronglyMeasurable hfam m hh hx0 hδp hcl hM β hβI hbd
  have hxi : ∀ ξ, Formalism.FourierDecayAlt.JF.xiP Bs (pR ξ) = star (psi k r Bs.z' cStd (Matrix.of ξ.2)) := by
    intro ξ
    simp only [Formalism.FourierDecayAlt.JF.xiP, pR, Equiv.apply_symm_apply, Formalism.FourierDecayAlt.P.BesselCapelliCommutation.psi_one Bs.z_mem, one_mul]
  have hAL' : ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞) (fun Y => Kr Bs F (Formalism.FourierDecayAlt.P.Ux10.chart x0 Y))
      (Metric.ball 0 δ) := by
    refine hAL.congr fun Y _ => ?_
    show Kr Bs F _ = _
    rw [kr_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_inR Bs] with ξ hξ
    simp only [hfamdef, if_pos hξ, hxi]
  exact ck_at_of_chart hx0 hδp hAL'
end Formalism.FourierDecayAlt.P.PBG
