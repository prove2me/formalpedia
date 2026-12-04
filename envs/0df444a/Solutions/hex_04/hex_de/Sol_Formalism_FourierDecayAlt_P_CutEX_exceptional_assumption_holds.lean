-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.exceptional_assumption_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:39:07.426353+00:00
-- url     : https://prove2.me/submissions/222b9680-94b4-437a-9251-a5b4ba8844a1

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
import Definitions.hex_ac.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransportToLastLevel
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_56.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
import Theorems.hex_42.hex_70.Thm_Formalism_FourierDecayAlt_P_CutEX_isOpen_UT
import Theorems.hex_fe.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutEX_omX_zero
import Theorems.hex_40.hex_47.Thm_Formalism_FourierDecayAlt_P_CutEX_parFam_slice
import Theorems.hex_85.hex_09.Thm_Formalism_FourierDecayAlt_P_CutEX_det_upUni
import Theorems.hex_a7.hex_f2.Thm_Formalism_FourierDecayAlt_P_CutEX_isClosed_KU
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_98.hex_75.Thm_Formalism_FourierDecayAlt_P5_Rad_GGl_uw
import Theorems.hex_48.hex_3a.Thm_Formalism_FourierDecayAlt_P5_act_mul
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_5f.hex_af.Thm_Formalism_FourierDecayAlt_P_GramProductIdentities_act_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_1b.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_mul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_4a.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBN_radExists
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_eb.hex_c5.Thm_Formalism_FourierDecayAlt_P_Qx3_uw_glev
import Theorems.hex_6c.hex_8a.Thm_Formalism_FourierDecayAlt_P_Qx4_glev_mul
import Theorems.hex_b0.hex_de.Thm_Formalism_FourierDecayAlt_P_Qx4_uw_glev
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_db.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx8_GGl_cont
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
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
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_b5.hex_ef.Thm_Formalism_FourierDecayAlt_P_Topx1_act_mul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_9c.hex_5f.Thm_Formalism_FourierDecayAlt_P_admissible_of_range
import Theorems.hex_11.hex_cd.Thm_Formalism_FourierDecayAlt_P_exists_compact_cutoff_coefficient
import Theorems.hex_8d.hex_d1.Thm_Formalism_FourierDecayAlt_P_frame_transport_to_last_level
import Theorems.hex_e8.hex_7e.Thm_Formalism_FourierDecayAlt_Q_EabLie_glev_mul
import Theorems.hex_2e.hex_b8.Thm_Formalism_FourierDecayAlt_Q_TPresLie_glev_mul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_a4.hex_53.Thm_P2M_Formalism_FourierDecayAlt_P_PBP_act_smul__0e6122cf5a77
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_52.hex_4e.Thm_QmCapCommW_glev_mul
import Theorems.hex_d4.hex_d7.Thm_QnRdSkewW_glev_mul
import Theorems.hex_30.hex_7f.Thm_QnYLeibnizW_glev_mul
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
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutEX
theorem _root_.solution : Asm := by
  intro hUw hST hPS hPR hPSupp hPE hMk hMC hTP hZx hHF hRST hROF hRE hRT hFP hRW hPicS
  intro Wp Wq _ _ _ _ _ _ P p F w X μ L st Cb X₀ μ₀ L₀ st₀ hD hD₀ hTL hdd hF hcut e h hh
  classical
  have hr0 : P.r - P.r = 0 := by omega

  obtain ⟨F₁, hF₁, hloc, hsl, K₁, hK₁c, hK₁0, hK₁⟩ := exists_compact_cutoff_coefficient p F hF h hh
  have hT₁ : TopCls p.T.base F₁ := ⟨hF₁, K₁, hK₁c, hK₁0, fun g _ hne => hK₁ g hne⟩

  set u : Wd.Ix (Fin w.length) → B.Mat P.k P.r → (Wq →L[ℂ] Wp) :=
    fun e' => D.uwG P.k P.r p.T.base.z p.T.base.z' F₁ P.r le_rfl w e' with hu
  have hTu : ∀ e', TopCls p.T.base (u e') := fun e' => hUw Wp Wq P p F₁ hT₁ w e'

  have hAdm : Fr.admitted st (D.positionted w) :=
    admissible_of_range Wp Wq (JC.parLev P P.r) _ _ _ _ X μ L st p.l0 w p.hl.1 p.hl.2.1 hD hcut
  have hAdm₀ : Fr.admitted st₀ (D.positionted w) :=
    admissible_of_range Wp Wq P _ _ _ _ X₀ μ₀ L₀ st₀ p.l0 w p.hl.1 p.hl.2.1 hD₀ hcut

  set Ψf : (Fin P.r → Fin P.r → ℂ) → Wd.Ix (Fin w.length) → Mt P.k (P.r - P.r) → (Wq →L[ℂ] Wp) :=
    fun Z e' y => if (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then
      pbTop p (u e') (Matrix.of Z) (Matrix.of y) else 0 with hΨfdef
  have hΨf_pos : ∀ Z e' y, (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' →
      Ψf Z e' y = pbTop p (u e') (Matrix.of Z) (Matrix.of y) := fun Z e' y hq => if_pos hq
  have hΨUT : ∀ e' (q : (Fin P.r → Fin P.r → ℂ) × Mt P.k (P.r - P.r)),
      q ∉ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' → Ψf q.1 e' q.2 = 0 := fun e' q hq => if_neg hq
  have hΨsm : ∀ e', PBI.ParFam P.k (P.r - P.r) (UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z')
      (fun q => Ψf q.1 e' q.2) := by
    intro e' q₀ hq₀ hq₀G
    obtain ⟨U, Fe, hU, hq₀U, hFe, hag⟩ := hPS Wp Wq P p (u e') (hTu e') q₀ hq₀ hq₀G
    exact ⟨U ∩ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z', Fe, hU.inter (isOpen_UT _ _ _ _), ⟨hq₀U, hq₀⟩,
      hFe.mono Set.inter_subset_left, fun q hq hqG => (hΨf_pos q.1 e' q.2 hq.2).trans (hag q hq.1 hqG)⟩
  have hΨsupp : ∀ e', ∃ K : Set ((Fin P.r → Fin P.r → ℂ) × Mt P.k (P.r - P.r)), IsCompact K ∧
      K ⊆ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' ∧
      ∀ q : (Fin P.r → Fin P.r → ℂ) × Mt P.k (P.r - P.r), Matrix.of q.2 ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) →
        Ψf q.1 e' q.2 ≠ 0 →
        ∃ v : Matrix (Fin P.r) (Fin P.r) ℂ, Formalism.DoubleCosetMeasures.IsUpUni v ∧ (Matrix.of.symm (Matrix.of q.1 * v), q.2) ∈ K :=
    by
    intro e'
    obtain ⟨K, hKc, hKU, hK⟩ := hPSupp Wp Wq P p (u e') (hTu e')
    refine ⟨K, hKc, hKU, fun q hqG hne => ?_⟩
    by_cases hq : q ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z'
    · rw [hΨf_pos q.1 e' q.2 hq] at hne
      exact hK q hq.1 hqG hne
    · exact absurd (hΨUT e' q hq) hne
  choose Ku hKuc hKuU hKu using hΨsupp
  have hΨex : ∀ (Z : Fin P.r → Fin P.r → ℂ) (e' : Wd.Ix (Fin w.length)),
      ∃ Ψ : Q.RadSp (JC.parLev P P.r).k (JC.parLev P P.r).r (p.T.bs P.r).z (p.T.bs P.r).z' (p.T.bs P.r).π
          (p.T.bs P.r).π',
        ∀ c y, Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) →
          (Ψ : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) c (Matrix.of y) = Ψf Z e' y := by
    intro Z e'
    by_cases hZ : (Matrix.of Z).det ≠ 0
    · obtain ⟨Ψ, hΨ⟩ := hROF Wp Wq P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (p.T.bs P.r).π (p.T.bs P.r).π'
        (fun g => pbTop p (u e') (Matrix.of Z) g) (parFam_slice (hPS Wp Wq P p (u e') (hTu e')) Z hZ)
        (fun g hg hG h₁ hh₁ h₂ hh₂ => hPE Wp Wq P p (u e') (hTu e') (Matrix.of Z) hZ g hg h₁ hh₁ h₂ hh₂)
      refine ⟨Ψ, fun c y hy => ?_⟩
      by_cases hG : 0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Matrix.of y)
      · exact (hΨ (c, Matrix.of y) ⟨omX_zero c, hy, hG⟩).trans (hΨf_pos Z e' y ⟨hZ, hG⟩).symm
      · exact (Ψ.2.1 (c, Matrix.of y) (fun hx => hG hx.2.2)).trans
          (hΨUT e' (Z, y) (fun hq => hG hq.2)).symm
    · refine ⟨0, fun c y hy => ?_⟩
      show (0 : Wq →L[ℂ] Wp) = _
      symm
      exact hΨUT e' (Z, y) (fun hq => hZ hq.1)
  choose Ψ hΨ using hΨex

  obtain ⟨Φf, hΦval, hΦsm, hΦsupp, hΦswap⟩ := hFP Wp Wq P p X μ L st hD w hAdm (Fin P.r → Fin P.r → ℂ)
    (UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z') (isOpen_UT _ _ _ _) (fun q hq => ⟨trivial, hq.2⟩) Ψ Ψf
    (fun Z e' c y hy => hΨ Z e' c y hy) hΨsm
  set K : Set ((Fin P.r → Fin P.r → ℂ) × Mt P.k (P.r - P.r)) := ⋃ e', Ku e' with hKdef
  have hKc : IsCompact K := isCompact_iUnion hKuc
  have hKU : K ⊆ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' := Set.iUnion_subset hKuU
  set K'' : Set ((Fin P.r → Fin P.r → ℂ) × Mt P.k (P.r - P.r)) :=
    {q | ∃ v : Matrix (Fin P.r) (Fin P.r) ℂ, Formalism.DoubleCosetMeasures.IsUpUni v ∧ (Matrix.of.symm (Matrix.of q.1 * v), q.2) ∈ K}
    with hK''def
  have hK''cl : closure K'' = K'' := (isClosed_KU hKc (fun q hq => (hKU hq).1)).closure_eq
  have hΦ0 : ∀ q, q ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' →
      Matrix.of q.2 ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) → q ∉ K'' → Φf q.1 e q.2 = 0 := by
    intro q hq hqG hqK
    refine hΦsupp K'' (fun e' q' hq' hnot => ?_) e q hq hqG ?_
    · by_contra hne
      obtain ⟨v, hv, hvK⟩ := hKu e' q' hq' hne
      exact hnot ⟨v, hv, Set.mem_iUnion.2 ⟨e', hvK⟩⟩
    · rw [hK''cl]; exact hqK

  have hΨR : ∀ (Z : Fin P.r → Fin P.r → ℂ) (v : Matrix (Fin P.r) (Fin P.r) ℂ), Formalism.DoubleCosetMeasures.IsUpUni v → ∀ e',
      Ψ (Matrix.of.symm (Matrix.of Z * v)) e' = psiU p v • Ψ Z e' := by
    intro Z v hv e'
    refine hRE Wp Wq P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (p.T.bs P.r).π (p.T.bs P.r).π' _ _ fun x hx => ?_
    show (Ψ (Matrix.of.symm (Matrix.of Z * v)) e' : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2 =
      psiU p v • (Ψ Z e' : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2
    have h1 := hΨ (Matrix.of.symm (Matrix.of Z * v)) e' x.1 (Matrix.of.symm x.2) hx.2.1
    have h2 := hΨ Z e' x.1 (Matrix.of.symm x.2) hx.2.1
    refine h1.trans ?_
    refine Eq.trans ?_ (congrArg (fun X => psiU p v • X) h2.symm)
    have hd : (Matrix.of (Matrix.of.symm (Matrix.of Z * v))).det = (Matrix.of Z).det := by
      simp [Matrix.det_mul, det_upUni hv]
    by_cases hq : (Z, Matrix.of.symm x.2) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z'
    · have hq' : (Matrix.of.symm (Matrix.of Z * v), Matrix.of.symm x.2) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' :=
        ⟨hd ▸ hq.1, hq.2⟩
      rw [hΨf_pos _ e' _ hq', hΨf_pos _ e' _ hq]
      exact hPR Wp Wq P p (u e') (hTu e') (Matrix.of Z) v x.2 hv
    · have hq' : (Matrix.of.symm (Matrix.of Z * v), Matrix.of.symm x.2) ∉ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' :=
        fun h' => hq ⟨hd ▸ h'.1, h'.2⟩
      rw [hΨUT e' (_, _) hq', hΨUT e' (_, _) hq, smul_zero]
  have hΦR : ∀ (Z : Fin P.r → Fin P.r → ℂ) (y : Mt P.k (P.r - P.r)) (v : Matrix (Fin P.r) (Fin P.r) ℂ),
      Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) → Formalism.DoubleCosetMeasures.IsUpUni v →
      Φf (Matrix.of.symm (Matrix.of Z * v)) e y = psiU p v • Φf Z e y := by
    intro Z y v hy hv
    rw [← hΦval _ e (fun _ => 0) y hy, ← hΦval Z e (fun _ => 0) y hy]
    have : Ψ (Matrix.of.symm (Matrix.of Z * v)) = fun e' => psiU p v • Ψ Z e' := funext (hΨR Z v hv)
    rw [this]
    erw [Formalism.FourierDecayAlt.P.PBP.act_smul']
    rfl

  obtain ⟨b, b', β, κ, hb, hbc, hb', hb'c, hκ, hβ, hK', hmk⟩ := hMk Wp Wq P p
  obtain ⟨K', hK'c, hK'U, hK'mem⟩ := hK' K hKc hKU
  classical
  set Φ₀ : (Fin P.r → Fin P.r → ℂ) → Mt P.k (P.r - P.r) → (Wq →L[ℂ] Wp) :=
    fun Z y => if (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then κ⁻¹ • Φf Z e y else 0 with hΦ₀def
  set Φβ : (Fin P.r → Fin P.r → ℂ) → Mt P.k (P.r - P.r) → (Wq →L[ℂ] Wp) :=
    fun Z' y' => ((β Z' : ℝ) : ℂ) • Φ₀ Z' y' with hΦβdef
  have hΦβsm : PBI.ParFam P.k (P.r - P.r) (UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z') (fun q => Φβ q.1 q.2) := by
    intro q₀ hq₀ hq₀G
    obtain ⟨U, Fe, hU, hq₀U, hFe, hag⟩ := hΦsm e q₀ hq₀ hq₀G
    have hβq : ContDiffOn ℝ ∞ (fun q : (Fin P.r → Fin P.r → ℂ) × Mt P.k (P.r - P.r) => β q.1)
        (UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z') :=
      hβ.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
    refine ⟨U ∩ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z', fun q => β q.1 • κ⁻¹ • Fe q, hU.inter (isOpen_UT _ _ _ _),
      ⟨hq₀U, hq₀⟩, ?_, fun q hq hqG => ?_⟩
    · exact (hβq.mono Set.inter_subset_right).smul ((hFe.const_smul κ⁻¹).mono Set.inter_subset_left)
    · show ((β q.1 : ℝ) : ℂ) • (if (q.1, q.2) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then
          κ⁻¹ • Φf q.1 e q.2 else 0) = β q.1 • κ⁻¹ • Fe q
      rw [if_pos hq.2, Complex.coe_smul]
      rw [show Φf q.1 e q.2 = Fe q from hag q hq.1 hqG]
  have hΦβK : ∀ q, Matrix.of q.2 ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) → q ∉ K' → Φβ q.1 q.2 = 0 := by
    intro q hqG hqK
    show ((β q.1 : ℝ) : ℂ) • (if (q.1, q.2) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then
        κ⁻¹ • Φf q.1 e q.2 else 0) = 0
    by_cases hβ0 : β q.1 = 0
    · rw [hβ0]; simp
    split_ifs with hq
    · have hqK'' : q ∉ K'' := fun h' => hqK (hK'mem q hq.1 hβ0 h')
      rw [hΦ0 q hq hqG hqK'', smul_zero, smul_zero]
    · rw [smul_zero]
  set F₂ := F2 b b' Φβ with hF₂def
  have hT₂ : TopCls p.T.base F₂ := hMC Wp Wq P p b b' hb hbc hb' hb'c Φβ hΦβsm K' hK'c hK'U hΦβK

  have hE₀ : ∀ (Z : Fin P.r → Fin P.r → ℂ) (y : Mt P.k (P.r - P.r)),
      Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) → ∀ h₁ ∈ UWset P.k (P.r - P.r) (p.T.bs P.r).z,
      ∀ h₂ ∈ UWset P.k (P.r - P.r) (p.T.bs P.r).z',
        Φ₀ Z (Matrix.of.symm (h₁ * Matrix.of y * h₂)) = ((p.T.bs P.r).π h₁).comp ((Φ₀ Z y).comp ((p.T.bs P.r).π' h₂)) := by
    intro Z y hy h₁ hh₁ h₂ hh₂
    have hGG : Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (h₁ * Matrix.of y * h₂) =
        Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Matrix.of y) := Formalism.FourierDecayAlt.P5.Rad.GGl_uw hh₁ hh₂ _
    have hy' : h₁ * Matrix.of y * h₂ ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) :=
      Formalism.FourierDecayAlt.P.Qx8.glev_mul (Formalism.FourierDecayAlt.P.Qx8.glev_mul (Formalism.FourierDecayAlt.P.Qx8.uw_glev _ hh₁) hy)
        (Formalism.FourierDecayAlt.P.Qx8.uw_glev _ hh₂)
    have hiff : (Z, Matrix.of.symm (h₁ * Matrix.of y * h₂)) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' ↔
        (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        change 0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (h₁ * Matrix.of y * h₂) at h2
        rw [hGG] at h2; exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        show 0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (h₁ * Matrix.of y * h₂)
        rw [hGG]; exact h2
    show (if (Z, Matrix.of.symm (h₁ * Matrix.of y * h₂)) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then
        κ⁻¹ • Φf Z e (Matrix.of.symm (h₁ * Matrix.of y * h₂)) else 0) =
      ((p.T.bs P.r).π h₁).comp ((if (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then κ⁻¹ • Φf Z e y else 0).comp
        ((p.T.bs P.r).π' h₂))
    by_cases hq : (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z'
    · rw [if_pos (hiff.2 hq), if_pos hq]
      have e1 := hΦval Z e (fun _ => 0) (Matrix.of.symm (h₁ * Matrix.of y * h₂)) hy'
      have e2 := hΦval Z e (fun _ => 0) y hy
      have hx : ((fun _ => 0, Matrix.of y) : (Fin (JC.parLev P P.r).r → ℂ) × Q.Mx P.k (P.r - P.r)) ∈
          Q.DomR (JC.parLev P P.r).k (JC.parLev P P.r).r (p.T.bs P.r).z (p.T.bs P.r).z' := ⟨omX_zero _, hy, hq.2⟩
      have e3 := (P5.act (Fr.ofWord L st (D.positionted w)).F (Ψ Z) e).2.2.2 _ hx h₁ hh₁ h₂ hh₂
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← e1, ← e2]
      exact congrArg (fun X => κ⁻¹ • X) e3
    · rw [if_neg (fun h' => hq (hiff.1 h')), if_neg hq]
      simp
  have hR₀ : ∀ (Z : Fin P.r → Fin P.r → ℂ) (y : Mt P.k (P.r - P.r)) (v : Matrix (Fin P.r) (Fin P.r) ℂ),
      (Matrix.of Z).det ≠ 0 → Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) → Formalism.DoubleCosetMeasures.IsUpUni v →
      Φ₀ (Matrix.of.symm (Matrix.of Z * v)) y = psiU p v • Φ₀ Z y := by
    intro Z y v hZ hy hv
    have hiff : (Matrix.of.symm (Matrix.of Z * v), y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' ↔
        (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' := by
      have hd : (Matrix.of (Matrix.of.symm (Matrix.of Z * v))).det = (Matrix.of Z).det := by
        simp [Matrix.det_mul, det_upUni hv]
      exact ⟨fun h' => ⟨hd ▸ h'.1, h'.2⟩, fun h' => ⟨hd.symm ▸ h'.1, h'.2⟩⟩
    show (if (Matrix.of.symm (Matrix.of Z * v), y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then
        κ⁻¹ • Φf (Matrix.of.symm (Matrix.of Z * v)) e y else 0) =
      psiU p v • (if (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then κ⁻¹ • Φf Z e y else 0)
    by_cases hq : (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z'
    · rw [if_pos (hiff.2 hq), if_pos hq, hΦR Z y v hy hv, smul_comm]
    · rw [if_neg (fun h' => hq (hiff.1 h')), if_neg hq, smul_zero]
  have hmkΦ : ∀ (Z : Fin P.r → Fin P.r → ℂ) (y : Mt P.k (P.r - P.r)), (Matrix.of Z).det ≠ 0 →
      Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) →
      pbTop p F₂ (Matrix.of Z) (Matrix.of y) = κ • Φ₀ Z y :=
    fun Z y hZ hy => hmk Φ₀ hE₀ hR₀ Z y hZ hy
  have hF₂val : ∀ (Z : Fin P.r → Fin P.r → ℂ) (y : Mt P.k (P.r - P.r)),
      (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' → Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) →
      pbTop p F₂ (Matrix.of Z) (Matrix.of y) = Φf Z e y := by
    intro Z y hq hy
    rw [hmkΦ Z y hq.1 hy]
    show κ • (if (Z, y) ∈ UT P.k P.r (p.T.bs P.r).z (p.T.bs P.r).z' then κ⁻¹ • Φf Z e y else 0) = _
    rw [if_pos hq, smul_smul, mul_inv_cancel₀ hκ, one_smul]

  have hVopen : IsOpen {y : Mt P.k (P.r - P.r) | 0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Matrix.of y)} :=
    isOpen_lt continuous_const ((Formalism.FourierDecayAlt.P.Qx8.GGl_cont _ _ _ _).comp continuous_id)
  have hkey : ∀ (h' : C.LPt) (hh' : D.IsLocPt h' P.r)
      (Ψh : Wd.Ix (Fin w.length) → Q.RadSp (JC.parLev P P.r).k (JC.parLev P P.r).r (p.T.bs P.r).z (p.T.bs P.r).z'
        (p.T.bs P.r).π (p.T.bs P.r).π'),
      (∀ e', Top.IsRadOf (JC.parLev P P.r) (p.T.bs P.r) (Ψh e')
        (D.castF (by rw [hh'.2]; rfl) (D.sliceAt P.k P.r p.T.base.z p.T.base.z' (u e') h'))) →
      ∀ (c : Fin (JC.parLev P P.r).r → ℂ) (γ : B.Mat P.k (P.r - P.r)), γ ∈ B.GV P.k (P.r - P.r) →
        0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' γ →
        B.JF (p.T.bs P.r) (D.castF (by rw [hh'.2]) (D.sliceAt P.k P.r p.T.base.z p.T.base.z' F₂ h')) γ =
          (P5.act (Fr.ofWord L st (D.positionted w)).F Ψh e :
            Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) c γ := by
    intro h' hh' Ψh hΨh c γ hγG hγGG
    have hγL : γ ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) := ((hTP Wp Wq P p).2 γ).1 hγG

    have hHFe : ∀ e', PBI.ParFam P.k (P.r - P.r)
          (Set.univ ×ˢ {y | 0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Matrix.of y)})
          (fun q : PBQ.XH h' × Mt P.k (P.r - P.r) => PBQ.ellH h' q.1 (Ψf (PBQ.zxH h' P.r hh'.2 q.1) e' q.2)) ∧
        ∃ Kp : Set (PBQ.XH h'), IsCompact Kp ∧ ∀ v ∉ Kp, ∀ y : Mt P.k (P.r - P.r),
          Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) → Ψf (PBQ.zxH h' P.r hh'.2 v) e' y = 0 :=
      fun e' => hHF Wp Wq P p h' hh' (fun q => Ψf q.1 e' q.2) (hΨsm e') (Ku e') (hKuc e') (hKuU e') (hKu e')
    choose hsm2 Kpe hKpec hKpev using hHFe
    set Kp : Set (PBQ.XH h') := ⋃ e', Kpe e' with hKpdef
    have hKpc : IsCompact Kp := isCompact_iUnion hKpec
    have hKpv : ∀ e', ∀ v ∉ Kp, ∀ y : Mt P.k (P.r - P.r),
        Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) → Ψf (PBQ.zxH h' P.r hh'.2 v) e' y = 0 :=
      fun e' v hv y hy => hKpev e' v (fun h'' => hv (Set.mem_iUnion.2 ⟨e', h''⟩)) y hy

    set a : PBQ.XH h' → ℂ := fun v => G.psi U.betaU (U.subS (LeftFubiniLemmas.lhOf (D.ptPerm h') v)) with hadef
    have hell : ∀ v (X : Wq →L[ℂ] Wp), PBQ.ellH h' v X = a v • X := fun v X => rfl
    set Ψ' : PBQ.XH h' → Wd.Ix (Fin w.length) → Q.RadSp (JC.parLev P P.r).k (JC.parLev P P.r).r (p.T.bs P.r).z
        (p.T.bs P.r).z' (p.T.bs P.r).π (p.T.bs P.r).π' := fun v e' => a v • Ψ (PBQ.zxH h' P.r hh'.2 v) e' with hΨ'def
    set Ψ'f : PBQ.XH h' → Wd.Ix (Fin w.length) → Mt P.k (P.r - P.r) → (Wq →L[ℂ] Wp) :=
      fun v e' y => PBQ.ellH h' v (Ψf (PBQ.zxH h' P.r hh'.2 v) e' y) with hΨ'fdef
    have hval' : ∀ v e' c' y, Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) →
        (Ψ' v e' : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) c' (Matrix.of y) = Ψ'f v e' y := by
      intro v e' c' y hy
      show a v • (Ψ (PBQ.zxH h' P.r hh'.2 v) e' : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) c'
        (Matrix.of y) = PBQ.ellH h' v (Ψf (PBQ.zxH h' P.r hh'.2 v) e' y)
      rw [hell]
      exact congrArg (fun X => a v • X) (hΨ _ e' c' y hy)
    obtain ⟨Φf', hΦval', hΦsm', hΦsupp', hΦswap'⟩ := hFP Wp Wq P p X μ L st hD w hAdm (PBQ.XH h')
      (Set.univ ×ˢ {y | 0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Matrix.of y)})
      (isOpen_univ.prod hVopen) le_rfl Ψ' Ψ'f hval' hsm2

    have h5 : ∀ v y, Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) →
        Φf' v e y = PBQ.ellH h' v (Φf (PBQ.zxH h' P.r hh'.2 v) e y) := by
      intro v y hy
      rw [← hΦval' v e (fun _ => 0) y hy, ← hΦval (PBQ.zxH h' P.r hh'.2 v) e (fun _ => 0) y hy, hell]
      show (P5.act (Fr.ofWord L st (D.positionted w)).F (fun e' => a v • Ψ (PBQ.zxH h' P.r hh'.2 v) e') e :
        Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) (fun _ => 0) (Matrix.of y) = _
      erw [Formalism.FourierDecayAlt.P.PBP.act_smul']
      rfl

    have h6 : ∀ v y, v ∉ Kp → Matrix.of y ∈ Q.Glev P.k (P.r - P.r) (Fin.last _) →
        0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Matrix.of y) → Φf' v e y = 0 := by
      intro v y hv hy hG
      refine hΦsupp' (Kp ×ˢ Set.univ) (fun e' q hqG hq => ?_) e (v, y) ⟨trivial, hG⟩ hy ?_
      · have hq1 : q.1 ∉ Kp := fun h'' => hq ⟨h'', trivial⟩
        show PBQ.ellH h' q.1 (Ψf (PBQ.zxH h' P.r hh'.2 q.1) e' q.2) = 0
        rw [hKpv e' q.1 hq1 q.2 hqG, map_zero]
      · rw [(hKpc.isClosed.prod isClosed_univ).closure_eq]
        exact fun h'' => hv h''.1

    haveI : IsFiniteMeasure ((volume : Measure (PBQ.XH h')).restrict Kp) :=
      isFiniteMeasure_restrict.mpr hKpc.measure_lt_top.ne
    have hνc : ((volume : Measure (PBQ.XH h')).restrict Kp) Kpᶜ = 0 := by
      rw [Measure.restrict_apply hKpc.isClosed.measurableSet.compl]; simp

    have hsw := hΦswap' ((volume : Measure (PBQ.XH h')).restrict Kp) Kp hKpc hνc Ψh (Matrix.of.symm γ)
      {y | 0 < Q.GGl P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Matrix.of y)} hVopen hγGG hγL
      (fun q hq => ⟨trivial, hq.2⟩) (fun e' c' y' hy' hy'G => ?_) e c
    · obtain ⟨-, hJ⟩ := hST Wp Wq P p F₂ hT₂ h' hh' γ hγG hγGG
      rw [hJ]
      have hpt : ∀ v, PBQ.ellH h' v (pbTop p F₂ (PBQ.zxH h' P.r hh'.2 v) γ) = Φf' v e (Matrix.of.symm γ) := by
        intro v
        rw [h5 v (Matrix.of.symm γ) hγL]
        congr 1
        exact hF₂val (PBQ.zxH h' P.r hh'.2 v) (Matrix.of.symm γ) ⟨hZx P.r h' hh' v, hγGG⟩ hγL
      rw [integral_congr_ae (Eventually.of_forall hpt),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Kp) (fun v hv => h6 v (Matrix.of.symm γ) hv hγL hγGG)]
      exact hsw.symm
    · have hx : ((c', Matrix.of y') : (Fin (JC.parLev P P.r).r → ℂ) × Q.Mx P.k (P.r - P.r)) ∈
          Q.DomR (JC.parLev P P.r).k (JC.parLev P P.r).r (p.T.bs P.r).z (p.T.bs P.r).z' := ⟨omX_zero c', hy'G, hy'⟩
      have hGV : Matrix.of y' ∈ B.GV P.k (P.r - P.r) := ((hTP Wp Wq P p).2 (Matrix.of y')).2 hy'G
      obtain ⟨-, hJu⟩ := hST Wp Wq P p (u e') (hTu e') h' hh' (Matrix.of y') hGV hy'
      refine (hΨh e' _ hx).trans ?_
      refine (hRT _ (JC.parLev P P.r).k (JC.parLev P P.r).r hr0 _ _ _).trans ?_
      refine hJu.trans ?_
      have hcong : ∀ v, PBQ.ellH h' v (pbTop p (u e') (PBQ.zxH h' P.r hh'.2 v) (Matrix.of y')) = Ψ'f v e' y' :=
        fun v => (congrArg (PBQ.ellH h' v) (hΨf_pos (PBQ.zxH h' P.r hh'.2 v) e' y' ⟨hZx P.r h' hh' v, hy'⟩)).symm
      rw [integral_congr_ae (Eventually.of_forall hcong)]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Kp) (fun v hv => by
        show PBQ.ellH h' v (Ψf (PBQ.zxH h' P.r hh'.2 v) e' y') = 0
        rw [hKpv e' v hv y' hy'G, map_zero])]

  obtain ⟨Φ₂, hΦ₂⟩ := Formalism.FourierDecayAlt.P.PBN.radExists p hT₂.1
  refine ⟨F₁, F₂, hF₁, hT₂.1, fun ζ => hloc w hcut e Cb hdd ζ, ?_, ?_⟩
  ·
    intro Φ₁ hΦ₁ x hx
    rw [← hΦ₂ x hx]
    obtain ⟨g, hgL, hgGG, hxg⟩ := (hTP Wp Wq P p).1 x hx
    have hc : x.1 ∈ OmX P.r := hx.1
    have hgGV : g ∈ B.GV P.k (P.r - P.r) := ((hTP Wp Wq P p).2 g).2 hgL
    have hhc : D.IsLocPt (PBI.hcell x.1) P.r := by
      refine ⟨fun bl hbl => ?_, PBI.ptSize_hcell x.1⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hbl
      exact ⟨le_rfl, hc j⟩
    have hRSTc : ∀ e', ∃ Ψc : Q.RadSp (JC.parLev P P.r).k (JC.parLev P P.r).r (p.T.bs P.r).z (p.T.bs P.r).z'
        (p.T.bs P.r).π (p.T.bs P.r).π', Top.IsRadOf (JC.parLev P P.r) (p.T.bs P.r) Ψc
          (D.castF (by rw [hhc.2]; rfl) (D.sliceAt P.k P.r p.T.base.z p.T.base.z' (u e') (PBI.hcell x.1))) :=
      fun e' => hRST Wp Wq P p (u e') (hTu e') (PBI.hcell x.1) hhc
    choose Ψc hΨc using hRSTc
    set W : ℂ := ((∏ j : Fin P.r, ‖x.1 j‖ ^ (2 * (P.r - (j : ℕ)) + P.k) : ℝ) : ℂ) with hW

    have hR : (Φ₂ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
        W • (P5.act (Fr.ofWord L st (D.positionted w)).F Ψc e :
          Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) (fun _ => 0) g := by
      rw [hxg, hPicS Wp Wq P p F₂ hT₂.1 Φ₂ hΦ₂ x.1 hc g hgL hgGG]
      exact congrArg (fun X => W • X) (hkey (PBI.hcell x.1) hhc Ψc hΨc (fun _ => 0) g hgGV hgGG)
    rw [hR]

    obtain ⟨T, hT, hFT⟩ := Formalism.FourierDecayAlt.P.frame_transport_to_last_level Wp Wq P p X₀ μ₀ L₀ st₀ X μ L st hD₀ hD x.1 hc
    have hTb : ∀ e', T (P5.act (P5.bTall L₀ (D.positionted w)) (Top.firstStateVector Φ₁) e') = W • Ψc e' := by
      intro e'
      refine hRE Wp Wq P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (p.T.bs P.r).π (p.T.bs P.r).π' _ _ fun y hy => ?_
      show (T (P5.act (P5.bTall L₀ (D.positionted w)) (Top.firstStateVector Φ₁) e') :
          Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) y.1 y.2 =
        W • (Ψc e' : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) y.1 y.2
      refine (hT _ y.1 y.2).trans ?_
      refine (hRW Wp Wq P p X₀ μ₀ L₀ st₀ hD₀ F₁ hF₁ w hcut Φ₁ hΦ₁ e' x.1 hc y.2 hy.2.1 hy.2.2).trans ?_
      refine congrArg (fun X => W • X) ?_
      refine Eq.symm ((hΨc e' y hy).trans ?_)
      exact hRT _ (JC.parLev P P.r).k (JC.parLev P P.r).r hr0 _ _ _
    rw [hxg]
    have hmul := Formalism.FourierDecayAlt.P.Topx1.act_mul ((Fr.ofWord L₀ st₀ (D.positionted w)).F) (P5.bTall L₀ (D.positionted w))
      (Top.firstStateVector Φ₁)
    rw [hmul, hFT w hAdm₀ hAdm _ e (fun _ => 0) g hgL hgGG]
    have : (fun e' => T (P5.act (P5.bTall L₀ (D.positionted w)) (Top.firstStateVector Φ₁) e')) = fun e' => W • Ψc e' :=
      funext hTb
    rw [this]
    erw [Formalism.FourierDecayAlt.P.PBP.act_smul']
    rfl
  ·
    intro Φ hΦ c γ hγG hγGG
    refine hkey h hh Φ (fun e' => ?_) c γ hγG hγGG
    have h1 := hΦ e'
    rw [hsl w e'] at h1
    exact h1
end Formalism.FourierDecayAlt.P.CutEX
