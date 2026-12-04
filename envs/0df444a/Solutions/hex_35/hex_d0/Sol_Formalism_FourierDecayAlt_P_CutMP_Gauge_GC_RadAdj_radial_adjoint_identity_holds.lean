-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj.radial_adjoint_identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:05:10.562629+00:00
-- url     : https://prove2.me/submissions/329cc6b0-f42c-4c7e-9f49-0fa6a32fbc83

import Definitions.hex_21.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSCut
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Theorems.hex_49.hex_73.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RadAdj_int_hs_sum
import Theorems.hex_8a.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RadAdj_zw_ann
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_d7.hex_69.Thm_Formalism_FourierDecayAlt_P5_Rad_glev_last_uwb
import Theorems.hex_ce.hex_13.Thm_Formalism_FourierDecayAlt_P5_Rad_zetaL_last
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_41.hex_f8.Thm_Formalism_FourierDecayAlt_P_B7_al_hs_inv
import Theorems.hex_7d.hex_49.Thm_Formalism_FourierDecayAlt_P_B7_continuous_mulM
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_3a.hex_eb.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_Psi_eq
import Theorems.hex_42.hex_87.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_contOn_E
import Theorems.hex_fa.hex_e3.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_integral
import Theorems.hex_39.hex_e4.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_map
import Theorems.hex_37.hex_8e.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_pair_sm
import Theorems.hex_b1.hex_c3.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_uwb_eq
import Theorems.hex_b0.hex_f0.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_uwb_glev
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_bb.hex_10.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_inv_mul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8c.hex_75.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_finite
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
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_31.hex_82.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Asm_haar_finite
import Theorems.hex_0d.hex_7e.Thm_Formalism_FourierDecayAlt_P_actual_adjointness
import Theorems.hex_14.hex_b0.Thm_Formalism_FourierDecayAlt_P_b2_rank_one_coord
import Theorems.hex_67.hex_75.Thm_Formalism_FourierDecayAlt_P_b2_rank_one_mem
import Theorems.hex_eb.hex_a1.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_haar_exists
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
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
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj
theorem _root_.solution : GTRadAdj := by
  intro Wp Wq _ _ _ _ _ _ P Bs X d hH Y a b c hc Φ Ψ hKz
  obtain ⟨Kz, hKzc, hKzA, hKz0⟩ := hKz
  have hP := hH.1
  have hT : Tz P.k P.r Bs.z = P.T := hP.2.2.2.1
  have hT' : Tz P.k P.r Bs.z' = P.T' := hP.2.2.2.2.1
  have hAnn : ∀ ζ : ℂ, ζ ∈ Ann P ↔ Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ := by
    intro ζ
    rw [hT, hT']
    rfl

  have hmem := Formalism.FourierDecayAlt.P.b2_rank_one_mem P.k P.r Bs.z Bs.z' Bs.μsec Bs.z_mem Bs.z'_mem Bs.sec
  have hdom : ∀ ζ : ℂ, Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ →
      ∀ h ∈ UWset P.k P.r Bs.z, ∀ h' ∈ UWset P.k P.r Bs.z',
        (c, h⁻¹ * NF.muZ P.k P.r Bs.μsec ζ * h') ∈ Q.DomR P.k P.r Bs.z Bs.z' := by
    intro ζ hζ h hh h' hh'
    obtain ⟨hm, hherm⟩ := hmem ζ hζ h hh h' hh'
    refine ⟨hc, JCx2.rb_uwb_glev hm, ?_⟩
    unfold Q.GGl
    rw [P5.Rad.zetaL_last]
    erw [hherm]
    exact sub_pos.2 hζ
  have hdom0 : ∀ ζ : ℂ, Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ →
      (c, NF.muZ P.k P.r Bs.μsec ζ) ∈ Q.DomR P.k P.r Bs.z Bs.z' := by
    intro ζ hζ
    have := hdom ζ hζ 1 (Qx8.uw_one _) 1 (Qx8.uw_one _)
    simpa using this

  let SW : Set (Mt P.k P.r) := {x | (Matrix.of x : Q.Mx P.k P.r) ∈ UWset P.k P.r Bs.z}
  let SW' : Set (Mt P.k P.r) := {x | (Matrix.of x : Q.Mx P.k P.r) ∈ UWset P.k P.r Bs.z'}
  let F : ℂ × (Mt P.k P.r × Mt P.k P.r) → Mt P.k P.r := fun p =>
    JCx2.rbMul (JCx2.rbMul (p.2.1, JCx2.rbEf P.k P.r Bs.μsec p.1), p.2.2)
  have hF : ∀ p : ℂ × (Mt P.k P.r × Mt P.k P.r),
      (Matrix.of (F p) : Q.Mx P.k P.r) = Matrix.of p.2.1 * NF.muZ P.k P.r Bs.μsec p.1 * Matrix.of p.2.2 := fun p => rfl
  have hSW : IsCompact SW := Formalism.FourierDecayAlt.P.B2x3.compactW P.k P.r Bs.z Bs.z_mem Bs.T_pos
  have hSW' : IsCompact SW' := Formalism.FourierDecayAlt.P.B2x3.compactW P.k P.r Bs.z' Bs.z'_mem Bs.T'_pos
  have hS : IsCompact (Kz ×ˢ (SW ×ˢ SW')) := hKzc.prod (hSW.prod hSW')
  have hEc : ContinuousOn (JCx2.rbEf P.k P.r Bs.μsec) (Ann P) := by
    have h1 := JCx2.rb_contOn_E (k := P.k) (r := P.r) (T := Tz P.k P.r Bs.z) (T' := Tz P.k P.r Bs.z')
      (μsec := Bs.μsec) fun i j => (Bs.sec.1 i j).continuousOn
    refine h1.mono fun ζ hζ => ?_
    exact (hAnn ζ).1 hζ
  have hFc : ContinuousOn F (Kz ×ˢ (SW ×ˢ SW')) := by
    have hA : ContinuousOn (fun p : ℂ × (Mt P.k P.r × Mt P.k P.r) =>
        (p.2.1, JCx2.rbEf P.k P.r Bs.μsec p.1)) (Kz ×ˢ (SW ×ˢ SW')) :=
      (continuous_fst.comp continuous_snd).continuousOn.prodMk
        (hEc.comp continuousOn_fst fun p hp => hKzA hp.1)
    have hB : ContinuousOn (fun p : ℂ × (Mt P.k P.r × Mt P.k P.r) =>
        (JCx2.rbMul (p.2.1, JCx2.rbEf P.k P.r Bs.μsec p.1), p.2.2)) (Kz ×ˢ (SW ×ˢ SW')) :=
      (Formalism.FourierDecayAlt.P.B7.continuous_mulM.comp_continuousOn hA).prodMk
        (continuous_snd.comp continuous_snd).continuousOn
    exact Formalism.FourierDecayAlt.P.B7.continuous_mulM.comp_continuousOn hB
  let K' : Set (Q.Mx P.k P.r) := F '' (Kz ×ˢ (SW ×ˢ SW'))
  have hK'c : IsCompact K' := hS.image_of_continuousOn hFc
  have hinvinv : ∀ x : Mt P.k P.r, (Matrix.of x : Q.Mx P.k P.r) ∈ UWset P.k P.r Bs.z →
      ((Matrix.of x : Q.Mx P.k P.r)⁻¹)⁻¹ = Matrix.of x := fun x hx =>
    Matrix.inv_eq_right_inv (Formalism.FourierDecayAlt.P.NFRadRedS.uw_inv_mul hx)
  have hK'D : K' ⊆ Qx5.Dp P.k P.r Bs.z Bs.z' := by
    rintro g ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
    have hζ := (hAnn p.1).1 (hKzA hp1)
    have hd := hdom p.1 hζ ((Matrix.of p.2.1 : Q.Mx P.k P.r)⁻¹) (Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hp2)
      (Matrix.of p.2.2) hp3
    rw [hinvinv _ hp2] at hd
    show (Matrix.of (F p) : Q.Mx P.k P.r) ∈ Qx5.Dp P.k P.r Bs.z Bs.z'
    rw [hF]
    exact hd.2.2

  have hvan : ∀ g ∈ Q.Glev P.k P.r (Fin.last P.r), g ∉ K' →
      (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0 ∧ (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0 := by
    intro g hg hgK
    by_cases hG : 0 < Q.GGl P.k P.r Bs.z Bs.z' g
    · have hu := P5.Rad.glev_last_uwb hg
      have hζA : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' <
          Complex.normSq (herm (Hpk P.k P.r) (g.mulVec Bs.z') Bs.z) := by
        unfold Q.GGl at hG
        rw [P5.Rad.zetaL_last] at hG
        linarith
      obtain ⟨h, hh, h', hh', hgeq⟩ := Formalism.FourierDecayAlt.P.b2_rank_one_coord P.k P.r Bs.z Bs.z' Bs.μsec Bs.k_pos
        Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos Bs.sec g hu hζA
      have hζK : herm (Hpk P.k P.r) (g.mulVec Bs.z') Bs.z ∉ Kz := by
        intro hK
        apply hgK
        refine ⟨(herm (Hpk P.k P.r) (g.mulVec Bs.z') Bs.z, ((h⁻¹ : Q.Mx P.k P.r), (h' : Q.Mx P.k P.r))),
          ⟨hK, Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hh, hh'⟩, ?_⟩
        show (Matrix.of (F _) : Q.Mx P.k P.r) = g
        rw [hF]
        exact hgeq.symm
      obtain ⟨e1, e2⟩ := hKz0 _ ((hAnn _).2 hζA) hζK
      have hd := hdom0 _ hζA
      have q1 := Φ.2.2.2 _ hd _ (Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hh) _ hh'
      have q2 := Ψ.2.2.2 _ hd _ (Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hh) _ hh'
      rw [hgeq]
      constructor
      · erw [q1, e1]
        simp
      · erw [q2, e2]
        simp
    · have hnd : (c, g) ∉ Q.DomR P.k P.r Bs.z Bs.z' := fun hd => hG hd.2.2
      exact ⟨Φ.2.1 (c, g) hnd, Ψ.2.1 (c, g) hnd⟩

  obtain ⟨μ, hμb⟩ := Formalism.FourierDecayAlt.P.opposite_weyl_haar_exists P.k P.r
  have hμ : B.IsHaarOn (Q.Glev P.k P.r (Fin.last P.r)) μ := by
    rw [← JCx2.rb_uwb_eq]
    exact hμb

  have hadj : (∫ x : Mt P.k P.r, inner ℂ (B.hsVec ((X.t Y a b Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x)))
        (B.hsVec ((Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) ∂μ) =
      ∫ x : Mt P.k P.r, inner ℂ (B.hsVec ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x)))
        (B.hsVec ((X.t (star Y) b a Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) ∂μ := by
    rw [int_hs_sum hμ _ _ hc hK'c hK'D fun g hg hgK => Or.inr (hvan g hg hgK).2,
      int_hs_sum hμ _ _ hc hK'c hK'D fun g hg hgK => Or.inl (hvan g hg hgK).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Formalism.FourierDecayAlt.P.actual_adjointness Wp Wq P Bs.z Bs.z' Bs.π Bs.π' hP X μ hμ Φ Ψ c hc
      ⟨K', hK'c, hK'D, hvan⟩ Y a b _

  obtain ⟨C, hC, hmap⟩ := JCx2.rb_map Bs.k_pos Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos Bs.sec hμb Bs.haarW Bs.haarW'
  have hfW : IsFiniteMeasure Bs.μW :=
    Formalism.FourierDecayAlt.P.RankOneEmbeddings.R1.haar_finite Formalism.FourierDecayAlt.P.B2x3.compactW Bs.z_mem Bs.T_pos Bs.haarW
  have hfW' : IsFiniteMeasure Bs.μW' :=
    Formalism.FourierDecayAlt.P.RankOneEmbeddings.R1.haar_finite Formalism.FourierDecayAlt.P.B2x3.compactW Bs.z'_mem Bs.T'_pos Bs.haarW'
  have hm : 0 < (Bs.μW.prod Bs.μW').real Set.univ := by
    rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    refine mul_pos (ENNReal.toReal_pos ?_ (measure_ne_top _ _)) (ENNReal.toReal_pos ?_ (measure_ne_top _ _))
    · exact Measure.measure_univ_ne_zero.2 Bs.haarW.ne_zero
    · exact Measure.measure_univ_ne_zero.2 Bs.haarW'.ne_zero
  have hC1 : ((C : ℝ) * (Bs.μW.prod Bs.μW').real Set.univ) ≠ 0 :=
    (mul_pos (by exact_mod_cast hC) hm).ne'
  have hTT : 0 < P.TT := by
    unfold M.Par.TT
    rw [← hT, ← hT']
    exact mul_pos Bs.T_pos Bs.T'_pos
  have hrad : ∀ Θ₁ Θ₂ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π',
      (∫ x : Mt P.k P.r, inner ℂ (B.hsVec ((Θ₁ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x)))
        (B.hsVec ((Θ₂ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) ∂μ) =
      (((C : ℝ) * (Bs.μW.prod Bs.μW').real Set.univ : ℝ) : ℂ) *
        ∫ ζ in Ann P, (((wR P.k P.TT ζ) ^ 2 : ℝ) : ℂ) *
          inner ℂ (B.hsVec ((Θ₁ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ)))
            (B.hsVec ((Θ₂ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ))) := by
    intro Θ₁ Θ₂
    rw [JCx2.rb_integral Bs.T_pos Bs.T'_pos Bs.sec Bs.haarW Bs.haarW' hmap (fun x : Mt P.k P.r => inner ℂ (B.hsVec ((Θ₁ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x)))
        (B.hsVec ((Θ₂ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x)))) (JCx2.rb_pair_sm Θ₂ Θ₁ c)
      (fun ζ => inner ℂ (B.hsVec ((Θ₁ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ)))
        (B.hsVec ((Θ₂ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ)))) ?_]
    · congr 1
      rw [hT, hT']
      exact zw_ann P hTT _
    · intro ζ hζ x y hx hy
      have hPsi : (Matrix.of (JCx2.rbPsi P.k P.r (Tz P.k P.r Bs.z) (Tz P.k P.r Bs.z') Bs.μsec (ζ, (x, y))) :
          Q.Mx P.k P.r) = (Matrix.of x)⁻¹ * NF.muZ P.k P.r Bs.μsec ζ * Matrix.of y := by
        rw [JCx2.rb_Psi_eq hζ]
        rfl
      have hd := hdom0 ζ hζ
      have hinv := Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hx
      show inner ℂ (B.hsVec ((Θ₁ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of (JCx2.rbPsi P.k P.r (Tz P.k P.r Bs.z)
          (Tz P.k P.r Bs.z') Bs.μsec (ζ, (x, y))))))
        (B.hsVec ((Θ₂ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of (JCx2.rbPsi P.k P.r (Tz P.k P.r Bs.z)
          (Tz P.k P.r Bs.z') Bs.μsec (ζ, (x, y)))))) = _
      rw [hPsi]
      erw [Θ₁.2.2.2 _ hd _ hinv _ hy, Θ₂.2.2.2 _ hd _ hinv _ hy]
      exact Formalism.FourierDecayAlt.P.B7.al_hs_inv _ (Bs.π_unitary _ hinv) _ (Bs.π'_unitary _ hy) _ _
  rw [hrad, hrad] at hadj
  exact mul_left_cancel₀ (by exact_mod_cast hC1) hadj
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj
