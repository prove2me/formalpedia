-- Prove2me | Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:44:40.828032+00:00
-- url     : https://prove2.me/theorems/660516b6-79bc-5bd9-884a-e6320f2131c7
-- title:
--   Level Form Sesquilinear Finite Class
-- statement:
--   Definitions and structural lemmas for Level Form Sesquilinear Finite Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelFormSesquilinearFiniteClass.lean

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Definitions.hex_89.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SplLen
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_44.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOrbitSet
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_ba.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNormalization
import Definitions.hex_eb.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliUnderIntegral
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_21.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFiniteClass
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_86.hex_fa.Thm_Formalism_FourierDecayAlt_P5_Rad_domR_uw
import Theorems.hex_e2.hex_11.Thm_Formalism_FourierDecayAlt_P5_Rad_sf_resG
import Theorems.hex_7f.hex_9a.Thm_Formalism_FourierDecayAlt_P5_Rad_wCell_mem_omPlus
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
import Theorems.hex_1f.hex_8c.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_add
import Theorems.hex_eb.hex_b0.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_smul
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_90.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mono
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_54.hex_40.Thm_Formalism_FourierDecayAlt_P_Qx3_isOpen_OmX
import Theorems.hex_eb.hex_c5.Thm_Formalism_FourierDecayAlt_P_Qx3_uw_glev
import Theorems.hex_74.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx3_wlist_comm
import Theorems.hex_cc.hex_c7.Thm_Formalism_FourierDecayAlt_P_Qx3_wlist_glev
import Theorems.hex_6c.hex_8a.Thm_Formalism_FourierDecayAlt_P_Qx4_glev_mul
import Theorems.hex_b0.hex_de.Thm_Formalism_FourierDecayAlt_P_Qx4_uw_glev
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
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
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_e8.hex_7e.Thm_Formalism_FourierDecayAlt_Q_EabLie_glev_mul
import Theorems.hex_2e.hex_b8.Thm_Formalism_FourierDecayAlt_Q_TPresLie_glev_mul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_35.hex_73.Thm_Formalism_QuantumDeterminants_isOpen_OmX
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_ae.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_SignAntidiagonal_smul_mem__5661bbd89423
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
noncomputable section
section
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.JCx2
open scoped ComplexOrder
section classes
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem ckOn_zero' {m : ℕ∞} {UU : Set (B.Mat k r)} : B.CkOn m UU (0 : B.Mat k r → (Wq →L[ℂ] Wp)) :=
  fun _ _ => ⟨Set.univ, 0, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
theorem ckOn_add' {m : ℕ∞} {UU : Set (B.Mat k r)} {F F' : B.Mat k r → (Wq →L[ℂ] Wp)} (hF : B.CkOn m UU F)
    (hF' : B.CkOn m UU F') : B.CkOn m UU (F + F') := by
  intro g₀ hg₀
  obtain ⟨U, f, hU, hgU, hf, hFf⟩ := hF g₀ hg₀
  obtain ⟨U', f', hU', hgU', hf', hFf'⟩ := hF' g₀ hg₀
  refine ⟨U ∩ U', f + f', hU.inter hU', ⟨hgU, hgU'⟩,
    (hf.mono Set.inter_subset_left).add (hf'.mono Set.inter_subset_right), fun g hg hG => ?_⟩
  simp only [Pi.add_apply, hFf g hg.1 hG, hFf' g hg.2 hG]
theorem ckOn_smul' {m : ℕ∞} {UU : Set (B.Mat k r)} {F : B.Mat k r → (Wq →L[ℂ] Wp)} (c : ℂ)
    (hF : B.CkOn m UU F) : B.CkOn m UU (c • F) := by
  intro g₀ hg₀
  obtain ⟨U, f, hU, hgU, hf, hFf⟩ := hF g₀ hg₀
  refine ⟨U, c • f, hU, hgU, hf.const_smul c, fun g hg hG => ?_⟩
  simp only [Pi.smul_apply, hFf g hg hG]
def KKc (Bs : B.RealPlaceData k r Wp Wq) (A : ℝ) (mm : ℕ) : Submodule ℂ (B.Mat k r → (Wq →L[ℂ] Wp)) where
  carrier := {F | ∃ ε, 0 < ε ∧ JC.CCCoef Bs A mm ε F}
  zero_mem' := ⟨1, one_pos, ckOn_zero', ⟨0, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_zero⟩, fun _ _ h => (h rfl).elim⟩
  add_mem' := by
    rintro F F' ⟨ε, hε, hF1, ⟨c, hc⟩, hF3⟩ ⟨ε', hε', hF1', ⟨c', hc'⟩, hF3'⟩
    refine ⟨min ε ε', lt_min hε hε', ckOn_add' hF1 hF1', ⟨c + c', Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_add hc hc'⟩,
      fun g hg hne => ?_⟩
    by_cases h : F g = 0
    · have h' : F' g ≠ 0 := by simpa [h] using hne
      exact (min_le_right _ _).trans (hF3' g hg h')
    · exact (min_le_left _ _).trans (hF3 g hg h)
  smul_mem' := by
    rintro a F ⟨ε, hε, hF1, ⟨c, hc⟩, hF3⟩
    refine ⟨ε, hε, ckOn_smul' a hF1, ⟨‖a‖ * c, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_smul a hc⟩, fun g hg hne => ?_⟩
    refine hF3 g hg fun h => hne ?_
    simp [h]
end classes
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
open scoped ComplexOrder
end Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P
end
section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
namespace Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section mnGen
variable {k r : ℕ}
def mnP : List (Bool × Mat k r) → Mat k r → Mat k r
  | [], P => P
  | x :: w, P => if x.1 then mnP w P * -x.2 else mnP w P
def mnQ : List (Bool × Mat k r) → Mat k r → Mat k r
  | [], Q => Q
  | x :: w, Q => if x.1 then mnQ w Q else x.2 * mnQ w Q
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
end mnGen
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section mnNice
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {Bs : RealPlaceData k r Wp Wq} {ε : ℝ}
def mnGood (Bs : RealPlaceData k r Wp Wq) (ε : ℝ) (c : Mat k r → ℂ) : Prop :=
  ∀ F : Mat k r → (Wq →L[ℂ] Wp), JC.NiceCoef Bs ε F → JC.NiceCoef Bs ε (fun g => c g • F g)
end mnNice
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section mnOps
open Matrix
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {Bs : RealPlaceData k r Wp Wq} {ε : ℝ}
def mnLinHerm (b v : Fin (2 * r + k + 1) → ℂ) : Mat k r →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => herm (Hpk k r) (g *ᵥ b) v
      map_add' := by intro g g'; simp [herm, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
      map_smul' := by
        intro c g
        simp [herm, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul] }
def mnLinInv (v : Fin (2 * r + k + 1) → ℂ) (p : Fin (2 * r + k + 1)) : Mat k r →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => ((Hpk k r * gᴴ * Hpk k r) *ᵥ v) p
      map_add' := by
        intro g g'
        simp [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
      map_smul' := by
        intro c g
        simp [Matrix.conjTranspose_smul, Matrix.smul_mulVec] }
def mnNP (Bs : RealPlaceData k r Wp Wq) (ε : ℝ)
    (Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  ∀ F, JC.NiceCoef Bs ε F → JC.NiceCoef Bs ε (Θ F)
end mnOps
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
section mnRR
variable {X : Type} [AddCommGroup X] [Module ℂ X]
structure mnClosed (S : D.Op X → Prop) : Prop where
  zero : S 0
  one : S 1
  add : ∀ a b, S a → S b → S (a + b)
  mul : ∀ a b, S a → S b → S (a * b)
  cop : ∀ c, S (D.cOp c)
variable {S : D.Op X → Prop} {Sl : Type} [Fintype Sl] [DecidableEq Sl]
def mnAll (S : D.Op X → Prop) (M : Wd.SlopeTestRemainingChoices Sl (D.Op X)) : Prop := ∀ a b, S (M a b)
def mnAll2 (S : D.Op X → Prop) (M : Wd.M2 (Wd.SlopeTestRemainingChoices Sl (D.Op X))) : Prop := ∀ p q, mnAll S (M p q)
end mnRR
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.JCx2
end Formalism.FourierDecayAlt.P
end
section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section under
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end under
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section tLunder
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def BcUnder (D : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (g : B.Mat k r)
    (Θ : (B.Mat k r → (Wq →L[ℂ] Wp)) → B.Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  Integrable (fun p' => JF.xiP D p' • Θ (B.rho D p' F) g) D.μSS ∧
    Θ (B.JF D F) g = ∫ p', JF.xiP D p' • Θ (B.rho D p' F) g ∂D.μSS
variable {D : B.RealPlaceData k r Wp Wq} {F : B.Mat k r → (Wq →L[ℂ] Wp)} {g : B.Mat k r}
end tLunder
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section invariance
variable {k r : ℕ}
end invariance
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section tLbessel
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end tLbessel
section local_
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def BcLoc (U : Set (B.Mat k r)) (Θ : (B.Mat k r → E) → B.Mat k r → E) : Prop :=
  ∀ f f' : B.Mat k r → E, (∀ x ∈ U, x ∈ GV k r → f x = f' x) → ∀ x ∈ U, x ∈ GV k r → Θ f x = Θ f' x
variable {U : Set (B.Mat k r)}
end local_
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section besselModule
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {Bs : B.RealPlaceData k r Wp Wq} {ε : ℝ}
def BcGood (Bs : B.RealPlaceData k r Wp Wq) (ε : ℝ) (Θ : D.Op (B.Mat k r → (Wq →L[ℂ] Wp))) : Prop :=
  mnNP Bs ε Θ ∧ (∀ F, JC.NiceCoef Bs ε F → ∀ h ∈ JF.Om k r Bs.z Bs.z', B.JF Bs (Θ F) h = Θ (B.JF Bs F) h) ∧
    BcLoc (Q.OmPlus k r Bs.z Bs.z') Θ
end besselModule
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.JCx2
end Formalism.FourierDecayAlt.P
end
section
open Matrix Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section rma
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (k r z z' π π') in

def rma_K : Submodule ℂ (Mx k r → (Wq →L[ℂ] Wp)) where
  carrier := FFl k r z z' π π' 0 (OmPlus k r z z')
  zero_mem' := P.Qx8.FFl_zero
  add_mem' := fun hJ hJ' => P.Qx8.FFl_add hJ hJ'
  smul_mem' := fun a _ hJ => P.Qx8.FFl_smul hJ a
theorem rma_resG_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (i : Fin (r + 1)) (s : ℂ)
    (J : Mx k r → E) (c : Fin r → ℂ) (g : Mx k r) :
    resG k r i (s • J) c g = s • resG k r i J c g := by
  simp only [resG, Pi.smul_apply]
  rw [smul_comm]
theorem rma_resG_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (i : Fin (r + 1))
    (J J' : Mx k r → E) (c : Fin r → ℂ) (g : Mx k r) :
    resG k r i (J + J') c g = resG k r i J c g + resG k r i J' c g := by
  simp only [resG, Pi.add_apply, smul_add]
variable (z z') in
open Classical in

def rma_resFn (J : Mx k r → (Wq →L[ℂ] Wp)) : Fn k r (Wq →L[ℂ] Wp) := fun c g =>
  if (c, g) ∈ DomR k r z z' then resG k r (Fin.last r) J c g else 0
theorem rma_resFn_mem (hz : inWb k r z) (hz' : inWb k r z') (J : Mx k r → (Wq →L[ℂ] Wp))
    (hJ : J ∈ FFl k r z z' π π' 0 (OmPlus k r z z')) : rma_resFn z z' J ∈ RadSp k r z z' π π' := by
  classical
  have hsm := Formalism.FourierDecayAlt.P5.Rad.sf_resG hJ.1
  refine ⟨fun x hx => ?_, fun x₀ hx₀ => ?_, fun x hx h hh h' hh' => ?_⟩
  · show (if (x.1, x.2) ∈ DomR k r z z' then resG k r (Fin.last r) J x.1 x.2 else 0) = 0
    rw [if_neg (by rw [Prod.mk.eta]; exact hx)]
  · obtain ⟨U, Fe, hU, hxU, hFe, hΦ⟩ := hsm x₀
      ⟨hx₀.1, Formalism.FourierDecayAlt.P5.Rad.wCell_mem_omPlus hz hz' hx₀.1 hx₀.2.1 hx₀.2.2⟩ hx₀.2.1
    have hV : IsOpen {x : (Fin r → ℂ) × Mx k r | x.1 ∈ OmX r ∧ 0 < GGl k r z z' x.2} :=
      ((P.Qx3.isOpen_OmX r).preimage continuous_fst).inter
        (isOpen_lt continuous_const ((P.Qx5.GGl_continuous k r z z').comp continuous_snd))
    refine ⟨U ∩ {x | x.1 ∈ OmX r ∧ 0 < GGl k r z z' x.2}, Fe, hU.inter hV,
      ⟨hxU, hx₀.1, hx₀.2.2⟩, hFe.mono Set.inter_subset_left, fun x hx hxG => ?_⟩
    have hxD : (x.1, x.2) ∈ DomR k r z z' := ⟨hx.2.1, hxG, hx.2.2⟩
    show (if (x.1, x.2) ∈ DomR k r z z' then resG k r (Fin.last r) J x.1 x.2 else 0) = _
    rw [if_pos hxD]
    exact hΦ x hx.1 hxG
  · have hx' : (x.1, x.2) ∈ DomR k r z z' := by simpa using hx
    show (if (x.1, h * x.2 * h') ∈ DomR k r z z' then resG k r (Fin.last r) J x.1 (h * x.2 * h') else 0) =
      (π h).comp ((if (x.1, x.2) ∈ DomR k r z z' then resG k r (Fin.last r) J x.1 x.2 else 0).comp (π' h'))
    rw [if_pos (Formalism.FourierDecayAlt.P5.Rad.domR_uw hx hh hh'), if_pos hx']
    unfold resG
    have e : wCell k r (Fin.last r) x.1 * (h * x.2 * h') =
        h * (wCell k r (Fin.last r) x.1 * x.2) * h' := by
      have hc := P.Qx3.wlist_comm (k := k) (Fin.last r) x.1
        ((List.finRange r).filter fun a => a.val < (Fin.last r).val)
        (fun a _ => a.isLt) (P.Qx3.uw_glev (Fin.last r) hh)
      change wCell k r (Fin.last r) x.1 * h = h * wCell k r (Fin.last r) x.1 at hc
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc h]
    have hw : wCell k r (Fin.last r) x.1 * x.2 ∈ Glev k r 0 ∩ OmPlus k r z z' :=
      ⟨P.Qx3.glev_mul (P.Qx3.wlist_glev hx.1 _) (P.Qx3.glev_mono (Fin.zero_le _) hx.2.1),
        Formalism.FourierDecayAlt.P5.Rad.wCell_mem_omPlus hz hz' hx.1 hx.2.1 hx.2.2⟩
    rw [e, hJ.2.2.2 _ hw h hh h' hh']
    ext v
    simp
def rma_resK (hz : inWb k r z) (hz' : inWb k r z') :
    rma_K k r z z' π π' →ₗ[ℂ] RadSp k r z z' π π' where
  toFun J := ⟨rma_resFn z z' J.1, rma_resFn_mem hz hz' J.1 J.2⟩
  map_add' J J' := by
    apply Subtype.ext
    funext c g
    show rma_resFn z z' (J.1 + J'.1) c g = rma_resFn z z' J.1 c g + rma_resFn z z' J'.1 c g
    unfold rma_resFn
    split_ifs
    · exact rma_resG_add _ _ _ _ _
    · simp
  map_smul' a J := by
    apply Subtype.ext
    funext c g
    show rma_resFn z z' (a • J.1) c g = a • rma_resFn z z' J.1 c g
    unfold rma_resFn
    split_ifs
    · exact rma_resG_smul _ _ _ _ _
    · simp
def rma_res (hz : inWb k r z) (hz' : inWb k r z') :
    (Mx k r → (Wq →L[ℂ] Wp)) →ₗ[ℂ] RadSp k r z z' π π' :=
  (rma_resK hz hz').comp (Submodule.projectionOnto _ _
    (Submodule.exists_isCompl (rma_K k r z z' π π')).choose_spec)
variable (V : Type) [AddCommGroup V] [Module ℂ V] in

def rma_fst : Pr V →ₐ[ℂ] Module.End ℂ V where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
variable (k r z z') in

def rma_Loc {E : Type*} (N : OM (Fn k r E)) : Prop :=
  ∀ a b (f₁ f₂ : Fn k r E), (∀ y ∈ DomR k r z z', f₁ y.1 y.2 = f₂ y.1 y.2) →
    ∀ y ∈ DomR k r z z', N a b f₁ y.1 y.2 = N a b f₂ y.1 y.2
def rma_Rel (M : Matrix (Fin 2) (Fin 2) (Pr (RadSp k r z z' π π'))) (N : OM (Fn k r (Wq →L[ℂ] Wp))) : Prop :=
  ∀ a b (Ψ : RadSp k r z z' π π'), ∀ y ∈ DomR k r z z',
    ((rma_fst _ (M a b) Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) y.1 y.2 = N a b (Ψ : Fn k r _) y.1 y.2
end rma
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section rma2
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end rma2
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section rma3
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
def rma_pref (L : R.LevelData (Pr (RadSp k r z z' π π')) r) (Y : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) (Pr (RadSp k r z z' π π'))
  | 0 => 1
  | n + 1 => if h : n < r then Wd.Ts (P5.site L ⟨n, h⟩) Y * rma_pref L Y n else rma_pref L Y n
variable (k r z z') in

def rma_Qop (s : ℂ) : ℂ → Wd.M2 (D.Op (Mx k r → (Wq →L[ℂ] Wp))) := fun Y =>
  Matrix.of fun a b => (fun f => s • tL k r z z' 0 Y a b f : D.Op (Mx k r → (Wq →L[ℂ] Wp)))
end rma3
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P
end
section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
namespace Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section sqQuant
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def sqGood (d : ℕ) (c : Mat k r → ℂ) : Prop :=
  (∀ F : Mat k r → (Wq →L[ℂ] Wp), CkOn (⊤ : ℕ∞) (GV k r) F → CkOn (⊤ : ℕ∞) (GV k r) (fun g => c g • F g)) ∧
  ∀ (A : ℝ) (m : ℕ) (F : Mat k r → (Wq →L[ℂ] Wp)), InCC (A + d) m F → InCC A m (fun g => c g • F g)
def sqOp (d o : ℕ) (Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  (∀ F, CkOn (⊤ : ℕ∞) (GV k r) F → CkOn (⊤ : ℕ∞) (GV k r) (Θ F)) ∧
  ∀ (A : ℝ) (m : ℕ) (F : Mat k r → (Wq →L[ℂ] Wp)), CkOn (⊤ : ℕ∞) (GV k r) F → InCC (A + d) (m + o) F →
    InCC A m (Θ F)
variable {Wp Wq}
end sqQuant
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix MeasureTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section sqGraded
variable {X : Type} [AddCommGroup X] [Module ℂ X]
structure sqGr (S : ℕ → D.Op X → Prop) : Prop where
  zero : ∀ N, S N 0
  one : S 0 1
  add : ∀ N a b, S N a → S N b → S N (a + b)
  mul : ∀ N M a b, S N a → S M b → S (N + M) (a * b)
  cop : ∀ c, S 0 (D.cOp c)
  mono : ∀ N a, S N a → S (N + 1) a
variable {S : ℕ → D.Op X → Prop} {Sl : Type} [Fintype Sl] [DecidableEq Sl]
def sqAll (S : ℕ → D.Op X → Prop) (N : ℕ) (M : Wd.SlopeTestRemainingChoices Sl (D.Op X)) : Prop := ∀ a b, S N (M a b)
def sqAll2 (S : ℕ → D.Op X → Prop) (N : ℕ) (M : Wd.M2 (Wd.SlopeTestRemainingChoices Sl (D.Op X))) : Prop := ∀ p q, sqAll S N (M p q)
end sqGraded
section sqLin
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def sqS (N : ℕ) (Θ : D.Op (Mat k r → (Wq →L[ℂ] Wp))) : Prop :=
  sqOp Wp Wq (2 * N) ((2 * r + k + 1) * N) Θ ∧
  (∀ (F F' : Mat k r → (Wq →L[ℂ] Wp)) (c : ℂ), CkOn (⊤ : ℕ∞) (GV k r) F → CkOn (⊤ : ℕ∞) (GV k r) F' →
    ∀ g ∈ GV k r, Θ (F + c • F') g = Θ F g + c • Θ F' g) ∧
  (∀ F F' : Mat k r → (Wq →L[ℂ] Wp), CkOn (⊤ : ℕ∞) (GV k r) F → CkOn (⊤ : ℕ∞) (GV k r) F' →
    (∀ g ∈ GV k r, F g = F' g) → ∀ g ∈ GV k r, Θ F g = Θ F' g)
variable {Wp Wq}
end sqLin
end Formalism.FourierDecayAlt.P.JCx2
end
section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix MeasureTheory Filter
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section sqBeta
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]
variable [FiniteDimensional ℂ Wp]
end sqBeta
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCx2
open scoped ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P
end
section
open MeasureTheory Matrix
open scoped ENNReal NNReal ContDiff
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section rankOne
variable {k r : ℕ}
def rbO (T T' : ℝ) : Set ℂ := {ζ | T * T' < Complex.normSq ζ}
def rbEf (k r : ℕ) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ) : Mt k r := B2.embWb k r (μsec ζ)
def rbE (k r : ℕ) (T T' : ℝ) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ) : Mt k r :=
  (rbO T T').indicator (rbEf k r μsec) ζ
def rbMul (p : Mt k r × Mt k r) : Mt k r := B7.mulM p.1 p.2
def rbPsi (k r : ℕ) (T T' : ℝ) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (a : ℂ × (Mt k r × Mt k r)) : Mt k r :=
  rbMul (rbMul (B7.invM a.2.1, rbE k r T T' μsec a.1), a.2.2)
def rbW (k : ℕ) (T T' : ℝ) (ζ : ℂ) : ℝ≥0∞ := ENNReal.ofReal (B2.zWeight k T T' ζ)
def rbP (k r : ℕ) (T T' : ℝ) (μW μW' : Measure (Mt k r)) : Measure (ℂ × (Mt k r × Mt k r)) :=
  ((volume : Measure ℂ).withDensity (rbW k T T')).prod (μW.prod μW')
end rankOne
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section rankOneB
variable {k r : ℕ}
end rankOneB
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section slices
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {z z' : Fin (2 * r + k + 1) → ℂ} {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
end slices
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section point
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def rbGauge (k r : ℕ) (c : Fin r → ℂ) : ℝ :=
  ∏ a : Fin r, (if a.val < (Fin.last r).val then ‖c a‖ ^ (Mdim k r a - 1) else 1)
end point
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pairAt
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end pairAt
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section weight
variable {k r : ℕ}
end weight
section integrable
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end integrable
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section assembly
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end assembly
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P
end
section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
namespace Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pdQuant
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def pdGood (d : ℕ) (c : Mat k r → ℂ) : Prop :=
  (∀ F : Mat k r → (Wq →L[ℂ] Wp), CkOn (⊤ : ℕ∞) (GV k r) F → CkOn (⊤ : ℕ∞) (GV k r) (fun g => c g • F g)) ∧
  ∀ (A : ℝ) (m : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Mat k r → (Wq →L[ℂ] Wp)) (b : ℝ), CCle (A + d) m F b →
    CCle A m (fun g => c g • F g) (K * b)
def pdOp (d o : ℕ) (Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  (∀ F, CkOn (⊤ : ℕ∞) (GV k r) F → CkOn (⊤ : ℕ∞) (GV k r) (Θ F)) ∧
  ∀ (A : ℝ) (m : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Mat k r → (Wq →L[ℂ] Wp)) (b : ℝ), CkOn (⊤ : ℕ∞) (GV k r) F →
    CCle (A + d) (m + o) F b → CCle A m (Θ F) (K * b)
variable {Wp Wq}
end pdQuant
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pdOps
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def pdS (N : ℕ) (Θ : D.Op (Mat k r → (Wq →L[ℂ] Wp))) : Prop :=
  pdOp Wp Wq (2 * N) ((2 * r + k + 1) * N) Θ
end pdOps
end Formalism.FourierDecayAlt.P.JCx2
end
section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pdCut
variable {k r : ℕ}
def pdChi (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)
def pdSq (M : Mat k r) : ℝ := ∑ i, ∑ j, Complex.normSq (M i j)
def pdPhi (M : Mat k r) : ℂ := ((pdChi (pdSq M) : ℝ) : ℂ)
def pdPsi (R : ℝ) (g : Mat k r) : ℂ := 1 - pdPhi (R⁻¹ • g)
end pdCut
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pdCutBound
variable {k r : ℕ}
end pdCutBound
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pdCutCC
variable {k r : ℕ}
end pdCutCC
end Formalism.FourierDecayAlt.P.JCx2
end
section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
open scoped ComplexOrder ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pdMain
end pdMain
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
open scoped ComplexOrder ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pdMain2
end pdMain2
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
open scoped ComplexOrder ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.JCx2
end
section
end
section
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
section
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt
section classesM
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def KKcM (Bs : B.RealPlaceData k r Wp Wq) (A : ℝ) (mm : ℕ) : Submodule ℂ (B.Mat k r → (Wq →L[ℂ] Wp)) where
  carrier := {F | ∃ ε, 0 < ε ∧ JC.CCCoefM Bs A mm ε F}
  zero_mem' := ⟨1, one_pos, ckOn_zero', ⟨0, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_zero⟩, fun _ _ h => (h rfl).elim⟩
  add_mem' := by
    rintro F F' ⟨ε, hε, hF1, ⟨c, hc⟩, hF3⟩ ⟨ε', hε', hF1', ⟨c', hc'⟩, hF3'⟩
    refine ⟨min ε ε', lt_min hε hε', ckOn_add' hF1 hF1', ⟨c + c', Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_add hc hc'⟩,
      fun g hg hne => ?_⟩
    by_cases h : F g = 0
    · have h' : F' g ≠ 0 := by simpa [h] using hne
      exact (min_le_right _ _).trans (hF3' g hg h')
    · exact (min_le_left _ _).trans (hF3 g hg h)
  smul_mem' := by
    rintro a F ⟨ε, hε, hF1, ⟨c, hc⟩, hF3⟩
    refine ⟨ε, hε, ckOn_smul' a hF1, ⟨‖a‖ * c, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_smul a hc⟩, fun g hg hne => ?_⟩
    refine hF3 g hg fun h => hne ?_
    simp [h]
end classesM
end Formalism.FourierDecayAlt.P.JCx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
open scoped ComplexOrder
end Formalism.FourierDecayAlt.P
end
end


