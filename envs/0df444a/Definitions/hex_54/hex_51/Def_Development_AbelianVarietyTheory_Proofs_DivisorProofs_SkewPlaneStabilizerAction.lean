-- Prove2me | Definitions.hex_54.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneStabilizerAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneStabilizerAction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T22:30:44.942205+00:00
-- url     : https://prove2.me/theorems/545153a6-5cb6-5152-a351-8a7b7cb9cd86
-- title:
--   Skew Plane Stabilizer Action
-- statement:
--   Definitions and structural lemmas for Skew Plane Stabilizer Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneStabilizerAction.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_4e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeAdditive
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_39.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermGrowth
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviOfUnit
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_25.Thm_GlobalTheory_AdelicPlaneLevi_cA_cA
import Theorems.hex_e6.hex_9c.Thm_GlobalTheory_AdelicPlaneLevi_cA_incl
import Theorems.hex_f0.hex_af.Thm_GlobalTheory_AdelicPlaneLevi_eq_of_form
import Theorems.hex_20.hex_7f.Thm_GlobalTheory_AdelicPlaneLevi_eq_of_mulVec
import Theorems.hex_ce.hex_47.Thm_GlobalTheory_AdelicPlaneLevi_fR_add_left
import Theorems.hex_52.hex_73.Thm_GlobalTheory_AdelicPlaneLevi_fR_inc
import Theorems.hex_a3.hex_4b.Thm_GlobalTheory_AdelicPlaneLevi_fR_mulVec
import Theorems.hex_69.hex_e0.Thm_GlobalTheory_AdelicPlaneLevi_fR_skew
import Theorems.hex_2c.hex_f7.Thm_GlobalTheory_AdelicPlaneLevi_fR_smul_left
import Theorems.hex_00.hex_c5.Thm_GlobalTheory_AdelicPlaneLevi_fR_smul_right
import Theorems.hex_d9.hex_a6.Thm_GlobalTheory_AdelicPlaneLevi_fR_sub_left
import Theorems.hex_a7.hex_3f.Thm_GlobalTheory_AdelicPlaneLevi_fR_sub_right
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_43.hex_6b.Thm_GlobalTheory_CtTyp_coe_twAbs
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_d5.hex_5b.Thm_GlobalTheory_LeviIdeleHom_cA_cA
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_4f.hex_d6.Thm_GlobalTheory_LeviTorus_cA_incl
import Theorems.hex_1a.hex_8b.Thm_GlobalTheory_LeviUniqueCartan_incV_mulVec
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_5a.hex_56.Thm_GlobalTheory_PlaneProj_cA_incV
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_5b.hex_c7.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_decompA
import Theorems.hex_d5.hex_6c.Thm_GlobalTheory_TriangleColumns_decomp
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_TriangleRows_decomp
import Theorems.hex_9e.hex_ed.Thm_GlobalTheory_UnipCocptForm_decomp
import Theorems.hex_6c.hex_2d.Thm_GlobalTheory_UnipCocptForm_incV_mulVec
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CtTyp.coe_twAbs
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
namespace GlobalTheory.StabLine
open GlobalTheory.AdelicPlaneLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
abbrev gm {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (p : GAd σ J) : Matrix (Fin n) (Fin n) (AE F E) := (matHom _ σ J p).1
theorem gm_one {n : ℕ} {J : Matrix (Fin n) (Fin n) E} : gm (1 : GAd σ J) = 1 := by
  simp only [gm, map_one, Units.val_one]
theorem gm_mul {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (p q : GAd σ J) : gm (p * q) = gm p * gm q := by
  simp only [gm, map_mul, Units.val_mul]
theorem gm_inv_mul {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (p : GAd σ J) : gm p⁻¹ * gm p = 1 := by
  simp only [gm, map_inv]; exact Units.inv_mul _
theorem fR_gm (hσ : ∀ x, σ (σ x) = x) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {c : E} (hc : c ≠ 0)
    (p : GAd σ (c • J.map σ)) (u v : Fin n → AE F E) :
    fR (cA σ).toRingHom (incM F J) (gm p *ᵥ u) (gm p *ᵥ v) = fR (cA σ).toRingHom (incM F J) u v := by
  have hU : (gm p)ᵀ * incM F J * (gm p).map (cA σ).toRingHom = incM F J :=
    ((GlobalTheory.ThK.SquareIntegrability.toGAd hσ J hc).symm p).2
  rw [fR_mulVec, hU]; rfl
theorem mul_fR_eq_one (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {c : E} (hc : c ≠ 0)
    {x y : Fin n → E} (hxy : form σ J x y = 1) (p : GAd σ (c • J.map σ)) {t : AE F E}
    (ht : gm p *ᵥ incV F x = t • incV F x) : t * fR (cA σ).toRingHom (incM F J) (incV F x) (gm p *ᵥ incV F y) = 1 := by
  have h := fR_gm hσ J hc p (incV F x) (incV F y)
  rw [ht, fR_smul_left, fR_inc, hxy, map_one] at h
  exact h
def stab (hσ : ∀ x, σ (σ x) = x) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {c : E} (hc : c ≠ 0)
    (x y : Fin n → E) (hxy : form σ J x y = 1) : Subgroup (GAd σ (c • J.map σ)) where
  carrier := {p | ∃ t : AE F E, gm p *ᵥ incV F x = t • incV F x}
  one_mem' := ⟨1, by rw [gm_one, Matrix.one_mulVec, one_smul]⟩
  mul_mem' := by
    rintro p q ⟨t, ht⟩ ⟨s, hs⟩
    refine ⟨s * t, ?_⟩
    rw [gm_mul, ← Matrix.mulVec_mulVec, hs, Matrix.mulVec_smul, ht, smul_smul]
  inv_mem' := by
    rintro p ⟨t, ht⟩
    refine ⟨fR (cA σ).toRingHom (incM F J) (incV F x) (gm p *ᵥ incV F y), ?_⟩
    have e := mul_fR_eq_one hσ hc hxy p ht
    have h1 : incV F x = t • (gm p⁻¹ *ᵥ incV F x) := by
      rw [← Matrix.mulVec_smul, ← ht, Matrix.mulVec_mulVec, gm_inv_mul, Matrix.one_mulVec]
    generalize fR (cA σ).toRingHom (incM F J) (incV F x) (gm p *ᵥ incV F y) = s at e ⊢
    calc gm p⁻¹ *ᵥ incV F x = (t * s) • (gm p⁻¹ *ᵥ incV F x) := by rw [e, one_smul]
      _ = s • (t • (gm p⁻¹ *ᵥ incV F x)) := by rw [smul_smul, mul_comm]
      _ = s • incV F x := by rw [← h1]
end GlobalTheory.StabLine
noncomputable section
namespace GlobalTheory.StabLine
open GlobalTheory.AdelicPlaneLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
local instance topRingAE : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
def tv {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) {J' : Matrix (Fin n) (Fin n) E} (p : GAd σ J') : AE F E :=
  fR (cA σ).toRingHom (incM F J) (gm p *ᵥ incV F x) (incV F y)
variable {hσ : ∀ x, σ (σ x) = x} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {c : E} {hc : c ≠ 0}
    {x y : Fin n → E} {hxy : form σ J x y = 1}
theorem gm_x {p : GAd σ (c • J.map σ)} (hp : p ∈ stab hσ J hc x y hxy) : gm p *ᵥ incV F x = tv J x y p • incV F x := by
  obtain ⟨t, ht⟩ := hp
  rw [tv, ht, fR_smul_left, fR_inc, hxy, map_one, mul_one]
theorem isUnit_tv {p : GAd σ (c • J.map σ)} (hp : p ∈ stab hσ J hc x y hxy) : IsUnit (tv (σ := σ) J x y p) :=
  ⟨⟨_, _, mul_fR_eq_one hσ hc hxy p (gm_x hp), by rw [mul_comm]; exact mul_fR_eq_one hσ hc hxy p (gm_x hp)⟩, rfl⟩
variable (hσ J hc x y hxy) in

def tHom : stab hσ J hc x y hxy →* AE F E where
  toFun p := tv J x y p.1
  map_one' := by
    show fR _ _ (gm (1 : GAd σ (c • J.map σ)) *ᵥ _) _ = 1
    rw [gm_one, Matrix.one_mulVec, fR_inc, hxy, map_one]
  map_mul' p q := by
    show fR _ _ (gm (p.1 * q.1) *ᵥ _) _ = tv J x y p.1 * tv J x y q.1
    rw [gm_mul, ← Matrix.mulVec_mulVec, gm_x q.2, Matrix.mulVec_smul, gm_x p.2, smul_smul, fR_smul_left, fR_inc, hxy,
      map_one, mul_one, mul_comm]
variable (hσ J hc x y hxy) in

def tUnits : stab hσ J hc x y hxy →* (AE F E)ˣ := IsUnit.liftRight (tHom hσ J hc x y hxy) fun p => isUnit_tv p.2
end GlobalTheory.StabLine
noncomputable section
namespace GlobalTheory.StabLine
open GlobalTheory.AdelicPlaneLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem fR_mulVec_rect {R : Type} [CommRing R] (cc : R →+* R) {a b : ℕ} (J : Matrix (Fin a) (Fin a) R)
    (X : Matrix (Fin a) (Fin b) R) (u v : Fin b → R) :
    fR cc J (X *ᵥ u) (X *ᵥ v) = fR cc (Xᵀ * J * X.map cc) u v := by
  have h : (fun i => cc ((X *ᵥ v) i)) = X.map cc *ᵥ fun i => cc (v i) := by
    funext i; exact RingHom.map_mulVec cc X v i
  simp only [fR, h]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Xᵀ, Matrix.vecMul_transpose]
theorem fR_mulVec_left {R : Type} [CommRing R] (cc : R →+* R) {a b : ℕ} (J : Matrix (Fin a) (Fin a) R)
    (X : Matrix (Fin a) (Fin b) R) (z : Fin b → R) (v : Fin a → R) :
    fR cc J (X *ᵥ z) v = z ⬝ᵥ (Xᵀ * J) *ᵥ (fun i => cc (v i)) := by
  simp only [fR]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z Xᵀ, Matrix.vecMul_transpose]
theorem tr_mul_mulVec_eq_zero {n n₁ : ℕ} {J : Matrix (Fin n) (Fin n) E} {ι : Matrix (Fin n) (Fin n₁) E} {v : Fin n → E}
    (h : ∀ u, form σ J (ι *ᵥ u) v = 0) : (ιᵀ * J) *ᵥ (fun i => σ (v i)) = 0 := by
  funext i
  have := h (Pi.single i 1)
  rw [Matrix.mulVec_single_one] at this
  rw [← Matrix.mulVec_mulVec]
  exact this
theorem cA_incV {n : ℕ} (v : Fin n → E) : (fun i => (cA σ).toRingHom (incV F v i)) = incV F (fun i => σ (v i)) := by
  funext i; exact cA_incl σ (v i)
theorem fR_incM_left {n n₁ : ℕ} {J : Matrix (Fin n) (Fin n) E} {ι : Matrix (Fin n) (Fin n₁) E} {v : Fin n → E}
    (h : ∀ u, form σ J (ι *ᵥ u) v = 0) (z : Fin n₁ → AE F E) :
    fR (cA σ).toRingHom (incM F J) (incM F ι *ᵥ z) (incV F v) = 0 := by
  rw [fR_mulVec_left, cA_incV]
  have e : (incM F ι)ᵀ * incM F J = incM F (ιᵀ * J) := by
    simp only [incM, Matrix.map_mul, Matrix.transpose_map]
  rw [e, ← GlobalTheory.UnipCocptForm.incV_mulVec, tr_mul_mulVec_eq_zero h]
  simp [incV, dotProduct]
theorem mulVec_eq_zero_of_tr {n n₁ : ℕ} (hσ : ∀ x, σ (σ x) = x) {J : Matrix (Fin n) (Fin n) E}
    {J₁ : Matrix (Fin n₁) (Fin n₁) E} {ι : Matrix (Fin n) (Fin n₁) E} {A : Matrix (Fin n₁) (Fin n) E} (hd : J₁.det ≠ 0)
    (hA : ιᵀ * J = J₁ * A.map σ) {v : Fin n → E} (h : ∀ u, form σ J (ι *ᵥ u) v = 0) : A *ᵥ v = 0 := by
  have e := tr_mul_mulVec_eq_zero h
  rw [hA, ← Matrix.mulVec_mulVec] at e
  have e2 : A.map σ *ᵥ (fun i => σ (v i)) = fun i => σ ((A *ᵥ v) i) := by
    funext i; exact (RingHom.map_mulVec (σ : E →+* E) A v i).symm
  rw [e2] at e
  have e3 := Matrix.eq_zero_of_mulVec_eq_zero hd e
  funext i
  have := congrFun e3 i
  simp only [Pi.zero_apply] at this ⊢
  rw [← hσ ((A *ᵥ v) i), this, map_zero]
end GlobalTheory.StabLine
noncomputable section
namespace GlobalTheory.StabLine
open GlobalTheory.AdelicPlaneLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def hm {n n₁ : ℕ} (A : Matrix (Fin n₁) (Fin n) E) (ι : Matrix (Fin n) (Fin n₁) E) {J' : Matrix (Fin n) (Fin n) E}
    (p : GAd σ J') : Matrix (Fin n₁) (Fin n₁) (AE F E) :=
  incM F A * gm p * incM F ι
theorem incM_one' {n : ℕ} : incM F (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  simp only [incM, Matrix.map_one _ (map_zero _) (map_one _)]
theorem incM_mul'' {a b d : ℕ} (X : Matrix (Fin a) (Fin b) E) (Y : Matrix (Fin b) (Fin d) E) :
    incM F (X * Y) = incM F X * incM F Y := by
  simp only [incM, Matrix.map_mul]
variable {hσ : ∀ x, σ (σ x) = x} {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁} {c : E} {hc : c ≠ 0}
  {hxy : form σ W.J H.x H.y = 1}
theorem fR_basic (hσ' : ∀ x, σ (σ x) = x) (hH : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) :
    fR (cA σ).toRingHom (incM F W.J) (incV F H.x) (incV F H.x) = 0 ∧
    fR (cA σ).toRingHom (incM F W.J) (incV F H.y) (incV F H.x) = -1 ∧
    (∀ r, (cA σ).toRingHom ((cA σ).toRingHom r) = r) ∧
    ∀ i j, (cA σ).toRingHom (incM F W.J j i) = -incM F W.J i j := by
  have hcc : ∀ r, (cA σ).toRingHom ((cA σ).toRingHom r) = r := cA_cA σ hσ'
  have hJ : ∀ i j, (cA σ).toRingHom (incM F W.J j i) = -incM F W.J i j := fun i j => by
    change cA σ (inclR (F := F) (AF F) (W.J j i)) = -inclR (F := F) (AF F) (W.J i j)
    rw [cA_incl, hsk, map_neg]
  refine ⟨by rw [fR_inc, hH.2.1, map_zero], ?_, hcc, hJ⟩
  have := fR_skew (cA σ).toRingHom (incM F W.J) hcc hJ (incV F H.x) (incV F H.y)
  rw [fR_inc, hH.2.2.2.1, map_one, map_one] at this
  linear_combination this
theorem decomp (hH : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (hd : W₁.J.det ≠ 0)
    {A : Matrix (Fin n₁) (Fin n) E} (hA1 : A * H.ι = 1) (hA2 : H.ιᵀ * W.J = W₁.J * A.map σ)
    {p : GAd σ (c • W.J.map σ)} (hp : p ∈ stab hσ W.J hc H.x H.y hxy) (z : Fin n₁ → AE F E) :
    fR (cA σ).toRingHom (incM F W.J) (gm p *ᵥ (incM F H.ι *ᵥ z)) (incV F H.x) = 0 ∧
      ∃ a : AE F E, gm p *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (hm A H.ι p *ᵥ z) + a • incV F H.x := by
  obtain ⟨hxx, hyx, -, -⟩ := fR_basic hσ hH hsk
  have hox : ∀ w, fR (cA σ).toRingHom (incM F W.J) (incM F H.ι *ᵥ w) (incV F H.x) = 0 :=
    fR_incM_left fun u => (hH.2.2.2.2.1 u).1
  have h0 : fR (cA σ).toRingHom (incM F W.J) (gm p *ᵥ (incM F H.ι *ᵥ z)) (incV F H.x) = 0 := by
    have e1 := fR_gm hσ W.J hc p (incM F H.ι *ᵥ z) (incV F H.x)
    rw [gm_x hp, fR_smul_right, hox] at e1
    exact (((isUnit_tv hp).map (cA σ).toRingHom).mul_right_eq_zero).1 e1
  refine ⟨h0, ?_⟩
  obtain ⟨α, β, w, hv⟩ := hH.decompA hσ hsk hd (gm p *ᵥ (incM F H.ι *ᵥ z))
  have hβ : β = 0 := by
    rw [hv, fR_add_left, fR_add_left, fR_smul_left, fR_smul_left, hxx, hyx, hox] at h0
    linear_combination -h0
  have hAx : incM F A *ᵥ incV F H.x = 0 := by
    rw [← GlobalTheory.UnipCocptForm.incV_mulVec, mulVec_eq_zero_of_tr hσ hd hA2 fun u => (hH.2.2.2.2.1 u).1]
    funext i; simp [incV]
  have hAι : incM F A * incM F H.ι = 1 := by rw [← incM_mul'', hA1, incM_one']
  have hw : hm A H.ι p *ᵥ z = w := by
    rw [hm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hβ, zero_smul, add_zero, Matrix.mulVec_add,
      Matrix.mulVec_smul, hAx, smul_zero, zero_add, Matrix.mulVec_mulVec, hAι, Matrix.one_mulVec]
  refine ⟨α, ?_⟩
  rw [hw, hv, hβ, zero_smul, add_zero, add_comm]
end GlobalTheory.StabLine
noncomputable section
namespace GlobalTheory.StabLine
open GlobalTheory.AdelicPlaneLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {hσ : ∀ x, σ (σ x) = x} {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁} {c : E} {hc : c ≠ 0}
  {hxy : form σ W.J H.x H.y = 1}
theorem A_facts (hσ' : ∀ x, σ (σ x) = x) (hH : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁) (hd : W₁.J.det ≠ 0)
    {A : Matrix (Fin n₁) (Fin n) E} (hA1 : A * H.ι = 1) (hA2 : H.ιᵀ * W.J = W₁.J * A.map σ) :
    incM F A *ᵥ incV F H.x = 0 ∧ incM F A * incM F H.ι = 1 := by
  refine ⟨?_, by rw [← incM_mul'', hA1, incM_one']⟩
  rw [← GlobalTheory.UnipCocptForm.incV_mulVec, mulVec_eq_zero_of_tr hσ' hd hA2 fun u => (hH.2.2.2.2.1 u).1]
  funext i; simp [incV]
theorem hm_one {A : Matrix (Fin n₁) (Fin n) E} (hA1 : A * H.ι = 1) {J' : Matrix (Fin n) (Fin n) E} :
    hm A H.ι (1 : GAd σ J') = 1 := by
  rw [hm, gm_one, Matrix.mul_one, ← incM_mul'', hA1, incM_one']
theorem hm_mul (hH : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (hd : W₁.J.det ≠ 0)
    {A : Matrix (Fin n₁) (Fin n) E} (hA1 : A * H.ι = 1) (hA2 : H.ιᵀ * W.J = W₁.J * A.map σ)
    {p q : GAd σ (c • W.J.map σ)} (hp : p ∈ stab hσ W.J hc H.x H.y hxy) (hq : q ∈ stab hσ W.J hc H.x H.y hxy) :
    hm A H.ι (p * q) = hm A H.ι p * hm A H.ι q := by
  obtain ⟨hAx, hAι⟩ := A_facts hσ hH hd hA1 hA2
  refine eq_of_mulVec _ _ fun z => ?_
  obtain ⟨a, ha⟩ := (decomp hH hsk hd hA1 hA2 hq z).2
  obtain ⟨b, hb⟩ := (decomp hH hsk hd hA1 hA2 hp (hm A H.ι q *ᵥ z)).2
  rw [← Matrix.mulVec_mulVec, hm, gm_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha,
    Matrix.mulVec_add, hb, Matrix.mulVec_smul, gm_x hp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hAx, Matrix.mulVec_smul, hAx, Matrix.mulVec_mulVec, hAι, Matrix.one_mulVec]
  simp
theorem gram_inc (hH : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁) :
    (incM F H.ι)ᵀ * incM F W.J * (incM F H.ι).map (cA σ).toRingHom = incM F W₁.J := by
  have e : (incM F H.ι).map (cA σ).toRingHom = incM F (H.ι.map σ) := by
    ext i j; exact cA_incl σ (H.ι i j)
  have e2 : (incM F H.ι)ᵀ = incM F H.ιᵀ := rfl
  rw [e, e2, ← incM_mul'', ← incM_mul'', hH.2.2.2.2.2]
theorem hm_unitary (hH : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (hd : W₁.J.det ≠ 0)
    {A : Matrix (Fin n₁) (Fin n) E} (hA1 : A * H.ι = 1) (hA2 : H.ιᵀ * W.J = W₁.J * A.map σ)
    {p : GAd σ (c • W.J.map σ)} (hp : p ∈ stab hσ W.J hc H.x H.y hxy) :
    (hm A H.ι p)ᵀ * incM F W₁.J * (hm A H.ι p).map (cA σ).toRingHom = incM F W₁.J := by
  obtain ⟨hxx, -, hcc, hJ⟩ := fR_basic hσ hH hsk
  refine eq_of_form (cA σ).toRingHom _ _ fun u v => ?_
  rw [← fR_mulVec]
  change _ = fR (cA σ).toRingHom (incM F W₁.J) u v
  rw [← gram_inc hH, ← fR_mulVec_rect, ← fR_mulVec_rect]
  obtain ⟨hu0, a, ha⟩ := decomp hH hsk hd hA1 hA2 hp u
  obtain ⟨hv0, b, hb⟩ := decomp hH hsk hd hA1 hA2 hp v
  have hu : incM F H.ι *ᵥ (hm A H.ι p *ᵥ u) = gm p *ᵥ (incM F H.ι *ᵥ u) - a • incV F H.x := by rw [ha]; abel
  have hv : incM F H.ι *ᵥ (hm A H.ι p *ᵥ v) = gm p *ᵥ (incM F H.ι *ᵥ v) - b • incV F H.x := by rw [hb]; abel
  have hxv : fR (cA σ).toRingHom (incM F W.J) (incV F H.x) (gm p *ᵥ (incM F H.ι *ᵥ v)) = 0 := by
    have := fR_skew (cA σ).toRingHom (incM F W.J) hcc hJ (gm p *ᵥ (incM F H.ι *ᵥ v)) (incV F H.x)
    rw [hv0, map_zero] at this
    linear_combination this
  rw [hu, hv, fR_sub_left, fR_sub_right, fR_sub_right, fR_smul_left, fR_smul_right, fR_smul_left, fR_smul_right, hu0,
    hxv, hxx, fR_gm hσ W.J hc p]
  ring
end GlobalTheory.StabLine
noncomputable section
namespace GlobalTheory.StabLine
open GlobalTheory.AdelicPlaneLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
local instance topRingAE' : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
variable (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) {c : E} (hc : c ≠ 0)
  (hxy : form σ W.J H.x H.y = 1)
def piU (hH : GlobalTheory.ThK.GLTwo.IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (hd : W₁.J.det ≠ 0)
    (A : Matrix (Fin n₁) (Fin n) E) (hA1 : A * H.ι = 1) (hA2 : H.ιᵀ * W.J = W₁.J * A.map σ) :
    stab hσ W.J hc H.x H.y hxy →* UA σ W₁.J where
  toFun p := ⟨⟨hm A H.ι p.1, hm A H.ι (p⁻¹).1,
    by rw [← hm_mul hH hsk hd hA1 hA2 p.2 (p⁻¹).2, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, hm_one hA1],
    by rw [← hm_mul hH hsk hd hA1 hA2 (p⁻¹).2 p.2, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, hm_one hA1]⟩,
    hm_unitary hH hsk hd hA1 hA2 p.2⟩
  map_one' := Subtype.ext (Units.ext (hm_one hA1))
  map_mul' p q := Subtype.ext (Units.ext (hm_mul hH hsk hd hA1 hA2 p.2 q.2))
end GlobalTheory.StabLine
noncomputable section
namespace GlobalTheory.StabLine
open GlobalTheory.AdelicPlaneLevi
end GlobalTheory.StabLine


