-- Prove2me | Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T22:38:16.300246+00:00
-- url     : https://prove2.me/theorems/af817622-0333-5ada-ad9e-f274db4968f3
-- title:
--   Unipotent Radical Coordinate Homeomorph
-- statement:
--   Definitions and structural lemmas for Unipotent Radical Coordinate Homeomorph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalCoordinateHomeomorph.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_3a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHyperbolicPlaneRestrictedForm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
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
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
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
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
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
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_53.hex_a1.Thm_GlobalTheory_ThK_UnipDom_Additive_cA_inclR
import Theorems.hex_d4.hex_44.Thm_GlobalTheory_ThK_UnipDom_Additive_fA_add_left
import Theorems.hex_df.hex_cc.Thm_GlobalTheory_ThK_UnipDom_Additive_fA_incV
import Theorems.hex_6b.hex_e9.Thm_GlobalTheory_ThK_UnipDom_Additive_fA_smul_left
import Theorems.hex_7c.hex_40.Thm_GlobalTheory_ThK_UnipDom_Additive_incM_mulVec_incV
import Theorems.hex_cb.hex_bc.Thm_GlobalTheory_ThK_UnipDom_Additive_single_eq_incV
import Theorems.hex_6f.hex_dc.Thm_GlobalTheory_ThK_UnipDom_Inverse_cA_cA
import Theorems.hex_5e.hex_9c.Thm_GlobalTheory_ThK_UnipDom_Inverse_cA_inclR
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_add_left
import Theorems.hex_ab.hex_70.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_incV
import Theorems.hex_bd.hex_ee.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_smul_left
import Theorems.hex_e0.hex_82.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_sub_left
import Theorems.hex_58.hex_59.Thm_GlobalTheory_ThK_UnipDom_MatEq_fA_add_right
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_ThK_UnipDom_MatEq_fA_mulVec_left
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_ThK_UnipDom_MatEq_fA_smul_right
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.UnipChart
open GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.MatEq GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def pVec {d b : ℕ} (H : Plane E d b) (β : Fin b → AE F E) (c : AE F E) : Fin d → AE F E :=
  incM F H.ι *ᵥ β + c • incV F H.x
def uMat (σ : E →ₐ[F] E) {d b : ℕ} (J : Matrix (Fin d) (Fin d) E) (H : Plane E d b) (β : Fin b → AE F E)
    (c : AE F E) : Matrix (Fin d) (Fin d) (AE F E) :=
  1 + Matrix.vecMulVec (pVec H β c) (incM F J *ᵥ fun i => cA σ (incV F H.x i)) -
    Matrix.vecMulVec (incV F H.x) (incM F J *ᵥ fun i => cA σ ((incM F H.ι *ᵥ β) i))
theorem uMat_mulVec (σ : E →ₐ[F] E) {d b : ℕ} (J : Matrix (Fin d) (Fin d) E) (H : Plane E d b)
    (β : Fin b → AE F E) (c : AE F E) (v : Fin d → AE F E) :
    uMat σ J H β c *ᵥ v = v + fA σ J v (incV F H.x) • pVec H β c - fA σ J v (incM F H.ι *ᵥ β) • incV F H.x := by
  simp only [uMat, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, fA]
  funext i
  simp [dotProduct_comm, mul_comm]
theorem fA_flip {σ : E →ₐ[F] E} (hσ : ∀ e, σ (σ e) = e) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : ∀ i j, σ (J j i) = J i j) (v w : Fin n → AE F E) : fA σ J w v = cA σ (fA σ J v w) := by
  have hJ' : ∀ i k, cA σ (incM F J i k) = incM F J k i := by
    intro i k; simp [incM, GlobalTheory.ThK.UnipDom.Inverse.cA_inclR, hJ]
  simp only [fA, dotProduct, Matrix.mulVec, map_sum, map_mul, GlobalTheory.ThK.UnipDom.Inverse.cA_cA hσ, hJ', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring
theorem cA_incM_mulVec (σ : E →ₐ[F] E) {m n : ℕ} (N : Matrix (Fin m) (Fin n) E) (v : Fin n → AE F E) :
    (fun i => cA σ ((incM F N *ᵥ v) i)) = incM F (N.map σ) *ᵥ fun i => cA σ (v i) := by
  funext i
  simp [incM, Matrix.mulVec, dotProduct, map_sum, map_mul, GlobalTheory.ThK.UnipDom.Inverse.cA_inclR]
theorem fA_incM_incM (σ : E →ₐ[F] E) {d b : ℕ} (J : Matrix (Fin d) (Fin d) E) (N : Matrix (Fin d) (Fin b) E)
    (β γ : Fin b → AE F E) : fA σ J (incM F N *ᵥ β) (incM F N *ᵥ γ) = fA σ (Nᵀ * J * N.map σ) β γ := by
  simp only [fA, cA_incM_mulVec]
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 2
  simp [incM, Matrix.map_mul, Matrix.transpose_map, Matrix.mul_assoc]
theorem fA_sub_right (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v w w' : Fin n → AE F E) :
    fA σ J v (w - w') = fA σ J v w - fA σ J v w' := by
  have : (fun i => cA σ ((w - w') i)) = (fun i => cA σ (w i)) - (fun i => cA σ (w' i)) := by
    funext i; simp
  simp only [fA, this, Matrix.mulVec_sub, dotProduct_sub]
theorem fA_neg_right (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v w : Fin n → AE F E) :
    fA σ J v (-w) = -fA σ J v w := by
  have : (fun i => cA σ ((-w) i)) = -(fun i => cA σ (w i)) := by
    funext i; simp
  simp only [fA, this, Matrix.mulVec_neg, dotProduct_neg]
section Plane
variable {σ : E →ₐ[F] E} {d b : ℕ} {J : Matrix (Fin d) (Fin d) E} {H : Plane E d b}
theorem fA_iota_left (v : Fin d → E) (hv : ∀ u, form σ J (H.ι *ᵥ u) v = 0) (z : Fin b → AE F E) :
    fA σ J (incM F H.ι *ᵥ z) (incV F v) = 0 := by
  rw [fA_mulVec_left]
  have : ∀ j, fA σ J (incM F H.ι *ᵥ Pi.single j 1) (incV F v) = 0 := by
    intro j
    rw [Additive.single_eq_incV, Additive.incM_mulVec_incV, Additive.fA_incV, hv, map_zero]
  simp only [this]
  simp
structure Hyp (σ : E →ₐ[F] E) (J : Matrix (Fin d) (Fin d) E) (J₁ : Matrix (Fin b) (Fin b) E) (H : Plane E d b) : Prop where
  invol : ∀ e, σ (σ e) = e
  herm : ∀ i j, σ (J j i) = J i j
  xx : form σ J H.x H.x = 0
  yy : form σ J H.y H.y = 0
  xy : form σ J H.x H.y = 1
  orth : ∀ u, form σ J (H.ι *ᵥ u) H.x = 0 ∧ form σ J (H.ι *ᵥ u) H.y = 0
  gram : H.ιᵀ * J * H.ι.map σ = J₁
variable {J₁ : Matrix (Fin b) (Fin b) E}
theorem Hyp.ix (h : Hyp σ J J₁ H) (z : Fin b → AE F E) : fA σ J (incM F H.ι *ᵥ z) (incV F H.x) = 0 :=
  fA_iota_left _ (fun u => (h.orth u).1) z
theorem Hyp.xi (h : Hyp σ J J₁ H) (z : Fin b → AE F E) : fA σ J (incV F H.x) (incM F H.ι *ᵥ z) = 0 := by
  rw [fA_flip h.invol h.herm, h.ix, map_zero]
theorem Hyp.fxx (h : Hyp σ J J₁ H) : fA σ J (incV F H.x) (incV F H.x) = 0 := by
  rw [Additive.fA_incV, h.xx, map_zero]
theorem Hyp.ii (h : Hyp σ J J₁ H) (β γ : Fin b → AE F E) :
    fA σ J (incM F H.ι *ᵥ β) (incM F H.ι *ᵥ γ) = fA σ J₁ β γ := by
  rw [fA_incM_incM, h.gram]
end Plane
example : Hyp (AlgHom.id ℚ ℚ) !![0, 1; 1, 0] (0 : Matrix (Fin 0) (Fin 0) ℚ)
    (⟨![1, 0], ![0, 1], 0, 1⟩ : Plane ℚ 2 0) := by
  refine ⟨fun e => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [form, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · simp [form, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · simp [form, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · intro u; simp [form]
  · ext i; exact i.elim0
section UMat
variable {σ : E →ₐ[F] E} {d b : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}
theorem Hyp.px (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) : fA σ J (pVec H β c) (incV F H.x) = 0 := by
  rw [pVec, fA_add_left, fA_smul_left, h.ix, h.fxx, mul_zero, add_zero]
theorem Hyp.xp (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) : fA σ J (incV F H.x) (pVec H β c) = 0 := by
  rw [pVec, fA_add_right, fA_smul_right, h.xi, h.fxx, mul_zero, add_zero]
theorem Hyp.pi (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (γ : Fin b → AE F E) :
    fA σ J (pVec H β c) (incM F H.ι *ᵥ γ) = fA σ J₁ β γ := by
  rw [pVec, fA_add_left, fA_smul_left, h.xi, h.ii, mul_zero, add_zero]
theorem Hyp.vp (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (v : Fin d → AE F E) :
    fA σ J v (pVec H β c) = fA σ J v (incM F H.ι *ᵥ β) + cA σ c * fA σ J v (incV F H.x) := by
  rw [pVec, fA_add_right, fA_smul_right]
theorem Hyp.pw (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (w : Fin d → AE F E) :
    fA σ J (pVec H β c) w = cA σ (fA σ J w (incM F H.ι *ᵥ β)) + c * cA σ (fA σ J w (incV F H.x)) := by
  rw [pVec, fA_add_left, fA_smul_left, fA_flip h.invol h.herm w (incM F H.ι *ᵥ β),
    fA_flip h.invol h.herm w (incV F H.x)]
theorem Hyp.pp (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) :
    fA σ J (pVec H β c) (pVec H β c) = fA σ J₁ β β := by
  rw [h.vp, h.pi, h.px, mul_zero, add_zero]
theorem Hyp.u_form (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (hc : c + cA σ c = -fA σ J₁ β β)
    (v w : Fin d → AE F E) : fA σ J (uMat σ J H β c *ᵥ v) (uMat σ J H β c *ᵥ w) = fA σ J v w := by
  rw [uMat_mulVec, uMat_mulVec]
  simp only [fA_add_left, fA_sub_left, fA_smul_left, fA_add_right, fA_sub_right, fA_smul_right]
  simp only [h.pp]
  simp only [h.vp, h.pw, h.px, h.xp, h.fxx, h.ix, h.xi, fA_flip h.invol h.herm w (incV F H.x), map_zero]
  linear_combination (fA σ J v (incV F H.x) * cA σ (fA σ J w (incV F H.x))) * hc
theorem fA_mat (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (M : Matrix (Fin n) (Fin n) (AE F E))
    (v w : Fin n → AE F E) :
    fA σ J (M *ᵥ v) (M *ᵥ w) = v ⬝ᵥ ((Mᵀ * incM F J * M.map (cA σ)) *ᵥ fun i => cA σ (w i)) := by
  have hc : (fun i => cA σ ((M *ᵥ w) i)) = M.map (cA σ) *ᵥ fun i => cA σ (w i) := by
    funext i; exact RingHom.map_mulVec (cA σ).toRingHom M w i
  unfold fA
  rw [hc, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]
theorem unitary_of_fA (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (M : Matrix (Fin n) (Fin n) (AE F E))
    (hM : ∀ v w, fA σ J (M *ᵥ v) (M *ᵥ w) = fA σ J v w) : Mᵀ * incM F J * M.map (cA σ) = incM F J := by
  have hs : ∀ l : Fin n, (fun i => cA σ ((Pi.single l (1 : AE F E) : Fin n → AE F E) i)) = Pi.single l 1 := by
    intro l; funext i
    by_cases hi : i = l
    · subst hi; simp
    · simp [hi]
  ext k l
  have := hM (Pi.single k 1) (Pi.single l 1)
  rw [fA_mat] at this
  simp only [fA, hs, single_dotProduct, one_mul, Matrix.mulVec_single_one] at this
  simpa using this
theorem Hyp.u_fx (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (v : Fin d → AE F E) :
    fA σ J (uMat σ J H β c *ᵥ v) (incV F H.x) = fA σ J v (incV F H.x) := by
  rw [uMat_mulVec, fA_sub_left, fA_add_left, fA_smul_left, fA_smul_left, h.px, h.fxx]
  ring
theorem Hyp.u_fi (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (v : Fin d → AE F E) (γ : Fin b → AE F E) :
    fA σ J (uMat σ J H β c *ᵥ v) (incM F H.ι *ᵥ γ) =
      fA σ J v (incM F H.ι *ᵥ γ) + fA σ J v (incV F H.x) * fA σ J₁ β γ := by
  rw [uMat_mulVec, fA_sub_left, fA_add_left, fA_smul_left, fA_smul_left, h.pi, h.xi]
  ring
theorem Hyp.u_mul_u (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (hc : c + cA σ c = -fA σ J₁ β β) :
    uMat σ J H β c * uMat σ J H (-β) (cA σ c) = 1 := by
  have key : ∀ v, uMat σ J H β c *ᵥ (uMat σ J H (-β) (cA σ c) *ᵥ v) = v := by
    intro v
    rw [uMat_mulVec σ J H β c, h.u_fx, h.u_fi]
    rw [uMat_mulVec, pVec, pVec, Matrix.mulVec_neg, fA_neg_right]
    have h1 : fA σ J₁ (-β) β = -fA σ J₁ β β := by simp [fA, neg_dotProduct]
    rw [h1, show cA σ c = -fA σ J₁ β β - c by linear_combination hc]
    simp only [smul_add, smul_sub, smul_neg, add_smul, sub_smul, neg_smul, smul_smul, mul_neg, neg_neg]
    abel
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at this
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using this
end UMat
section Elt
variable {σ : E →ₐ[F] E} {d b : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}
theorem fA₁_neg_neg (σ : E →ₐ[F] E) {n : ℕ} (J₁ : Matrix (Fin n) (Fin n) E) (β : Fin n → AE F E) :
    fA σ J₁ (-β) (-β) = fA σ J₁ β β := by
  rw [fA_neg_right]; simp [fA, neg_dotProduct]
theorem Hyp.hc_inv (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (hc : c + cA σ c = -fA σ J₁ β β) :
    cA σ c + cA σ (cA σ c) = -fA σ J₁ (-β) (-β) := by
  rw [cA_cA h.invol, fA₁_neg_neg]; linear_combination hc
theorem Hyp.u_mul_u' (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (hc : c + cA σ c = -fA σ J₁ β β) :
    uMat σ J H (-β) (cA σ c) * uMat σ J H β c = 1 := by
  have := h.u_mul_u (-β) (cA σ c) (h.hc_inv β c hc)
  rwa [neg_neg, cA_cA h.invol] at this
def uElt (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (hc : c + cA σ c = -fA σ J₁ β β) : UA σ J :=
  ⟨⟨uMat σ J H β c, uMat σ J H (-β) (cA σ c), h.u_mul_u β c hc, h.u_mul_u' β c hc⟩,
    unitary_of_fA σ J _ (h.u_form β c hc)⟩
end Elt
section Span
variable {σ : E →ₐ[F] E} {d b : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}
end Span
section Shape
variable {σ : E →ₐ[F] E} {d b : ℕ} {W : Spc F E d} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}
end Shape
section Adapted
end Adapted
section Cont
variable {σ : E →ₐ[F] E} {d b : ℕ}
end Cont
end GlobalTheory.UnipChart


