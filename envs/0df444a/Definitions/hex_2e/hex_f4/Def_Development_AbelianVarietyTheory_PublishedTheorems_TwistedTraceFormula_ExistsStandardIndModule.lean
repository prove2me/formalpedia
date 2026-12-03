-- Prove2me | Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:18:20.690263+00:00
-- url     : https://prove2.me/theorems/2ef478f4-4a31-591e-95d2-1c73de29f309
-- title:
--   Exists Standard Ind Module
-- statement:
--   Definitions and structural lemmas for Exists Standard Ind Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsStandardIndModule.lean

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Definitions.hex_e2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMapMulRightEqSmul
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocSizeBlocks
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_11.hex_f4.Thm_GlobalTheory_FlagLeviGroup_continuous_uMat
import Theorems.hex_c5.hex_45.Thm_GlobalTheory_FlagLeviGroup_isClosed_flagM
import Theorems.hex_22.hex_7b.Thm_GlobalTheory_FlagMeas_Model_isIsotropicFlag_unitary_one_one
import Theorems.hex_28.hex_d6.Thm_GlobalTheory_FlagMeas_UnipRad_flagN_subgroup_closed_keeps
import Theorems.hex_00.hex_be.Thm_GlobalTheory_FlagMeas_UnipRad_inv_keeps
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_IsoTorus_exists_frame
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_3f.hex_27.Thm_GlobalTheory_IsoTorus_tor_one
import Theorems.hex_dd.hex_5a.Thm_GlobalTheory_IsoTorus_tor_symm
import Theorems.hex_42.hex_54.Thm_GlobalTheory_IsoTorus_tor_tor
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_5f.hex_b8.Thm_GlobalTheory_LeviIso_Size_detOn_of_frame
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_e0.hex_fe.Thm_GlobalTheory_Orb_isTempered_of_finite
import Theorems.hex_69.hex_6b.Thm_GlobalTheory_RealIwasawa_eq_one_of_mul_mem_compact
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_RealIwasawa_exists_stab_mul_compact
import Theorems.hex_96.hex_48.Thm_GlobalTheory_RealIwasawa_exists_uMat
import Theorems.hex_be.hex_85.Thm_GlobalTheory_RealIwasawa_finrank_map_toLin
import Theorems.hex_2d.hex_e9.Thm_GlobalTheory_RealIwasawa_proj_iso
import Theorems.hex_f4.hex_41.Thm_GlobalTheory_RealIwasawa_proj_mulVec_eq_zero
import Theorems.hex_94.hex_5b.Thm_GlobalTheory_RealIwasawa_uMat_inv_mul
import Theorems.hex_ef.hex_5c.Thm_GlobalTheory_RealIwasawa_uMat_mul
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_RealIwasawa_uMat_mul_inv
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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


set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
abbrev Flag (n a : ℕ) : Type := Fin (a + 1) → Submodule ℂ (Fin n → ℂ)
theorem detOn_mul {g h : Matrix (Fin n) (Fin n) ℂ} {V : Submodule ℂ (Fin n → ℂ)} (hg : ∀ y ∈ V, g *ᵥ y ∈ V)
    (hh : ∀ y ∈ V, h *ᵥ y ∈ V) : detOn (g * h) V = detOn g V * detOn h V := by
  have hg' : ∀ y ∈ V, Matrix.toLin' g y ∈ V := hg
  have hh' : ∀ y ∈ V, Matrix.toLin' h y ∈ V := hh
  have hgh : ∀ y ∈ V, Matrix.toLin' (g * h) y ∈ V := fun y hy => by
    rw [Matrix.toLin'_mul]; exact hg _ (hh y hy)
  rw [detOn, detOn, detOn, dif_pos hg', dif_pos hh', dif_pos hgh, ← norm_mul, ← map_mul]
  congr 2
  ext y : 2
  simp [Matrix.toLin'_mul]
theorem detOn_one (V : Submodule ℂ (Fin n → ℂ)) : detOn 1 V = 1 := by
  have h : ∀ y ∈ V, Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ) y ∈ V := by simp
  rw [detOn, dif_pos h, show (Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ)).restrict h = 1 by ext y : 2; simp]
  simp
variable (ε : Fin n → Bool)
def opp (W : Flag n a) : Flag n a := fun i => (W i).map (Jm ε).mulVecLin
def leviOne (W : Flag n a) : Subgroup (UJ ε) where
  carrier := {g | g ∈ flagM ε W ∧ ∀ i, detOn (uMat g) (W i) = 1}
  one_mem' := ⟨(leviSub ε W).one_mem, fun _ => detOn_one _⟩
  mul_mem' := fun {g h} hg hh => ⟨(leviSub ε W).mul_mem hg.1 hh.1, fun i => by
    rw [uMat_mul, detOn_mul (fun y hy => (hg.1 i y hy).1) (fun y hy => (hh.1 i y hy).1), hg.2, hh.2, one_mul]⟩
  inv_mem' := fun {g} hg => by
    have hi : g⁻¹ ∈ flagM ε W := (leviSub ε W).inv_mem hg.1
    refine ⟨hi, fun i => ?_⟩
    have := detOn_mul (fun y hy => (hg.1 i y hy).1) (fun y hy => (hi i y hy).1)
    rwa [uMat_mul_inv, detOn_one, hg.2, one_mul, eq_comm] at this
def IsSplit (W : Flag n a) (x : Fin a → ℝ) (t : UJ ε) : Prop :=
  t ∈ flagM ε W ∧ (∀ i : Fin a, ∀ y ∈ W i.succ, uMat t *ᵥ y - (Real.exp (x i) : ℂ) • y ∈ W i.castSucc) ∧
    ∀ y : Fin n → ℂ, (∀ z ∈ W (Fin.last a), star z ⬝ᵥ (Jm ε *ᵥ y) = 0) → uMat t *ᵥ y - y ∈ W (Fin.last a)
def pairing (j : Fin a → ℕ) (s : Fin a → ℂ) (x : Fin a → ℝ) : ℂ := ∑ i, (j i : ℂ) * s i * x i
def rho (n : ℕ) (j : Fin a → ℕ) (i : Fin a) : ℂ := (n : ℂ) - 2 * ∑ l ∈ Iio i, (j l : ℂ) - j i
def InChamber (x : Fin a → ℝ) : Prop := StrictAnti x ∧ ∀ i, 0 < x i
variable {ε}
def mats (S : Subgroup (UJ ε)) : Set (Matrix (Fin n) (Fin n) ℂ) := (fun g : UJ ε => uMat g) '' S
section Induced
variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def indFun (S : Subgroup (UJ ε)) (j : Fin a → ℕ) (W : Flag n a) (σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V))
    (s : Fin a → ℂ) : Submodule ℂ (UJ ε → V) where
  carrier := {f | ContinuousOn f S ∧ (∀ g ∉ S, f g = 0) ∧
    ∀ u ∈ flagN ε W, ∀ m ∈ leviOne ε W, ∀ x t, IsSplit ε W x t → u ∈ S → m ∈ S → t ∈ S → ∀ g ∈ S,
      f (u * m * t * g) = Complex.exp (pairing j (s + rho n j) x) • σ (uMat m) (f g)}
  zero_mem' := ⟨continuousOn_const, fun _ _ => rfl, by simp⟩
  add_mem' := fun {f f'} h h' => ⟨h.1.add h'.1, fun g hg => by simp [h.2.1 g hg, h'.2.1 g hg],
    fun u hu m hm x t ht h1 h2 h3 g hg => by
      simp [h.2.2 u hu m hm x t ht h1 h2 h3 g hg, h'.2.2 u hu m hm x t ht h1 h2 h3 g hg]⟩
  smul_mem' := fun c f h => ⟨h.1.const_smul c, fun g hg => by simp [h.2.1 g hg],
    fun u hu m hm x t ht h1 h2 h3 g hg => by
      simp [h.2.2 u hu m hm x t ht h1 h2 h3 g hg, smul_comm c]⟩
theorem indFun_mul_right {S : Subgroup (UJ ε)} {j : Fin a → ℕ} {W : Flag n a}
    {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)} {s : Fin a → ℂ} {f : UJ ε → V} (h : f ∈ indFun S j W σ s) {y : UJ ε}
    (hy : y ∈ S) : (fun g => f (g * y)) ∈ indFun S j W σ s :=
  ⟨h.1.comp (continuous_mul_const y).continuousOn fun _ hg => S.mul_mem hg hy,
    fun _ hg => h.2.1 _ fun e => hg ((S.mul_mem_cancel_right hy).1 e),
    fun u hu m hm x t ht h1 h2 h3 g hg => by
      simpa only [mul_assoc] using h.2.2 u hu m hm x t ht h1 h2 h3 _ (S.mul_mem hg hy)⟩
def IsKFinFun (f : UJ ε → V) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ {φ : UJ ε → V | ∃ k ∈ KG ε, φ = fun g => f (g * k)})
structure IsIndModel (S C : Subgroup (UJ ε)) (μ : Measure C) (F : Submodule ℂ (UJ ε → V))
    (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (ι : F →ₗ[ℂ] H) : Prop where

  dense : DenseRange ι

  norm_sq : ∀ f : F, ‖ι f‖ ^ 2 = ∫ k : C, ‖f.1 k‖ ^ 2 ∂μ

  transl : ∀ y ∈ S, ∀ f f' : F, (∀ g, f'.1 g = f.1 (g * y)) → ρ (uMat y) (ι f) = ι f'
def IsIrrTempered (M : Subgroup (UJ ε)) (σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)) : Prop :=
  Nontrivial V ∧ IsIrredOn (mats M) σ ∧ ∃ (h : IsURepOn (mats M) σ) (μ : Measure M), μ.IsHaarMeasure ∧
    GlobalTheory.Orb.IsTempered μ (GlobalTheory.Orb.repVia h ((GlobalTheory.Orb.ujMat ε).comp M.subtype) fun g => ⟨g, g.2, rfl⟩)
def IsKFinIn (M : Subgroup (UJ ε)) (σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)) (v : V) : Prop :=
  ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧ ∀ k ∈ KG ε ⊓ M, ∀ w ∈ U, σ (uMat k) w ∈ U
end Induced
section Admissible
variable (ε) {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']
def IsAdmRep (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π ∧ (∀ v, ContinuousOn (fun g => π g v) (UJset ε)) ∧
    (∀ k ∈ Kset ε, ∀ v, ‖π k v‖ = ‖v‖) ∧ IsAdmissibleSub ε π ⊤
def IsIrrAdm (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  Nontrivial H ∧ IsAdmRep ε π ∧ IsIrredOn (UJset ε) π
def groupRep {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π) :
    UJ ε →* (H →L[ℂ] H) where
  toFun g := π (uMat g)
  map_one' := h.1
  map_mul' g g' := h.2 _ g.2 _ g'.2
def IsFactor (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (Z Y : Submodule ℂ H)
    (π : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) : Prop :=
  IsGKSub ε ρ Z ∧ IsGKSub ε ρ Y ∧ Z ≤ Y ∧ ∃ T : H →ₗ[ℂ] H', Y.map T = kFinVec ε π ∧ (∀ w ∈ Y, T w = 0 ↔ w ∈ Z) ∧
    (∀ k ∈ Kset ε, ∀ w ∈ Y, T (ρ k w) = π k (T w)) ∧ ∀ X ∈ lieSet ε, ∀ w ∈ Y, T (dRep ρ X w) = dRep π X (T w)
def mult (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (π : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : ∃ Z Y : Fin r → Submodule ℂ H, (∀ i, IsFactor ε ρ (Z i) (Y i) π) ∧ ∀ i l, i < l → Y i ≤ Z l),
    (r : ℕ∞)
def HasFiniteLength (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∃ l : ℕ, ∀ (r : ℕ) (Y : Fin (r + 1) → Submodule ℂ H), (∀ i, IsGKSub ε ρ (Y i)) → StrictMono Y → r ≤ l
end Admissible
section Opposite
variable {j : Fin a → ℕ} {W : Flag n a}
theorem isIsoFlag_opp (hW : IsIsoFlag ε j W) : IsIsoFlag ε j (opp ε W) := by
  have hr : ∀ i, Module.finrank ℂ (opp ε W i) = Module.finrank ℂ (W i) := fun i =>
    GlobalTheory.RealIwasawa.finrank_map_toLin _ _ (Jm_mul_self ε) _
  refine ⟨by rw [opp, hW.1, Submodule.map_bot], fun _ _ h => Submodule.map_mono (hW.2.1 h),
    fun i => by rw [hr, hr, hW.2.2.1], ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Jm_mul_self, one_mulVec, star_mulVec, Jm_conjTranspose,
    ← dotProduct_mulVec]
  exact hW.2.2.2 x hx y hy
end Opposite
section Structure
variable {j : Fin a → ℕ} {W : Flag n a}
variable (ε) in

theorem KG_eq : (KG ε : Set (UJ ε)) = maxK ε := by
  ext g
  refine ⟨fun h => Matrix.mem_unitaryGroup_iff'.1 h.1, fun h => ⟨Matrix.mem_unitaryGroup_iff'.2 h, ?_⟩⟩
  have hg : (uMat g)ᴴ * Jm ε * uMat g = Jm ε := g.2
  change uMat g * Jm ε = Jm ε * uMat g
  conv_lhs => rw [← hg, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h, one_mul]
theorem detOn_step {g : Matrix (Fin n) (Fin n) ℂ} {U U' : Submodule ℂ (Fin n → ℂ)} (hle : U ≤ U') {d : ℕ}
    (hd : Module.finrank ℂ U' = Module.finrank ℂ U + d) (hU : ∀ y ∈ U, g *ᵥ y ∈ U) {c : ℂ}
    (hc : ∀ y ∈ U', g *ᵥ y - c • y ∈ U) : detOn g U' = detOn g U * ‖c‖ ^ d := by
  have hU1 : ∀ y ∈ U, Matrix.toLin' g y ∈ U := hU
  have hU' : ∀ y ∈ U', Matrix.toLin' g y ∈ U' := fun y hy => by
    simpa using U'.add_mem (hle (hc y hy)) (U'.smul_mem c hy)
  set e := (Matrix.toLin' g).restrict hU'
  have he : U.submoduleOf U' ≤ (U.submoduleOf U').comap e := fun y hy => hU _ hy
  have h1 : e.restrict he = (Submodule.submoduleOfEquivOfLe hle).symm.toLinearMap ∘ₗ
      (Matrix.toLin' g).restrict hU1 ∘ₗ (Submodule.submoduleOfEquivOfLe hle).symm.symm.toLinearMap := by
    ext y : 3; rfl
  have h2 : (U.submoduleOf U').mapQ (U.submoduleOf U') e he = c • LinearMap.id := by
    ext y : 2
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact hc _ y.2
  have h3 : Module.finrank ℂ (U' ⧸ U.submoduleOf U') = d := by
    have := Submodule.finrank_quotient_add_finrank (U.submoduleOf U')
    rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at this
    omega
  rw [detOn, detOn, dif_pos hU1, dif_pos hU', LinearMap.det_eq_det_mul_det _ e he, h1, h2, LinearMap.det_conj,
    LinearMap.det_smul, h3]
  simp
theorem detOn_bot (g : Matrix (Fin n) (Fin n) ℂ) : detOn g ⊥ = 1 := by
  rw [detOn, dif_pos (by simp), LinearMap.det_eq_one_of_subsingleton]; simp
theorem detOn_pos {g : UJ ε} {U : Submodule ℂ (Fin n → ℂ)} (h : ∀ y ∈ U, uMat g *ᵥ y ∈ U) :
    0 < detOn (uMat g) U := by
  have := detOn_mul (inv_keeps (uMat_inv_mul g) U h) h
  rw [uMat_inv_mul, detOn_one] at this
  refine lt_of_le_of_ne (by unfold detOn; split_ifs <;> positivity) fun e => ?_
  rw [← e, mul_zero] at this
  exact one_ne_zero this
theorem IsSplit.detOn_succ (hW : IsIsoFlag ε j W) {x : Fin a → ℝ} {t : UJ ε} (ht : IsSplit ε W x t) (i : Fin a) :
    detOn (uMat t) (W i.succ) = detOn (uMat t) (W i.castSucc) * Real.exp (j i * x i) := by
  rw [detOn_step (hW.2.1 (Fin.castSucc_lt_succ (i := i)).le) (hW.2.2.1 i) (fun y hy => (ht.1 _ y hy).1) (ht.2.1 i),
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_nat_mul]
theorem detOn_flagN (hW : IsIsoFlag ε j W) {u : UJ ε} (hu : u ∈ flagN ε W) (i : Fin (a + 1)) :
    detOn (uMat u) (W i) = 1 := by
  induction i using Fin.induction with
  | zero => rw [hW.1, detOn_bot]
  | succ i ih =>
    rw [detOn_step (c := 1) (hW.2.1 (Fin.castSucc_lt_succ (i := i)).le) (hW.2.2.1 i)
      ((UnipRad.flagN_subgroup_closed_keeps n ε a j W hW).2.2 u hu _) (by simpa using hu.1 i), ih]
    simp
theorem isSplit_one : IsSplit ε W 0 1 :=
  ⟨(leviSub ε W).one_mem, fun i y _ => by simp [uMat_one], fun y _ => by simp [uMat_one]⟩
theorem IsSplit.mul {x x' : Fin a → ℝ} {t t' : UJ ε} (h : IsSplit ε W x t) (h' : IsSplit ε W x' t') :
    IsSplit ε W (x + x') (t * t') := by
  refine ⟨(leviSub ε W).mul_mem h.1 h'.1, fun i y hy => ?_, fun y hy => ?_⟩
  · convert (W _).add_mem (h.1 _ _ (h'.2.1 i y hy)).1 ((W _).smul_mem (Real.exp (x' i) : ℂ) (h.2.1 i y hy)) using 1
    rw [uMat_mul, ← mulVec_mulVec, mulVec_sub, mulVec_smul, Pi.add_apply, Real.exp_add]
    push_cast
    module
  · convert (W _).add_mem (h.1 _ _ (h'.2.2 y hy)).1 (h.2.2 y hy) using 1
    rw [uMat_mul, ← mulVec_mulVec, mulVec_sub]
    abel
theorem isSplit_of_tor (hW : IsIsoFlag ε j W) {l : Fin (a + 1)} {r : ℝ} {P : Matrix (Fin n) (Fin n) ℂ} (h0 : Pᴴ = P)
    (h1 : ∀ y, P *ᵥ y ∈ W l) (h2 : ∀ y ∈ W l, P *ᵥ y = y) {t : UJ ε}
    (ht : uMat t = GlobalTheory.IsoTorus.tor P (Jm ε * P * Jm ε) (Real.exp r) (Real.exp (-r))) :
    IsSplit ε W (fun i => if i.succ ≤ l then r else 0) t := by
  have hl : W l ≤ W (Fin.last a) := hW.2.1 (Fin.le_last l)
  set c : ℂ := (Real.exp r : ℂ) with hc
  have hH : (uMat t)ᴴ = uMat t := by
    simp [ht, GlobalTheory.IsoTorus.tor, h0, Jm_conjTranspose, hc, mul_assoc, -Complex.ofReal_exp]
  have key : ∀ y, (∀ z ∈ W (Fin.last a), star z ⬝ᵥ (Jm ε *ᵥ y) = 0) → uMat t *ᵥ y = y + (c - 1) • P *ᵥ y := by
    intro y hy
    have : (Jm ε * P * Jm ε) *ᵥ y = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, GlobalTheory.RealIwasawa.proj_mulVec_eq_zero h0 h1 fun z hz => hy z (hl hz),
        mulVec_zero]
    simp [ht, GlobalTheory.IsoTorus.tor, add_mulVec, smul_mulVec, this]
  have key' : ∀ i, ∀ y ∈ W i, uMat t *ᵥ y = y + (c - 1) • P *ᵥ y := fun i y hy =>
    key y fun z hz => hW.2.2.2 z hz y (hW.2.1 (Fin.le_last i) hy)
  have keep : ∀ i, ∀ y ∈ W i, uMat t *ᵥ y ∈ W i := fun i y hy => by
    rw [key' i y hy]
    refine (W i).add_mem hy ((W i).smul_mem _ ?_)
    rcases le_total i l with h | h
    · rwa [h2 y (hW.2.1 h hy)]
    · exact hW.2.1 h (h1 y)
  refine ⟨fun i y hy => ⟨keep i y hy, hH.symm ▸ keep i y hy⟩, fun i y hy => ?_, fun y hy => ?_⟩
  · rw [key' _ y hy]
    dsimp only
    split_ifs with h
    · rw [h2 y (hW.2.1 h hy), ← hc, show y + (c - 1) • y - c • y = 0 by module]
      exact zero_mem _
    · simpa using (W _).smul_mem (c - 1) (hW.2.1 (Fin.le_castSucc_iff.2 (not_le.1 h)) (h1 y))
  · simpa [key y hy] using (W _).smul_mem (c - 1) (hl (h1 y))
theorem exists_isSplit_step (hW : IsIsoFlag ε j W) (l : Fin (a + 1)) (r : ℝ) :
    ∃ t, IsSplit ε W (fun i => if i.succ ≤ l then r else 0) t ∧
      IsSplit ε (opp ε W) (-fun i => if i.succ ≤ l then r else 0) t := by
  obtain ⟨P, h0, h1, h2⟩ := GlobalTheory.RealIwasawa.exists_proj (W l)
  have hJ := Jm_mul_self ε
  have hl : W l ≤ W (Fin.last a) := hW.2.1 (Fin.le_last l)
  have hPP : P * P = P := Matrix.ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, h2 _ (h1 y)]
  have hi : P * Jm ε * P = 0 := GlobalTheory.RealIwasawa.proj_iso hW h0 fun y => hl (h1 y)
  set Q := Jm ε * P * Jm ε with hQ
  have hQQ : Q * Q = Q := by
    simp only [hQ, mul_assoc]; rw [← mul_assoc (Jm ε) (Jm ε), hJ, one_mul, ← mul_assoc P P, hPP]
  have hPQ : P * Q = 0 := by rw [hQ, ← mul_assoc, ← mul_assoc, hi, zero_mul]
  have hQP : Q * P = 0 := by rw [hQ, mul_assoc, mul_assoc, ← mul_assoc P, hi, mul_zero]
  set c : ℂ := (Real.exp r : ℂ) with hc
  set d : ℂ := (Real.exp (-r) : ℂ) with hd
  have hH : (GlobalTheory.IsoTorus.tor P Q c d)ᴴ = GlobalTheory.IsoTorus.tor P Q c d := by
    simp [GlobalTheory.IsoTorus.tor, hQ, h0, Jm_conjTranspose, hc, hd, mul_assoc, -Complex.ofReal_exp]
  have hm : (GlobalTheory.IsoTorus.tor P Q c d)ᴴ * Jm ε * GlobalTheory.IsoTorus.tor P Q c d = Jm ε := by
    have e : GlobalTheory.IsoTorus.tor P Q c d * Jm ε = Jm ε * GlobalTheory.IsoTorus.tor P Q d c := by
      simp only [GlobalTheory.IsoTorus.tor, hQ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc,
        hJ, ← mul_assoc (Jm ε) (Jm ε)]
      abel
    rw [hH, e, mul_assoc, GlobalTheory.IsoTorus.tor_tor hPP hQQ hPQ hQP, hc, hd, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.exp_add, ← Real.exp_add]
    simp [GlobalTheory.IsoTorus.tor_one]
  obtain ⟨t, ht, -⟩ := GlobalTheory.RealIwasawa.exists_uMat _ hm
  refine ⟨t, isSplit_of_tor hW h0 h1 h2 ht, ?_⟩
  convert isSplit_of_tor (isIsoFlag_opp hW) (l := l) (r := -r) (P := Q) (t := t)
    (by simp [hQ, h0, Jm_conjTranspose, mul_assoc]) (fun y => ⟨_, h1 (Jm ε *ᵥ y), by simp [hQ, mul_assoc]⟩) ?_ ?_ using 1
  · funext i
    simp only [Pi.neg_apply]
    split_ifs <;> simp
  · rintro _ ⟨y, hy, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, hQ, mul_assoc, hJ, mul_one, ← mulVec_mulVec, h2 y hy]
  · rw [ht, GlobalTheory.IsoTorus.tor_symm, neg_neg, hQ]
    simp only [← mul_assoc, hJ, one_mul]
    rw [mul_assoc P, hJ, mul_one]
theorem exists_isSplit (hW : IsIsoFlag ε j W) (x : Fin a → ℝ) :
    ∃ t, IsSplit ε W x t ∧ IsSplit ε (opp ε W) (-x) t := by
  let B : AddSubmonoid (Fin a → ℝ) :=
    { carrier := {x | ∃ t, IsSplit ε W x t ∧ IsSplit ε (opp ε W) (-x) t}
      zero_mem' := ⟨1, isSplit_one, by simpa only [neg_zero] using isSplit_one⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.1.mul h'.1, neg_add (α := Fin a → ℝ) _ _ ▸ h.2.mul h'.2⟩ }
  rw [← Finset.univ_sum_single x]
  refine B.sum_mem fun i _ => ?_
  convert B.add_mem (exists_isSplit_step hW i.succ (x i)) (exists_isSplit_step hW i.castSucc (-x i)) using 1
  funext l
  rcases lt_trichotomy l i with h | rfl | h
  · simp [h.ne, h.le, Fin.succ_le_castSucc_iff, h]
  · simp
  · simp [h.ne', h.not_ge, Fin.succ_le_castSucc_iff, h.le.not_gt]
theorem existsUnique_isSplit (hW : IsIsoFlag ε j W) (x : Fin a → ℝ) : ∃! t, IsSplit ε W x t := by
  have ex : ∀ x : Fin a → ℝ, ∃ t, IsSplit ε W x t := fun x => (exists_isSplit hW x).imp fun _ h => h.1
  obtain ⟨t, ht⟩ := ex x
  obtain ⟨t₀, h₀⟩ := ex (-x)
  have one : ∀ t', IsSplit ε W x t' → t' * t₀ = 1 := fun t' h => by
    have h1 := h.mul h₀
    rw [add_neg_cancel] at h1
    exact GlobalTheory.RealIwasawa.eq_one_of_mul_mem_compact hW _ ⟨fun i y hy => by simpa using h1.2.1 i y hy, h1.2.2⟩ _
      ((leviSub ε W).inv_mem h1.1) (by rw [mul_inv_cancel]; exact (compactSub ε).one_mem)
  exact ⟨t, ht, fun t' h => mul_right_cancel ((one t' h).trans (one t ht).symm)⟩
theorem IsSplit.opp (hW : IsIsoFlag ε j W) {x : Fin a → ℝ} {t : UJ ε} (ht : IsSplit ε W x t) :
    IsSplit ε (opp ε W) (-x) t := by
  obtain ⟨t', h1, h2⟩ := exists_isSplit hW x
  rwa [(existsUnique_isSplit hW x).unique ht h1]
theorem exists_leviOne_mul (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) {l : UJ ε} (hl : l ∈ flagM ε W) :
    ∃ m ∈ leviOne ε W, ∃ x t, IsSplit ε W x t ∧ l = m * t := by
  have hp : ∀ i, 0 < detOn (uMat l) (W i) := fun i => detOn_pos fun y hy => (hl i y hy).1
  obtain ⟨t, ht, -⟩ := existsUnique_isSplit hW fun i =>
    Real.log (detOn (uMat l) (W i.succ) / detOn (uMat l) (W i.castSucc)) / j i
  have he : ∀ i, detOn (uMat t) (W i) = detOn (uMat l) (W i) := fun i => by
    induction i using Fin.induction with
    | zero => rw [hW.1, detOn_bot, detOn_bot]
    | succ i ih =>
      have : (j i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hj i; omega)
      rw [ht.detOn_succ hW, ih, mul_div_cancel₀ _ this, Real.exp_log (div_pos (hp _) (hp _)),
        mul_div_cancel₀ _ (hp _).ne']
  have hm : l * t⁻¹ ∈ flagM ε W := (leviSub ε W).mul_mem hl ((leviSub ε W).inv_mem ht.1)
  refine ⟨l * t⁻¹, ⟨hm, fun i => ?_⟩, _, t, ht, by group⟩
  have := detOn_mul (fun y hy => (hm i y hy).1) (fun y hy => (ht.1 i y hy).1)
  rw [← uMat_mul, inv_mul_cancel_right, he] at this
  exact (mul_eq_right₀ (hp i).ne').1 this.symm
theorem exists_gram (U : Submodule ℂ (Fin n → ℂ)) : ∃ w : UJ ε → ℝ, Continuous w ∧ w 1 = 1 ∧
    (∀ g, ∀ k ∈ KG ε, w (g * k) = w g) ∧
    ∀ p, (∀ y ∈ U, uMat p *ᵥ y ∈ U) → ∀ g, w (p * g) * detOn (uMat p) U ^ 2 = w g := by
  obtain ⟨r, C, h1, h2⟩ := GlobalTheory.IsoTorus.exists_frame U
  have hc : Continuous fun g : UJ ε => uMat g⁻¹ * C := (continuous_uMat.comp continuous_inv).matrix_mul continuous_const
  refine ⟨fun g => ‖((uMat g⁻¹ * C)ᴴ * (uMat g⁻¹ * C)).det‖, (hc.matrix_conjTranspose.matrix_mul hc).matrix_det.norm,
    by simp [uMat_one, h1], fun g k hk => ?_, fun p hp g => ?_⟩
  · have : (uMat k⁻¹)ᴴ * uMat k⁻¹ = 1 := Matrix.mem_unitaryGroup_iff'.1 ((KG ε).inv_mem hk).1
    simp only [_root_.mul_inv_rev, uMat_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (uMat k⁻¹)ᴴ, this, Matrix.one_mul]
  · have hC : ∀ y, y ∈ U ↔ ∃ v, y = C *ᵥ v := fun y => ⟨fun hy => ⟨Cᴴ *ᵥ y, by rw [mulVec_mulVec, (h2 y).1 hy]⟩,
      fun ⟨v, hv⟩ => by rw [h2, hv, mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]⟩
    have e : uMat p * C = C * (Cᴴ * uMat p * C) := Matrix.ext_iff_mulVec.2 fun v => by
      have := (h2 _).1 (hp _ ((hC _).2 ⟨v, rfl⟩))
      simp only [← mulVec_mulVec] at this ⊢
      exact this.symm
    have e' : uMat g⁻¹ * C = uMat (p * g)⁻¹ * C * (Cᴴ * uMat p * C) := by
      rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← uMat_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    simp only
    rw [GlobalTheory.LeviIso.Size.detOn_of_frame _ C _ U h1 hC e, e']
    generalize uMat (p * g)⁻¹ * C = B
    generalize Cᴴ * uMat p * C = X
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, det_mul, det_mul, det_conjTranspose, norm_mul,
      norm_mul, norm_star]
    ring
theorem exists_height (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) : ∃ h : UJ ε → Fin a → ℝ, Continuous h ∧ h 1 = 0 ∧
    (∀ g, ∀ k ∈ KG ε, h (g * k) = h g) ∧
    ∀ u ∈ flagN ε W, ∀ m ∈ leviOne ε W, ∀ x t, IsSplit ε W x t → ∀ g, h (u * m * t * g) = x + h g := by
  choose w hc h1 hK hP using fun i => exists_gram (ε := ε) (W i)
  have hpos : ∀ i g, w i g ≠ 0 := fun i g e => by
    obtain ⟨k, hk, hp⟩ := GlobalTheory.RealIwasawa.exists_stab_mul_compact hW g
    have := hP i _ (hp i) 1
    rw [mul_one, hK i g _ ((KG ε).inv_mem ((KG_eq ε).symm ▸ hk :)), e, h1, zero_mul] at this
    exact zero_ne_one this
  refine ⟨fun g i => (Real.log (w i.castSucc g) - Real.log (w i.succ g)) / (2 * j i), continuous_pi fun i =>
    (((hc _).log (hpos _)).sub ((hc _).log (hpos _))).div_const _, by funext i; simp [h1],
    fun g k hk => by simp only [hK _ g k hk], fun u hu m hm x t ht g => funext fun i => ?_⟩
  have hu' := (UnipRad.flagN_subgroup_closed_keeps n ε a j W hW).2.2 u hu
  have e : ∀ l, Real.log (w l (u * m * t * g)) = Real.log (w l g) - 2 * Real.log (detOn (uMat t) (W l)) := fun l => by
    have a1 := hP l u (hu' l) (m * (t * g))
    have a2 := hP l m (fun y hy => (hm.1 l y hy).1) (t * g)
    have a3 := hP l t (fun y hy => (ht.1 l y hy).1) g
    rw [detOn_flagN hW hu, one_pow, mul_one] at a1
    rw [hm.2, one_pow, mul_one] at a2
    rw [mul_assoc, mul_assoc, a1, a2, ← a3, Real.log_mul (hpos _ _)
      (pow_ne_zero _ (detOn_pos fun y hy => (ht.1 l y hy).1).ne'), Real.log_pow]
    push_cast; ring
  have : (j i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hj i; omega)
  simp only [e, Pi.add_apply]
  rw [ht.detOn_succ hW, Real.log_mul (detOn_pos fun y hy => (ht.1 _ y hy).1).ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring
end Structure
section Model
variable {j : Fin a → ℕ} {W : Flag n a}
variable (ε W) in

def parab : Subgroup (UJ ε) where
  carrier := {g | ∀ i, ∀ y ∈ W i, uMat g *ᵥ y ∈ W i}
  one_mem' := fun i y hy => by simpa [uMat_one] using hy
  mul_mem' := fun {g h} hg hh i y hy => by rw [uMat_mul, ← mulVec_mulVec]; exact hg i _ (hh i y hy)
  inv_mem' := fun {g} hg i => inv_keeps (uMat_inv_mul g) _ (hg i)
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)}
theorem isClosed_leviOne (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) : IsClosed (leviOne ε W : Set (UJ ε)) := by
  obtain ⟨h, hc, h1, -, hh⟩ := exists_height hW hj
  have h0 : (1 : UJ ε) ∈ flagN ε W := ⟨fun i y _ => by simp [uMat_one], fun y _ => by simp [uMat_one]⟩
  convert (isClosed_flagM W).inter (isClosed_eq hc (continuous_const (y := 0))) using 1
  ext l
  refine ⟨fun hl => ⟨hl.1, by simpa [h1] using hh 1 h0 l hl 0 1 isSplit_one 1⟩, fun hl => ?_⟩
  obtain ⟨m, hm, x, t, ht, rfl⟩ := exists_leviOne_mul hW hj hl.1
  have := hh 1 h0 m hm x t ht 1
  rw [one_mul, mul_one, h1, add_zero, show h (m * t) = 0 from hl.2] at this
  rw [(existsUnique_isSplit hW x).unique ht (this ▸ isSplit_one), mul_one]
  exact hm
end Model
section Models
variable {V H H' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {S C : Subgroup (UJ ε)} {μ : Measure C}
  {F : Submodule ℂ (UJ ε → V)} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : F →ₗ[ℂ] H}
  {ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {ι' : F →ₗ[ℂ] H'}
omit [InnerProductSpace ℂ V] in
theorem mats_top : mats (⊤ : Subgroup (UJ ε)) = UJset ε := by
  ext g
  exact ⟨fun ⟨y, _, h⟩ => h ▸ y.2, fun h => let ⟨y, hy, _⟩ := GlobalTheory.RealIwasawa.exists_uMat g h; ⟨y, trivial, hy⟩⟩
theorem IsIndModel.isCRepOn (h : IsIndModel S C μ F ρ ι) (hR : ∀ f ∈ F, ∀ y ∈ S, (fun g => f (g * y)) ∈ F) :
    Formalism.QuantumDeterminants.IsCRepOn (mats S) ρ := by
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ?_⟩
  · exact h.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => h.transl 1 S.one_mem f f (by simp)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    refine ContinuousLinearMap.ext fun v => h.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [ContinuousLinearMap.comp_apply, h.transl z hz f ⟨_, hR _ f.2 z hz⟩ fun _ => rfl,
      h.transl y hy _ ⟨_, hR _ f.2 _ (S.mul_mem hy hz)⟩ fun _ => by simp [mul_assoc]]
    exact h.transl _ (S.mul_mem hy hz) _ _ fun _ => rfl
theorem isIrrTempered_one {M : Subgroup (UJ ε)} (hM : IsClosed (M : Set (UJ ε))) (hK : M ≤ KG ε) :
    IsIrrTempered M fun _ => (1 : ℂ →L[ℂ] ℂ) := by
  haveI : CompactSpace M := isCompact_iff_compactSpace.1
    ((isCompact_iff_compactSpace.2 (instCompactKG n ε)).of_isClosed_subset hM hK)
  have h : IsURepOn (mats M) fun _ => (1 : ℂ →L[ℂ] ℂ) := ⟨⟨rfl, fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl,
    fun _ => continuousOn_const⟩
  exact ⟨inferInstance, fun S _ _ => eq_bot_or_eq_top S, h, Measure.haar, inferInstance,
    GlobalTheory.Orb.isTempered_of_finite ⟨fun _ _ => rfl, fun _ => continuous_const⟩⟩
end Models
variable (ε) in

structure Datum where

  a : ℕ

  j : Fin a → ℕ

  W : Flag n a

  flag : IsIsoFlag ε j W

  pos : ∀ i, 1 ≤ j i

  V : Type
  [nacg : NormedAddCommGroup V]
  [ips : InnerProductSpace ℂ V]
  [cs : CompleteSpace V]

  σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)

  temp : IsIrrTempered (leviOne ε W) σ

  s : Fin a → ℂ
attribute [instance] Datum.nacg Datum.ips Datum.cs
variable (ε) in

def IsMinimalFlag {b : ℕ} (W₀ : Flag n b) : Prop :=
  IsIsoFlag ε (fun _ => 1) W₀ ∧ ∀ (b' : ℕ) (W' : Flag n b'), IsIsoFlag ε (fun _ => 1) W' → b' ≤ b
namespace Datum
variable (D : Datum ε)
abbrev M : Subgroup (UJ ε) := leviOne ε D.W
abbrev fns : Submodule ℂ (UJ ε → D.V) := indFun ⊤ D.j D.W D.σ D.s
abbrev dualFns : Submodule ℂ (UJ ε → D.V) := indFun ⊤ D.j D.W D.σ (-star D.s)
abbrev oppFns : Submodule ℂ (UJ ε → D.V) := indFun ⊤ D.j (opp ε D.W) D.σ (-D.s)
abbrev Nbar : Set (UJ ε) := flagN ε (opp ε D.W)
def Positive : Prop := InChamber fun i => (D.s i).re
def IsStandard {b : ℕ} (W₀ : Flag n b) : Prop := (∀ i, D.W i ∈ Set.range W₀) ∧ D.Positive
def Equiv (D' : Datum ε) : Prop :=
  ∃ e : D.a = D'.a, (∀ i, D.W i = D'.W (Fin.cast (congrArg (· + 1) e) i)) ∧ (∀ i, D.s i = D'.s (Fin.cast e i)) ∧
    ∃ U : D.V ≃ₗᵢ[ℂ] D'.V, ∀ m ∈ D.M, ∀ v, U (D.σ (uMat m) v) = D'.σ (uMat m) (U v)
def IsIntegral (ν : Measure (UJ ε)) (f h : UJ ε → D.V) : Prop :=
  ∀ x v, IsKFinIn D.M D.σ v → Integrable (fun u => ⟪v, f (u * x)⟫_ℂ) ν ∧ ⟪v, h x⟫_ℂ = ∫ u, ⟪v, f (u * x)⟫_ℂ ∂ν
end Datum
variable (ε) in

structure IndModule extends Datum ε where

  H : Type
  [hacg : NormedAddCommGroup H]
  [hips : InnerProductSpace ℂ H]
  [hcs : CompleteSpace H]

  ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)

  ι : toDatum.fns →ₗ[ℂ] H

  model : IsIndModel ⊤ (KG ε) (muK ε) toDatum.fns ρ ι
attribute [instance] IndModule.hacg IndModule.hips IndModule.hcs
theorem IndModule.isCRepOn (I : IndModule ε) : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) I.ρ :=
  mats_top ▸ I.model.isCRepOn fun _ hf _ hy => indFun_mul_right hf hy
def IndModule.rep (I : IndModule ε) : UJ ε →* (I.H →L[ℂ] I.H) := groupRep ε I.isCRepOn
def IndModule.intKer (I : IndModule ε) (ν : Measure (UJ ε)) : Set I.H :=
  {w | ∃ f : I.fns, IsKFinFun f.1 ∧ I.ι f = w ∧ I.IsIntegral ν f.1 0}
section Characters
variable (ε)
end Characters
section RankOne
open GlobalTheory.FlagMeas.Model
theorem levi_borel_le_compact : leviOne e2 W2 ≤ KG e2 := by
  intro m hm
  have hv : (![1, 1] : Fin 2 → ℂ) ∈ W2 1 := Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hm.1 1 _ hv).1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hm.1 1 _ hv).2
  have h1 := detOn_step (g := uMat m) (c := c) (isIsotropicFlag_unitary_one_one.2.1 (Fin.zero_le 1)) (isIsotropicFlag_unitary_one_one.2.2.1 0)
    (fun y hy => (hm.1 0 y hy).1) fun y hy => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [mulVec_smul, ← hc, smul_comm, sub_self]; exact zero_mem _
  rw [hm.2, hm.2] at h1
  have h2 : c * starRingEnd ℂ c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖c‖ = 1 by simpa using h1.symm]; simp
  have hJ : (uMat m)ᴴ * Jm e2 * uMat m = Jm e2 := m.2
  rw [← SetLike.mem_coe, KG_eq]
  change (uMat m)ᴴ * uMat m = 1
  generalize uMat m = g at *
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have d0 := congrArg (starRingEnd ℂ) (congrFun hd 0)
  have d1 := congrArg (starRingEnd ℂ) (congrFun hd 1)
  have j0 := congrFun (congrFun hJ 0) 0
  have j1 := congrFun (congrFun hJ 0) 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Jm, e2, diagonal] at c0 c1 d0 d1 j0 j1
  have e1 : g 1 0 = g 0 1 := by linear_combination (c0 - c1 - d0 + d1) / 2
  have e2 : g 1 1 = g 0 0 := by linear_combination c0 - c1 - e1
  rw [e1] at j0 j1
  rw [e2] at j1
  rw [c0, map_add] at h2
  have e3 : starRingEnd ℂ (g 0 1) * c = 0 := by rw [c0]; linear_combination (h2 - j0 - j1) / 2
  have e4 : g 0 1 = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · simpa using h
    · rw [← c0, h] at h2; simp at h2
  ext i l
  fin_cases i <;> fin_cases l <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two]
def sphericalDatum (s : ℂ) : Datum e2 where
  a := 1
  j := ![1]
  W := W2
  flag := isIsotropicFlag_unitary_one_one
  pos := by simp
  V := ℂ
  σ := fun _ => 1
  temp := isIrrTempered_one (isClosed_leviOne isIsotropicFlag_unitary_one_one (by simp)) levi_borel_le_compact
  s := ![s]
end RankOne
end GlobalTheory.RealInd
end


