-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RestT.stTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:24.148298+00:00
-- url     : https://prove2.me/submissions/96b89fcf-e24a-4dec-8e8f-4e49f1e56048

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrreducibleSmoothAdmissibleStatement
import Definitions.hex_f2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyExistsDoubleCosetAntiInvolutionUnitaryStatement
import Definitions.hex_2e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandPairSphericalVectorUniqueStatement
import Definitions.hex_27.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpen
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_8f.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensor
import Theorems.hex_9d.hex_52.Thm_GlobalTheory_CompanionTheory_RestT_exists_good
import Theorems.hex_e4.hex_3f.Thm_GlobalTheory_CompanionTheory_RestT_commute_embPl
import Theorems.hex_e1.hex_84.Thm_GlobalTheory_CompanionTheory_RestT_exists_levelOff_fixed
import Theorems.hex_b4.hex_dc.Thm_GlobalTheory_CompanionTheory_RestT_eventually_line
import Theorems.hex_2e.hex_ff.Thm_GlobalTheory_CompanionTheory_RestT_exists_finset_projPl_mem
import Theorems.hex_bb.hex_87.Thm_GlobalTheory_CompanionTheory_RestT_projPl_eq_one_of_mem_levelOff
import Theorems.hex_90.hex_b4.Thm_GlobalTheory_CompanionTheory_RestT_embPl_mem_levelOff
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_AdelicU_mem_levelOff
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_d0.hex_3b.Thm_GlobalTheory_AutMult_continuous_embPl
import Theorems.hex_fa.hex_bc.Thm_GlobalTheory_AutMult_projPl_embPl_ne
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6e.hex_e0.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_adjoint_eq
import Theorems.hex_ae.hex_85.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_commute
import Theorems.hex_a1.hex_fa.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_exists_ne_zero
import Theorems.hex_53.hex_15.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_mul
import Theorems.hex_2b.hex_82.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_rep_mul
import Theorems.hex_78.hex_8d.Thm_GlobalTheory_CompanionTheory_RestT_exists_fixed_of_finset
import Theorems.hex_92.hex_90.Thm_GlobalTheory_CompanionTheory_RestT_exists_isRestrTensor
import Theorems.hex_13.hex_5c.Thm_GlobalTheory_CompanionTheory_RestT_pr_empty
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_3a.hex_e9.Thm_GlobalTheory_GelfandTrick_InDoubleCoset_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_3e.hex_0c.Thm_GlobalTheory_PlaceGen_levelOff_anti
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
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
attribute [local simp] GlobalTheory.CompanionTheory.RestT.pr_empty
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult CompanionTheory.Rg.Fl
open GlobalTheory.PRep (IsAdmissible fixed)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
namespace GlobalTheory.CompanionTheory.RestT
theorem _root_.solution : StTensor := by
  intro hOp hFix hAdm F E _ _ _ _ _ σ hc n J hJ H _ _ π hπ R hR
  classical
  haveI := hπ.complete
  haveI hL : Submodule.IsLattice E (stdLattice E n) := isLattice_stdLattice
  set L := stdLattice E n with hLdef
  let ρ : ∀ v, GPl σ J v →* (H →L[ℂ] H) := fun v => π.comp (embPl σ J v)
  have hρ : ∀ v, IsUnitaryRep (ρ v) := fun v => isUnitaryRep_comp hπ.unitary (continuous_embPl σ J v)
  have hA' := fun v => hOp (GPl σ J v) (R v).H H (R v).π (ρ v) (R v).isIrr (hρ v) (hR v)
  choose A hA0 using hA'
  have hA : ∀ v, IsOpFam (R v).π (ρ v) (A v) := hA0
  have hi : ∀ v, IsIsotypic (R v).π (ρ v) := hR
  have hcommπ : ∀ v g, projPl σ J v g = 1 → ∀ y ξ, Commute (π g) (A v y ξ) := fun v g h y ξ =>
    ((hA v).commute (hi v) (C := π g) (fun x => (commute_embPl h x).map π) y ξ).symm
  have hAA : ∀ u v, u ≠ v → ∀ y ξ y' ξ', Commute (A u y ξ) (A v y' ξ') := fun u v huv y ξ y' ξ' =>
    (hA u).commute (hi u) (C := A v y' ξ')
      (fun x => (hcommπ v (embPl σ J u x) (projPl_embPl_ne σ J huv.symm x) y' ξ').symm) y ξ
  obtain ⟨S, w₀, hw₀, hfix₀⟩ := exists_levelOff_fixed (σ := σ) (J := J) hFix L hπ
  have hbad := Filter.eventually_cofinite.1 (eventually_line hAdm hc hJ L)
  set S₁ := S ∪ hbad.toFinset with hS₁
  set s : Finset (Formalism.MainNotions.SchurIrreducible.Pl F) := Finset.univ.image Sum.inl ∪ S₁.image Sum.inr with hs
  have hinl : ∀ w, (Sum.inl w : Formalism.MainNotions.SchurIrreducible.Pl F) ∈ s := fun w =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hinr : ∀ v, v ∈ S₁ → (Sum.inr v : Formalism.MainNotions.SchurIrreducible.Pl F) ∈ s := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hmems : ∀ u ∈ s, ∀ v, u = .inr v → v ∈ S₁ := fun u hu v e => by
    subst e
    rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
      exact absurd hw (by simp)
    · obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h
      exact Sum.inr_injective e ▸ hv'
  have hoff : levelOff σ J L S₁ ≤ levelOff σ J L S := GlobalTheory.PlaceGen.levelOff_anti σ J L Finset.subset_union_left
  have hKlev : ∀ u, u ∉ s → ∀ k ∈ plK σ J L u, embPl σ J u k ∈ levelOff σ J L S₁ := fun u hu k hk => by
    rcases u with w | v
    · exact absurd (hinl w) hu
    · exact embPl_mem_levelOff (fun h => hu (hinr v h)) hk
  have hgood : ∀ u, ∃ ξ : (R u).H, u ∉ s → ‖ξ‖ = 1 ∧ (∀ k ∈ plK σ J L u, (R u).π k ξ = ξ) ∧
      ∀ h : H, (∀ k ∈ plK σ J L u, ρ u k h = h) → A u ξ ξ h = h := fun u => by
    by_cases hu : u ∈ s
    · exact ⟨0, fun h => absurd hu h⟩
    · rcases u with w | v
      · exact absurd (hinl w) hu
      · have hv : v ∉ hbad.toFinset := fun h => hu (hinr v (Finset.mem_union_right _ h))
        have hl : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
            (δ : GLoc σ J v →* (X →L[ℂ] X)), IsIrrUnitary δ → ∀ x : X, x ≠ 0 → (∀ k ∈ stabLoc σ J L v, δ k x = x) →
              ∀ y, (∀ k ∈ stabLoc σ J L v, δ k y = y) → ∃ c : ℂ, y = c • x := by
          by_contra hn
          exact hv (hbad.mem_toFinset.2 hn)
        obtain ⟨ξ, h1, h2, h3⟩ := exists_good (hA (.inr v)) (hi (.inr v)) (R (.inr v)).isIrr (hρ (.inr v))
          (plK σ J L (.inr v)) (hl _ _ (R (.inr v)).isIrr) hw₀
          (fun k hk => hfix₀ _ (hoff (hKlev _ hu k hk)))
        exact ⟨ξ, fun _ => ⟨h1, h2, h3⟩⟩
  choose ξg hξg using hgood
  let Inv : H → Prop := fun w => (∀ k ∈ levelOff σ J L S₁, π k w = w) ∧ ∀ u, u ∉ s → A u (ξg u) (ξg u) w = w
  have hproj : ∀ i (ξ : (R i).H), ‖ξ‖ = 1 → A i ξ ξ * A i ξ ξ = A i ξ ξ := fun i ξ h => by
    rw [(hA i).mul (hi i), inner_self_eq_norm_sq_to_K, h]
    simp
  obtain ⟨ξs, w₁, hw₁, hI, hξs⟩ := exists_fixed_of_finset (A := A) hAA
    (fun i w hw => (hA i).exists_ne_zero (hi i) (R i).isIrr (hρ i) hw) hproj Inv s
    (fun i his ξ w hw => ⟨fun k hk => by
        have hc1 := (hcommπ i k (projPl_eq_one_of_mem_levelOff hk (hmems i his)) ξ ξ).eq
        have := DFunLike.congr_fun hc1 w
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [this, hw.1 k hk],
      fun u hu => by
        have hne : u ≠ i := fun e => hu (e ▸ his)
        have := DFunLike.congr_fun (hAA u i hne (ξg u) (ξg u) ξ ξ).eq w
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [this, hw.2 u hu]⟩)
    (w₀ := w₀) ⟨fun k hk => hfix₀ k (hoff hk), fun u hu =>
      (hξg u hu).2.2 w₀ fun k hk => hfix₀ _ (hoff (hKlev u hu k hk))⟩ hw₀
  let ξ : ∀ u, (R u).H := fun u => if u ∈ s then ξs u else ξg u
  have hξ : ∀ u, ‖ξ u‖ = 1 := fun u => by
    by_cases hu : u ∈ s
    · simp only [ξ, if_pos hu]
      exact (hξs u hu).1
    · simp only [ξ, if_neg hu]
      exact (hξg u hu).1
  have hfixall : ∀ u, A u (ξ u) (ξ u) w₁ = w₁ := fun u => by
    by_cases hu : u ∈ s
    · simp only [ξ, if_pos hu]
      exact (hξs u hu).2
    · simp only [ξ, if_neg hu]
      exact hI.2 u hu
  have hn : (‖w₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw₁
  set w := (‖w₁‖ : ℂ)⁻¹ • w₁ with hwdef
  have hw1 : ‖w‖ = 1 := by simp [hwdef, norm_smul, hw₁]
  have hlev : ∀ k ∈ levelOff σ J L S₁, π k w = w := fun k hk => by
    rw [hwdef, map_smul, hI.1 k hk]
  let a : ∀ u, (R u).H → (H →L[ℂ] H) := fun u y => A u y (ξ u)
  have hac : ∀ i j, i ≠ j → ∀ y y', Commute (a i y) (a j y') := fun i j h y y' => hAA i j h _ _ _ _
  obtain ⟨B, hB⟩ := exists_isRestrTensor (a := a) (ξ := ξ) (w := w) (p := projPl σ J) (e := embPl σ J)
    (δ := fun v => (R v).π) (π := π) hac hπ.irred hξ hw1
    (fun i => by simp only [a, hwdef, map_smul, hfixall i])
    (fun i y y' => by
      simp only [a]
      rw [(hA i).adjoint_eq (hi i) (R i).isIrr (hρ i), (hA i).mul (hi i)])
    (fun i x => projPl_embPl_self σ J i x) (fun i j h x => projPl_embPl_ne σ J h.symm x)
    (fun v g h y => hcommπ v g h y _)
    (fun i x y => (hA i).rep_mul (hi i) x y (ξ i))
    (fun g => by
      obtain ⟨t, ht⟩ := exists_finset_projPl_mem (σ := σ) (J := J) L g
      refine ⟨s ∪ t, fun i hi' => ?_, fun s' hs' k hk1 hk2 => hlev k ?_⟩
      · have h1 : i ∉ s := fun h => hi' (Finset.mem_union_left _ h)
        have h2 : i ∉ t := fun h => hi' (Finset.mem_union_right _ h)
        simp only [ξ, if_neg h1]
        exact (hξg i h1).2.1 _ (ht i h2)
      · refine mem_levelOff.2 ⟨mem_finPts_iff_forall.2 fun w => hk1 _ (hs' (Finset.mem_union_left _ (hinl w))),
          fun v hv => hk1 _ (hs' (Finset.mem_union_left _ (hinr v hv))), fun v hv => ?_⟩
        by_cases h : (Sum.inr v : Formalism.MainNotions.SchurIrreducible.Pl F) ∈ s'
        · have : projPl σ J (.inr v) k = 1 := hk1 _ h
          change projPl σ J (.inr v) k ∈ stabLoc σ J L v
          rw [this]
          exact one_mem _
        · have h3 : (Sum.inr v : Formalism.MainNotions.SchurIrreducible.Pl F) ∉ t := fun h' => h (hs' (Finset.mem_union_right _ h'))
          change projPl σ J (.inr v) k ∈ stabLoc σ J L v
          rw [hk2 _ h]
          exact ht _ h3)
  exact ⟨ξ, B, hB⟩
end GlobalTheory.CompanionTheory.RestT
