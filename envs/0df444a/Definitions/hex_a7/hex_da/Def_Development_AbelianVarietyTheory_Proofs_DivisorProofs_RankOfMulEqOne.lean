-- Prove2me | Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:53:18.169478+00:00
-- url     : https://prove2.me/theorems/a7da8b78-744b-5aa4-af42-abcf1e926784
-- title:
--   Rank Of Mul Eq One
-- statement:
--   Definitions and structural lemmas for Rank Of Mul Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOfMulEqOne.lean

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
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
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
namespace GlobalTheory.WachPlace
abbrev Mx (R : Type) (a b : ℕ) : Type := Matrix (Fin a) (Fin b) R
section Series
def LatAt {n : ℕ} {O L : Type} [CommRing O] [Field L] (l : ℕ) [Fact l.Prime] [Algebra ℤ_[l] O]
    (P D : Mx O⟦X⟧ n n) (Th : Mx O n n) (h : ℕ) (u : ℤ_[l]ˣ) (U : Fin n → ℤ) (em : O →+* L)
    (jj : ℕ → O⟦X⟧ →+* L⟦X⟧) : Prop :=
  (∃ Q : Mx O⟦X⟧ n n, P.map (inc l O) * Q = (q l O ^ h) • (1 : Mx O⟦X⟧ n n)) ∧
  (∀ a b, (X - C (l : O)) ∣ D a b - C (Th a b)) ∧
  (∀ b ∈ Finset.Ioo 0 l, ∃ G H : (Mx L⟦X⟧ n n)ˣ,
    P.map (fun y => jj b (inc l O y)) =
      (G : Mx L⟦X⟧ n n) * Matrix.diagonal (fun a => (X : L⟦X⟧) ^ (U a).toNat) * (H : Mx L⟦X⟧ n n) ∧
    ((1 + (X : O⟦X⟧) • D).map (fun y => jj b (inc l O y))) *
        ((G : Mx L⟦X⟧ n n) * Matrix.diagonal (fun a => (X : L⟦X⟧) ^ (U a).toNat)).map
          (rescale (em (algebraMap ℤ_[l] O (u : ℤ_[l])))) =
      (G : Mx L⟦X⟧ n n) * Matrix.diagonal (fun a => (X : L⟦X⟧) ^ (U a).toNat))
def IsExpAt {O L : Type} [CommRing O] [Field L] [Algebra ℚ L] (em : O →+* L) (ζ : O) (jj : O⟦X⟧ →+* L⟦X⟧) : Prop :=
  (∀ a, jj (C a) = C (em a)) ∧ jj X = C (em ζ) * PowerSeries.exp L - 1
variable {F : Type} [Field F]
def lrank {a b : ℕ} (A : Mx F⟦X⟧ a b) : ℕ := (A.map (algebraMap F⟦X⟧ (LaurentSeries F))).rank
def RedHom (l : ℕ) (un : F⟦X⟧) {a b : ℕ} (P D : Mx F⟦X⟧ b b) (P' D' : Mx F⟦X⟧ a a) (A A' : Mx F⟦X⟧ a b) : Prop :=
  P' * A'.map (frob0 l) = A * P ∧
    (1 + (X : F⟦X⟧) • D') * A.map (gam0 0 un) = A * (1 + (X : F⟦X⟧) • D)
end Series
section Chains
def Tw {Γ O : Type} [Group Γ] [CommRing O] {a b : ℕ} (r : Γ →* GL (Fin b) O) (r' : Γ →* GL (Fin a) O)
    (A : Mx O a b) : Prop :=
  ∀ g, A * (r g : Mx O b b) = (r' g : Mx O a a) * A
structure GalMats (Γ O : Type) [Group Γ] [CommRing O] (n t R : ℕ) where

  rk : Fin (R + 1) → Γ →* GL (Fin n) O

  a : Fin (R + 1) → Mx O n n

  bb : Fin R → Mx O n n

  r2 : Fin t → Γ →* GL (Fin (n + 1)) O

  B : Fin t → Mx O n (n + 1)

  B' : Fin t → Mx O n (n + 1)

  C : Fin t → Mx O 1 (n + 1)

  E : Fin t → Mx O (n + 1) n
def GalMats.Chain {Γ O F : Type} [Group Γ] [CommRing O] [Field F] {n t R : ℕ} (x : GalMats Γ O n t R) (red : O →+* F)
    (r : Γ →* GL (Fin n) O) (ψ : Fin t → Γ →* GL (Fin 1) O) (rs : Fin t → Fin R) (dim : Fin (R + 1) → ℕ) : Prop :=
  (∀ k, Tw (x.rk k) r (x.a k) ∧ (x.a k).det ≠ 0 ∧ ((x.a k).map red).rank = dim k) ∧
  (∀ k : Fin R, Tw (x.rk k.castSucc) (x.rk k.succ) (x.bb k) ∧ x.a k.castSucc = x.a k.succ * x.bb k) ∧
  ∀ s, Tw (x.r2 s) r (x.B s) ∧ Tw (x.r2 s) (x.rk (rs s).succ) (x.B' s) ∧ Tw (x.r2 s) (ψ s) (x.C s) ∧
    Tw (x.rk (rs s).castSucc) (x.r2 s) (x.E s) ∧
    x.B s * x.E s = x.a (rs s).castSucc ∧ x.C s * x.E s = 0 ∧ x.B s = x.a (rs s).succ * x.B' s ∧
    ((x.E s).map red).rank = n ∧ ((x.C s).map red).rank = 1 ∧ ((x.B' s).map red).rank = n ∧
    ∀ v, (x.B s).mulVec v = 0 → (x.C s).mulVec v = 0 → v = 0
def GalMats.res {Γ Γ' O : Type} [Group Γ] [Group Γ'] [CommRing O] {n t R : ℕ} (x : GalMats Γ O n t R) (ι : Γ' →* Γ) :
    GalMats Γ' O n t R :=
  { x with rk := fun k => (x.rk k).comp ι, r2 := fun s => (x.r2 s).comp ι }
structure Slot (F : Type) [Field F] (n t R : ℕ) where

  Pk : Fin (R + 1) → Mx F⟦X⟧ n n

  Dk : Fin (R + 1) → Mx F⟦X⟧ n n

  A : Fin (R + 1) → Mx F⟦X⟧ n n

  Bb : Fin R → Mx F⟦X⟧ n n

  P2 : Fin t → Mx F⟦X⟧ (n + 1) (n + 1)

  D2 : Fin t → Mx F⟦X⟧ (n + 1) (n + 1)

  B : Fin t → Mx F⟦X⟧ n (n + 1)

  B' : Fin t → Mx F⟦X⟧ n (n + 1)

  C : Fin t → Mx F⟦X⟧ 1 (n + 1)

  E : Fin t → Mx F⟦X⟧ (n + 1) n
def Slot.Chain {F : Type} [Field F] {n t R : ℕ} (x x' : Slot F n t R) (l : ℕ) (un : F⟦X⟧) (P D : Mx F⟦X⟧ n n)
    (Pψ Dψ : Fin t → Mx F⟦X⟧ 1 1) (rs : Fin t → Fin R) (dim : Fin (R + 1) → ℕ) : Prop :=
  (∀ k, RedHom l un (x.Pk k) (x.Dk k) P D (x.A k) (x'.A k) ∧ lrank (x.A k) = dim k) ∧
  (∀ k : Fin R, x.A k.castSucc = x.A k.succ * x.Bb k) ∧
  ∀ s, RedHom l un (x.P2 s) (x.D2 s) P D (x.B s) (x'.B s) ∧
    RedHom l un (x.P2 s) (x.D2 s) (Pψ s) (Dψ s) (x.C s) (x'.C s) ∧
    x.B s * x.E s = x.A (rs s).castSucc ∧ x.C s * x.E s = 0 ∧ x.B s = x.A (rs s).succ * x.B' s ∧
    lrank (x.E s) = n ∧ lrank (x.C s) = 1 ∧ lrank (x.B' s) = n
def charMats {Γ O : Type} [Group Γ] [CommRing O] (χ : Γ →* Oˣ) (ϖ : O) : GalMats Γ O 1 1 1 where
  rk := fun _ => GlobalTheory.TripleGal.rk1 χ
  a := ![!![ϖ], 1]
  bb := fun _ => !![ϖ]
  r2 := fun _ => (Units.map (Matrix.scalar (Fin 2) : O →+* Mx O 2 2).toMonoidHom).comp χ
  B := fun _ => !![1, ϖ]
  B' := fun _ => !![1, ϖ]
  C := fun _ => !![1, 0]
  E := fun _ => !![0; 1]
def unitPosition (F : Type) [Field F] : Slot F 1 1 1 where
  Pk := fun _ => 1
  Dk := fun _ => 0
  A := ![0, 1]
  Bb := fun _ => 0
  P2 := fun _ => 1
  D2 := fun _ => 0
  B := fun _ => !![1, 0]
  B' := fun _ => !![1, 0]
  C := fun _ => !![1, 0]
  E := fun _ => !![0; 1]
end Chains
section Local
variable {l : ℕ} [Fact l.Prime]
def toOm (LL : FinExt l) : ↥(OL LL) →+* PadicAlgCl l := (LL.1.val.toRingHom).comp ((OL LL).val.toRingHom)
variable {K LL : FinExt l} {n n' : ℕ}
def repOf {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) ↥(OL LL)) : Representation ↥LL.1 Γ (Fin n → ↥LL.1) :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ↥LL.1 ≃ₐ[↥LL.1] _) : _ →* _).comp
    ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.map (algebraMap ↥(OL LL) ↥LL.1)).comp r))
theorem repOf_apply {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) ↥(OL LL)) (g : Γ) (v : Fin n → ↥LL.1) :
    repOf r g v = ((r g : Mx ↥(OL LL) n n).map (algebraMap ↥(OL LL) ↥LL.1)).mulVec v := rfl
def Cont (r : ↥(GK K) →* GL (Fin n) ↥(OL LL)) : Prop :=
  ∀ a b, Continuous fun g => (((r g : Mx ↥(OL LL) n n) a b : ↥(OL LL)) : ↥LL.1)
def stdMap (LL : FinExt l) (n : ℕ) : (Fin n → ↥(OL LL)) →ₗ[↥(OL LL)] (Fin n → ↥LL.1) :=
  (Algebra.linearMap ↥(OL LL) ↥LL.1).compLeft (Fin n)
theorem stdMap_apply (x : Fin n → ↥(OL LL)) (j : Fin n) : stdMap LL n x j = (x j : ↥LL.1) := rfl
theorem stdMap_injective : Function.Injective (stdMap LL n) := by
  intro x y hxy
  funext j
  have hj := congrFun hxy j
  rw [stdMap_apply, stdMap_apply] at hj
  exact Subtype.ext hj
theorem stdMap_mulVec (A : Mx ↥(OL LL) n' n) (x : Fin n → ↥(OL LL)) :
    (A.map (algebraMap ↥(OL LL) ↥LL.1)).mulVec (stdMap LL n x) = stdMap LL n' (A.mulVec x) := by
  funext j
  rw [stdMap_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, stdMap_apply]
  push_cast
  rfl
set_option synthInstance.maxHeartbeats 400000 in

def latOf (r : ↥(GK K) →* GL (Fin n) ↥(OL LL)) (hr : Cont r) : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL) where
  V := Fin n → ↥LL.1
  ρ := repOf r
  cont := fun x => by
    refine continuous_pi fun j => ?_
    change Continuous fun g => ∑ b, (((r g : Mx ↥(OL LL) n n) j b : ↥(OL LL)) : ↥LL.1) * x b
    exact continuous_finset_sum _ fun b _ => (hr j b).mul continuous_const
  L :=
    { T := LinearMap.range (stdMap LL n)
      stable := by
        rintro g _ ⟨x, rfl⟩
        exact ⟨_, (stdMap_mulVec _ x).symm⟩
      fg := by
        rw [LinearMap.range_eq_map]
        exact (Module.Finite.fg_top).map _
      free := Module.Free.of_equiv (LinearEquiv.ofInjective _ stdMap_injective)
      span := by
        rw [eq_top_iff, ← (Pi.basisFun ↥LL.1 (Fin n)).span_eq]
        apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        funext j'
        by_cases h : j' = j <;> simp [stdMap_apply, Pi.single_apply, h] }
set_option synthInstance.maxHeartbeats 400000 in

def basisOf (r : ↥(GK K) →* GL (Fin n) ↥(OL LL)) (hr : Cont r) :
    Module.Basis (Fin n) ↥(OL LL) ↥(latOf r hr).L.T :=
  (Pi.basisFun ↥(OL LL) (Fin n)).map (LinearEquiv.ofInjective _ stdMap_injective)
set_option synthInstance.maxHeartbeats 400000 in

def homOf {r : ↥(GK K) →* GL (Fin n) ↥(OL LL)} (hr : Cont r) {r' : ↥(GK K) →* GL (Fin n') ↥(OL LL)} (hr' : Cont r')
    (A : Mx ↥(OL LL) n' n) (hA : Tw r r' A) : LatHom (latOf r hr).L (latOf r' hr').L where
  f := Matrix.toLin' (A.map (algebraMap ↥(OL LL) ↥LL.1))
  equiv := fun g x => by
    have key : ∀ y : Fin n → ↥LL.1, (A.map (algebraMap ↥(OL LL) ↥LL.1)).mulVec (repOf r g y) =
        repOf r' g ((A.map (algebraMap ↥(OL LL) ↥LL.1)).mulVec y) := fun y => by
      rw [repOf_apply, repOf_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
        hA g]
    exact key x
  cont := by
    change Continuous fun x : Fin n → ↥LL.1 => (A.map (algebraMap ↥(OL LL) ↥LL.1)).mulVec x
    exact continuous_const.matrix_mulVec continuous_id
  T_le := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (stdMap_mulVec A x).symm⟩
def MatGood (P : LocPrime l) {f : ℕ} (emb : ZMod f → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)) (r : ↥(GK K) →* GL (Fin n) ↥(OL LL))
    (U : ZMod f → Multiset ℤ) : Prop :=
  Cont r ∧ GlobalTheory.AdmLoc.CrysWith (P.PD K) emb (repOf r) U
variable {P : LocPrime l} {f : ℕ} (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) f)
def IsFrame (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (γ : W.Gam)
    (b : Module.Basis (Fin n) (LetA ↥(OL LL) f) ↥(W.N T)) (N : Lat (ZMod f) n ↥(OL LL)) : Prop :=
  (∀ k, (b k : W.DD T) ∈ W.NΔ T) ∧
  (∀ k, W.φD T (b k : W.DD T) =
    ∑ m, (fun i => inc l ↥(OL LL) (N.P i m k) : LetA ↥(OL LL) f) • (b m : W.DD T)) ∧
  (∀ k, W.γD T γ (b k : W.DD T) =
    ∑ m, (fun i => inc l ↥(OL LL) ((1 + (X : (↥(OL LL))⟦X⟧) • N.D i) m k) : LetA ↥(OL LL) f) • (b m : W.DD T)) ∧
  ∀ i a c, (X - C (l : ↥(OL LL))) ∣ N.D i a c - C (N.Th i a c)
def IsMapMat {T T' : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)} (g : LatHom T.L T'.L)
    (b : Module.Basis (Fin n) (LetA ↥(OL LL) f) ↥(W.N T)) (b' : Module.Basis (Fin n') (LetA ↥(OL LL) f) ↥(W.N T'))
    (A : ZMod f → Mx (↥(OL LL))⟦X⟧ n' n) : Prop :=
  ∀ k, W.map g (b k : W.DD T) =
    ∑ m, (fun i => inc l ↥(OL LL) (A i m k) : LetA ↥(OL LL) f) • (b' m : W.DD T')
def RingFacts : Prop :=
  (∀ a, W.φ₀ a = phi l ↥(OL LL) a) ∧ W.q₀ = q l ↥(OL LL) ∧
  (∀ (g : W.Gam) (z : ℤ_[l]), (W.χΓ g : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) z →
    ∀ a, W.γ₀ g a = act l ↥(OL LL) z a) ∧
  (∀ z : ℤ_[l]ˣ, ∃ g : W.Gam, (W.χΓ g : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) (z : ℤ_[l])) ∧
  (∀ a : (↥(OL LL))⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) ↔ ∃ y, inc l ↥(OL LL) y = a) ∧
  IsUnit (W.DelF.card : ↥(OL LL))
end Local
end GlobalTheory.WachPlace
end


