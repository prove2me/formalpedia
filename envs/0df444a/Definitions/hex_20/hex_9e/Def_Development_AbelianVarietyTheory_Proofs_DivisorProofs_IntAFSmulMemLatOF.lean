-- Prove2me | Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:38:17.79812+00:00
-- url     : https://prove2.me/theorems/209e68e1-0646-5d5c-9f06-c20b64b62dcc
-- title:
--   Int AFSmul Mem Lat OF
-- statement:
--   Definitions and structural lemmas for Int AFSmul Mem Lat OF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAFSmulMemLatOF.lean

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_61.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCMRealLineAddNoPhase
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_05.hex_cf.Thm_GlobalTheory_WeilPartsF_actOF_mul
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
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
namespace GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E) in

def finSubF (nS nT : ℕ) : Submodule (AEF F E) (WOF F E nS nT) where
  carrier := {u | u.map (infPartF F E) = 0}
  add_mem' {x y} hx hy := by
    funext i j
    have h1 : infPartF F E (x i j) = 0 := congrFun (congrFun hx i) j
    have h2 : infPartF F E (y i j) = 0 := congrFun (congrFun hy i) j
    show infPartF F E (x i j + y i j) = 0
    rw [map_add, h1, h2, add_zero]
  zero_mem' := by
    funext i j
    exact (infPartF F E).map_zero
  smul_mem' a x hx := by
    funext i j
    have h1 : infPartF F E (x i j) = 0 := congrFun (congrFun hx i) j
    show infPartF F E (a * x i j) = 0
    rw [map_mul, h1, mul_zero]
variable (F E) in

def XFF (nS nT : ℕ) : Type := finSubF F E nS nT
variable {nS nT : ℕ}
instance : AddCommGroup (XFF F E nS nT) := inferInstanceAs (AddCommGroup (finSubF F E nS nT))
instance : Module (AEF F E) (XFF F E nS nT) := inferInstanceAs (Module (AEF F E) (finSubF F E nS nT))
@[coe] def XFF.val (x : XFF F E nS nT) : WOF F E nS nT := Subtype.val x
instance : CoeOut (XFF F E nS nT) (WOF F E nS nT) := ⟨XFF.val⟩
def XFF.mk (u : WOF F E nS nT) (hu : u.map (infPartF F E) = 0) : XFF F E nS nT := (⟨u, hu⟩ : finSubF F E nS nT)
theorem XFF.fin (x : XFF F E nS nT) : (x : WOF F E nS nT).map (infPartF F E) = 0 := Subtype.property x
theorem XFF.ext {x y : XFF F E nS nT} (h : (x : WOF F E nS nT) = y) : x = y := Subtype.ext h
theorem XFF.coe_add (x y : XFF F E nS nT) : ((x + y : XFF F E nS nT) : WOF F E nS nT) = x + y := rfl
variable (F E nS nT) in

def XFF.incl : XFF F E nS nT →+ WOF F E nS nT := AddMonoidHom.mk' XFF.val XFF.coe_add
variable (F) in

def intAF : 𝓞 E →+* AEF F E := (incAF F E).comp (algebraMap (𝓞 E) E)
theorem intAF_apply (r : 𝓞 E) : intAF F r = incAF F E (r : E) := rfl
def sgOF (σ : E →ₐ[F] E) : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom (σ : E →+* E)
instance modXFF : Module (𝓞 E) (XFF F E nS nT) := Module.compHom _ (intAF F)
theorem smul_def (r : 𝓞 E) (x : XFF F E nS nT) : r • x = intAF F r • x := rfl
def mulFF (a : AEF F E) : XFF F E nS nT →ₗ[𝓞 E] XFF F E nS nT where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' r x := by rw [RingHom.id_apply, smul_def, smul_def, smul_comm]
variable {σ : E →ₐ[F] E} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
theorem actOF_smul (g : GAF σ JS) (h : GAF σ JT) (a : AEF F E) (x : WOF F E nS nT) :
    actOF σ JS JT g h (a • x) = a • actOF σ JS JT g h x := by
  unfold actOF
  rw [Matrix.mul_smul, Matrix.smul_mul]
theorem actOF_add (g : GAF σ JS) (h : GAF σ JT) (x y : WOF F E nS nT) :
    actOF σ JS JT g h (x + y) = actOF σ JS JT g h x + actOF σ JS JT g h y := by
  unfold actOF
  rw [Matrix.mul_add, Matrix.add_mul]
theorem actOF_one (x : WOF F E nS nT) : actOF σ JS JT 1 1 x = x := by
  unfold actOF mtF
  simp
theorem actOF_mem_finSubF (g : GAF σ JS) (h : GAF σ JT) {u : WOF F E nS nT} (hu : u.map (infPartF F E) = 0) :
    (actOF σ JS JT g h u).map (infPartF F E) = 0 := by
  unfold actOF
  rw [Matrix.map_mul, Matrix.map_mul, hu, Matrix.mul_zero, Matrix.zero_mul]
variable (σ JS JT) in

def rhoFF : GAF σ JS × GAF σ JT →* Module.End (𝓞 E) (XFF F E nS nT) where
  toFun p :=
    { toFun := fun x => XFF.mk (actOF σ JS JT p.1 p.2 x) (actOF_mem_finSubF _ _ x.fin)
      map_add' := fun x y => XFF.ext (actOF_add _ _ _ _)
      map_smul' := fun r x => XFF.ext (actOF_smul _ _ _ _) }
  map_one' := LinearMap.ext fun x => XFF.ext (actOF_one _)
  map_mul' p q := LinearMap.ext fun x => XFF.ext (GlobalTheory.WeilPartsF.actOF_mul p.1 q.1 p.2 q.2 _)
variable (σ JS JT) in

def gamFF (ξ₀ : E) (ψ : AddChar (AF F) ℂ) (x y : XFF F E nS nT) : ℂ := ψ (symplOF σ JS JT ξ₀ x y)
variable (σ JS JT) in

def phaseF (ξ₀ : E) (ψ : AddChar (AF F) ℂ) (w : 𝓞 E) (x : XFF F E nS nT) : ℂ :=
  ψ (-symplOHF σ JS JT ξ₀ (intAF F w • (x : WOF F E nS nT)) x)
variable (σ JS JT) in

def HeisClosedF (ξ₀ : E) (ψ : AddChar (AF F) ℂ) : Prop :=
  ∀ (w₀ : WOF F E nS nT) (f : WOF F E nS nT → ℂ), IsThetaFunOF σ JS JT ξ₀ ψ f → IsThetaFunOF σ JS JT ξ₀ ψ (heisOF σ JS JT ξ₀ ψ w₀ f)
variable (σ JS JT) in

def heisLF (ξ₀ : E) (ψ : AddChar (AF F) ℂ) (w : WOF F E nS nT) : (WOF F E nS nT → ℂ) →ₗ[ℂ] (WOF F E nS nT → ℂ) where
  toFun := heisOF σ JS JT ξ₀ ψ w
  map_add' := GlobalTheory.WeilPartsF.heisOF_add w
  map_smul' := fun c f => GlobalTheory.WeilPartsF.heisOF_smul c w f
variable {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
def opFF (hc : HeisClosedF σ JS JT ξ₀ ψ) (w : 𝓞 E) (x : XFF F E nS nT) :
    GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ →ₗ[ℂ] GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ :=
  phaseF σ JS JT ξ₀ ψ w x • (heisLF σ JS JT ξ₀ ψ x).restrict fun f hf => hc x f hf
variable (F E nS nT) in

def latOF (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) : AddSubgroup (WOF F E nS nT) :=
  AddSubgroup.closure {z | ∃ α ∈ Formalism.MainNotions.StandardLattice.intAf F, ∃ γ ∈ Λ, z = algebraMap (AF F) (AEF F E) (pairA F 0 α) • ratWF (F := F) γ}
theorem intAF_smul_mem_latOF (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) (r : 𝓞 E) {z : WOF F E nS nT}
    (hz : z ∈ latOF F E nS nT Λ) : intAF F r • z ∈ latOF F E nS nT Λ := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨α, hα, γ, hγ, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨α, hα, r • γ, Λ.smul_mem r hγ, ?_⟩
    rw [smul_comm]
    congr 1
    ext i j
    simp only [ratWF, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, intAF_apply, ← map_mul]
    rfl
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
variable (F E nS nT) in

def latF (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) : Submodule (𝓞 E) (XFF F E nS nT) where
  carrier := {x | (x : WOF F E nS nT) ∈ latOF F E nS nT Λ}
  add_mem' hx hy := (latOF F E nS nT Λ).add_mem hx hy
  zero_mem' := (latOF F E nS nT Λ).zero_mem
  smul_mem' r _ hx := intAF_smul_mem_latOF Λ r hx
variable (σ) in

def InertQF (q : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 E), P.IsMaximal → (q : 𝓞 E) ∈ P → ∀ r ∈ P, sgOF σ r ∈ P
section Heis
end Heis
variable (σ JS JT ξ₀ ψ) in

structure IsLatRepF (hc : HeisClosedF σ JS JT ξ₀ ψ) (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)) (w : 𝓞 E)
    (lam : ℕ →* ℂ) (Om : GAF σ JS × GAF σ JT →* Module.End ℂ (GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ)) : Prop where
  hw : w + sgOF σ w = 1
  sd : SelfDual (gamFF σ JS JT ξ₀ ψ) (latF F E nS nT Λ)
  span : Submodule.span ℂ {m | ∃ x e, Fixes (opFF hc w) (latF F E nS nT Λ) e ∧ m = opFF hc w x e} = ⊤
  fin : ∀ p, idx (latF F E nS nT Λ) ((latF F E nS nT Λ).map (rhoFF σ JS JT p)) ≠ 0
  op : ∀ p x v, Om p (opFF hc w x v) = opFF hc w (rhoFF σ JS JT p x) (Om p v)
  sd' : ∀ p, SelfDual (gamFF σ JS JT ξ₀ ψ) ((latF F E nS nT Λ).map (rhoFF σ JS JT p))
  vac : ∀ p e, Fixes (opFF hc w) (latF F E nS nT Λ) e →
    Om p e = normOp lam (opFF hc w) (latF F E nS nT Λ) ((latF F E nS nT Λ).map (rhoFF σ JS JT p)) e
  good : GoodNorm (sgOF σ) lam
  sqrt : ∀ n : ℕ, n ≠ 0 → (∀ q : ℕ, q.Prime → InertQF σ q → ¬ q ∣ n) → lam n = (Real.sqrt n : ℂ)
  lev : ∀ x : XFF F E nS nT, ∃ N : ℕ, 0 < N ∧ ∀ l ∈ latF F E nS nT Λ,
    ψ (symplOHF σ JS JT ξ₀ (x : WOF F E nS nT) (N • (l : WOF F E nS nT))) = 1
  near : ∀ᶠ p in 𝓝 (1 : GAF σ JS × GAF σ JT), ∀ a ∈ latF F E nS nT Λ, rhoFF σ JS JT p a ∈ latF F E nS nT Λ
  near' : ∀ (x : XFF F E nS nT) (N : ℕ), 0 < N → ∀ᶠ p in 𝓝 (1 : GAF σ JS × GAF σ JT),
    ∃ l ∈ latF F E nS nT Λ, rhoFF σ JS JT p x = x + N • l
  splitStab : ∀ e, IsSplitIdemF σ e → ∀ a ∈ latF F E nS nT Λ,
    mulFF e a ∈ latF F E nS nT Λ ∧ mulFF (cAF σ e) a ∈ latF F E nS nT Λ
  splitIdx : ∀ e, IsSplitIdemF σ e → ∀ g h, SuppAtF σ e JS g → SuppAtF σ e JT h → ∀ q : ℕ, q.Prime → InertQF σ q →
    ¬ q ∣ idx (latF F E nS nT Λ) ((latF F E nS nT Λ).map (rhoFF σ JS JT (g, h)))
end GlobalTheory.FinLatF
end


