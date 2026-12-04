-- Prove2me | Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:40:59.629591+00:00
-- url     : https://prove2.me/theorems/a0cb9a0e-a675-5e60-9b02-a9fcdd666199
-- title:
--   Definite Bottom Triple Transport Same Ranks Constants
-- statement:
--   Definitions and structural lemmas for Definite Bottom Triple Transport Same Ranks Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleTransportSameRanksConstants.lean

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SpaceMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Matrix
open scoped TensorProduct
variable {D : D7}
abbrev Gm (D : D7) (n : ℕ) : Type := Matrix (Fin n) (Fin n) D.host.E
abbrev UM {n : ℕ} (G : Gm D n) : Type := HA (AF D.host.F) D.sp.cm.sig G
section Pair
variable {n m : ℕ}
def mtM (G : Gm D n) (g : UM G) : Matrix (Fin n) (Fin n) (AE D) := ((HR (AF D.host.F) D.sp.cm.sig G).subtype g).1
def ratU (G : Gm D n) : Subgroup (UM G) := HFinIn (AF D.host.F) D.sp.cm.sig G
def symplM (G : Gm D n) (H : Gm D m) (x y : Mx D m n) : AF D.host.F :=
  Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 *
    ∑ a, ∑ b, ∑ c, ∑ d, incA D (G⁻¹ a b) * cA D (y c b) * incA D (H c d) * x d a)
def heisM (ψ : AddChar (AF D.host.F) ℂ) (G : Gm D n) (H : Gm D m) (w₀ : Mx D m n) (f : Mx D m n → ℂ) : Mx D m n → ℂ :=
  fun w => ψ (algebraMap D.host.F (AF D.host.F) (1 / 2) * symplM G H w w₀) * f (w + w₀)
def ratM (D : D7) (m n : ℕ) : AddSubgroup (Mx D m n) :=
  ((incA D).toAddMonoidHom.mapMatrix (m := Fin m) (n := Fin n)).range
def latM (G : Gm D n) (LS : Set (Fin n → D.host.E)) (LT : Set (Fin m → D.host.E))
    (P : HeightOneSpectrum (𝓞 D.host.F) → Prop) : AddSubgroup (Mx D m n) :=
  AddSubgroup.closure {w | ∃ α ∈ intAf D.host.F, (∀ v, ¬ P v → evalV D.host.F v α = 0) ∧
    ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ s ∈ LS, ∃ t ∈ LT,
      w = Matrix.of fun i j => (pairA D.host.F 0 α) ⊗ₜ[D.host.F] (a * t i * ∑ k, star (s k) * G k j)}
open scoped ContDiff in

def ThetaM (ψ : AddChar (AF D.host.F) ℂ) (G : Gm D n) (H : Gm D m) (f : Mx D m n → ℂ) : Prop :=
  (∀ (γ : Matrix (Fin m) (Fin n) D.host.E) (w : Mx D m n), f (γ.map (incA D) + w) =
    ψ (-(algebraMap D.host.F (AF D.host.F) (1 / 2) * symplM G H (γ.map (incA D)) w)) * f w) ∧
  (∃ U : AddSubgroup (Mx D m n), IsOpen (U : Set (Mx D m n)) ∧ ∀ u ∈ U, u.map (infPart D) = 0 → heisM ψ G H u f = f) ∧
  Continuous f ∧
  ∀ (k : ℕ) (L : (Fin k → ℝ) →+ Mx D m n), Continuous L → (∀ t, (L t).map (finPart D) = 0) →
    ∀ w, ContDiff ℝ ∞ fun t => f (w + L t)
structure WeilM (ψ : AddChar (AF D.host.F) ℂ) (G : Gm D n) (H : Gm D m) (thf : (Mx D m n → ℂ) → Prop)
    (χS χT : (AE D)ˣ →* Circle) (om : UM G × UM H →* Module.End ℂ (Mx D m n → ℂ)) : Prop where
  std : IsStdChar D ψ (-1)
  hecS : IsHeckeChar D χS
  hecT : IsHeckeChar D χT
  resS : ResEta D χS n
  resT : ResEta D χT m
  om_pres : ∀ p f, thf f → thf (om p f)
  om_heis : ∀ g h w₀ f, thf f →
    om (g, h) (heisM ψ G H w₀ f) = heisM ψ G H
      (HMul.hMul (HMul.hMul (mtM H h) (w₀ : Matrix (Fin m) (Fin n) (AE D))) (mtM G g⁻¹)) (om (g, h) f)
  om_aut : ∀ γ ∈ ratU G, ∀ γ' ∈ ratU H, ∀ f, thf f → om (γ, γ') f 0 = f 0
  om_cont : ∀ f, thf f → ∀ w, Continuous fun p : UM G × UM H => om p f w
  om_unit : ∀ (μ : Measure (Mx D m n)) (𝓕 : Set (Mx D m n)), μ.IsAddHaarMeasure →
    IsAddFundamentalDomain (ratM D m n) 𝓕 μ → ∀ p f, thf f →
      ∫⁻ w in 𝓕, ‖om p f w‖ₑ ^ 2 ∂μ = ∫⁻ w in 𝓕, ‖f w‖ₑ ^ 2 ∂μ
  om_split : ∀ e, IsSplitIdem D e → ∀ g h, (∀ i j, (e + cA D e) * (mtM G g - 1) i j = (mtM G g - 1) i j) →
    (∀ i j, (e + cA D e) * (mtM H h - 1) i j = (mtM H h - 1) i j) → ∀ x y : (AE D)ˣ,
    (x : AE D) = e * (mtM G g).det + (1 - e) → (y : AE D) = e * (mtM H h).det + (1 - e) →
    ∃ r : ℝ, 0 < r ∧ ∀ ℓ : (Mx D m n → ℂ) →ₗ[ℂ] ℂ,
      (∀ u : Mx D m n, (∀ i j, cA D e * u i j = u i j) → ∀ f, thf f → ℓ (heisM ψ G H u f) = ℓ f) →
      ∀ f, thf f → ℓ (om (g, h) f) = (r : ℂ) * (splitFacO χS χT x y : ℂ) * ℓ f
def VacM (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (G : Gm D n) (H : Gm D m)
    (sS : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) (sT : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ)
    (LS : Set (Fin n → D.host.E)) (LT : Set (Fin m → D.host.E)) (f : Mx D m n → ℂ) : Prop :=
  IsStdChar D ψ (-1) ∧ IsVacuum (ThetaM ψ G H) (heisM ψ G H) (ratM D m n) θ (fun τ => cplxO (sS τ) (sT τ))
    (latM G LS LT fun _ => True) f
theorem hr_neg (G : Gm D n) : HR (AF D.host.F) D.sp.cm.sig (-G) = HR (AF D.host.F) D.sp.cm.sig G := by
  ext g
  have e : JR (F := D.host.F) (AF D.host.F) (-G) = -JR (F := D.host.F) (AF D.host.F) G := by
    ext i j; simp [JR]
  show Formalism.UG.cT _ _ * JR (F := D.host.F) (AF D.host.F) (-G) * _ = JR (F := D.host.F) (AF D.host.F) (-G) ↔
    Formalism.UG.cT _ _ * JR (F := D.host.F) (AF D.host.F) G * _ = JR (F := D.host.F) (AF D.host.F) G
  rw [e, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
def ofNeg (G : Gm D n) : UM (-G) ≃* UM G where
  toFun g := ⟨g.1, hr_neg G ▸ g.2⟩
  invFun g := ⟨g.1, (hr_neg G).symm ▸ g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
end Pair
structure RigM (D : D7) (n : ℕ) where

  Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)

  β : GL (Fin n) (Lev.EAf D)

  s : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ

  B : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ
def rigTo {V : HSp D} (r : Rig V) : RigM D V.rank := ⟨r.Λ, r.β, r.s, r.B⟩
def rigOf {V : HSp D} (r : RigM D V.rank) : Rig V := ⟨r.Λ, r.β, r.s, r.B⟩
def RigM.Is {n : ℕ} (G : Gm D n) (r : RigM D n) : Prop :=
  (Submodule.IsLattice D.host.E r.Λ ∧ ∀ y : Fin n → D.host.E, y ∈ r.Λ ↔
    ∀ x ∈ r.Λ, ∃ b : 𝓞 D.host.E, (b : D.host.E) = ∑ i, ∑ j, star (x i) * G i j * y j) ∧ Formalism.L2.DIV.IsFrame r.β r.Λ ∧
    ∀ τ, IsCartanInv (G.map (tauE D τ)) (r.s τ) ∧ ∃ p, IsONBasis (G.map (tauE D τ)) (r.s τ) (r.B τ) p
def RigM.IsStd {n : ℕ} (G : Gm D n) (r : RigM D n) : Prop :=
  G = 1 ∧ (∀ y, y ∈ r.Λ ↔ ∀ i, ∃ b : 𝓞 D.host.E, (b : D.host.E) = y i) ∧ ∀ τ, r.s τ = 1 ∧ r.B τ = 1
def frM {n m : ℕ} (βS : GL (Fin n) (Lev.EAf D)) (βT : GL (Fin m) (Lev.EAf D)) (x : Mx D m n) :
    Matrix (Fin m) (Fin n) (Lev.EAf D) :=
  HMul.hMul (HMul.hMul (βT⁻¹).val ((x : Matrix (Fin m) (Fin n) (AE D)).map (toEAf D))) βS.val
def dualM {n m : ℕ} (G : Gm D n) (H : Gm D m) (βS : GL (Fin n) (Lev.EAf D)) (βT : GL (Fin m) (Lev.EAf D)) (x : Mx D m n) :
    Matrix (Fin n) (Fin m) (Lev.EAf D) :=
  eToEAf D D.host.xi0 • HMul.hMul (HMul.hMul (βS⁻¹).val
    ((HMul.hMul (HMul.hMul ((G⁻¹).map (incA D)) ((x : Matrix (Fin m) (Fin n) (AE D)).map (cA D)).transpose)
      (H.map (incA D))).map (toEAf D)))
    βT.val
open Classical in

def fstM {n m : ℕ} (ν : (AE D)ˣ →* Circle) (e : AE D) (I : Ideal (𝓞 D.host.E)) (βA : GL (Fin n) (Lev.EAf D))
    (βW : GL (Fin m) (Lev.EAf D)) (x : Mx D m n) : ℂ :=
  if IsHalf e x ∧ IsIntM (frM βA βW x) ∧ ∀ i j, n ≤ i.1 → InId I (frM βA βW x i j) then
    unitChar ν e (topL n (frM βA βW x))
  else 0
open Classical in

def sndM {n m : ℕ} (ν : (AE D)ˣ →* Circle) (e : AE D) (I : Ideal (𝓞 D.host.E)) (a : ℕ) (G : Gm D n) (H : Gm D m)
    (βA : GL (Fin n) (Lev.EAf D)) (βW : GL (Fin m) (Lev.EAf D)) (y : Mx D m n) : ℂ :=
  if IsHalf (cA D e) y ∧ IsIntM (dualM G H βA βW y) ∧ ∀ i j, j.1 < a → InId I (dualM G H βA βW y i j) then
    unitChar ν e (rightBlock a (dualM G H βA βW y))
  else 0
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure TriM (T : Type) {a a' d : ℕ} (G : Gm D a) (G' : Gm D a') (H : Gm D d) where

  rA : RigM D a

  rA' : RigM D a'

  rW : RigM D d

  om : T → UM G × UM H →* Module.End ℂ (Mx D d a → ℂ)

  om' : T → UM G' × UM H →* Module.End ℂ (Mx D d a' → ℂ)

  vac : Mx D d a → ℂ

  vac' : Mx D d a' → ℂ

  e : T → AE D

  c : T → Formalism.L2.DIV.Pl D.host.E → ℕ

  f : T → Mx D d a → ℂ

  f' : T → Mx D d a' → ℂ

  m : Measure (UM G)

  fd : Set (UM G)

  m' : Measure (UM G')

  fd' : Set (UM G')
def triTo {T : Type} {A A' WW : HSp D} (X : Tri T A A' WW) : TriM T A.gram A'.gram WW.gram :=
  ⟨rigTo X.rA, rigTo X.rA', rigTo X.rW, Tri.ω X, Tri.ω' X, X.vac, X.vac', X.e, X.c, X.f, X.f', X.m, X.fd, X.m', X.fd'⟩
def triOf {T : Type} {A A' WW : HSp D} (X : TriM T A.gram A'.gram WW.gram) : Tri T A A' WW :=
  ⟨rigOf X.rA, rigOf X.rA', rigOf X.rW, X.om, X.om', X.vac, X.vac', X.e, X.c, X.f, X.f', X.m, X.fd, X.m', X.fd'⟩
namespace TriM
variable {T : Type} {a a' d : ℕ} {G : Gm D a} {G' : Gm D a'} {H : Gm D d} (X : TriM T G G' H)
  (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
structure Is (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E)
    (S : T → Finset (Formalism.L2.DIV.Pl D.host.E)) : Prop where
  rank : a + a' = d
  rigA : X.rA.Is G
  rigA' : X.rA'.Is G'
  rigW : X.rW.Is H
  weil : ∀ t, WeilM ψ (-G) H (ThetaM ψ (-G) H) (β t) (β t / α t)
    (MonoidHom.comp (X.om t) ((ofNeg G).toMonoidHom.prodMap (MonoidHom.id _)))
  weil' : ∀ t, WeilM ψ G' H (ThetaM ψ G' H) (α t) (α t / β t) (X.om' t)
  isVac : VacM ψ θ (-G) H (fun τ => -X.rA.s τ) X.rW.s X.rA.Λ X.rW.Λ X.vac
  isVac' : VacM ψ θ G' H X.rA'.s X.rW.s X.rA'.Λ X.rW.Λ X.vac'
  idem : ∀ t, IsIdemSum (X.e t) (S t)
  expo : ∀ t, ∀ w ∈ S t, GlobalTheory.CMVal.ExpAt (νH t) w (X.c t w)
  fst : ∀ t, IsThetaAt ψ (symplM (-G) H) (heisM ψ (-G) H) (X.e t) (latM (-G) X.rA.Λ X.rW.Λ fun _ => True) 1 X.vac
    (fstM (α t / β t) (X.e t) (∏ w ∈ S t, w.asIdeal ^ X.c t w) X.rA.β X.rW.β) (X.f t)
  snd : ∀ t, IsThetaAt ψ (symplM G' H) (heisM ψ G' H) (cA D (X.e t)) (latM G' X.rA'.Λ X.rW.Λ fun _ => True) 1 X.vac'
    (sndM (α t / β t) (X.e t) (∏ w ∈ S t, w.asIdeal ^ X.c t w) a G' H X.rA'.β X.rW.β) (X.f' t)
  meas : X.m.IsHaarMeasure ∧ IsFundamentalDomain (ratU G) X.fd X.m
  meas' : X.m'.IsHaarMeasure ∧ IsFundamentalDomain (ratU G') X.fd' X.m'
def ker (t : T) (P : PolF D d a) (h : UM H) (g : UM G) : ℂ :=
  X.om t (g, h) (pureTensorL (aPlusAll (heisM ψ (-G) H) θ (fun τ => cplxO (-X.rA.s τ) (X.rW.s τ)) X.rA.B X.rW.B) (X.f t) P) 0
def ker' (t : T) (P : PolF D d a') (h : UM H) (g : UM G') : ℂ :=
  X.om' t (g, h) (pureTensorL (aPlusAll (heisM ψ G' H) θ (fun τ => cplxO (X.rA'.s τ) (X.rW.s τ)) X.rA'.B X.rW.B) (X.f' t) P) 0
def IsConst (c : T → ℂ) : Prop :=
  (∃ t, c t ≠ 0) ∧ ∃ (P : PolF D d a) (P' : PolF D d a'), ∀ t,
    (∀ h, IntegrableOn (X.ker ψ θ t P h) X.fd X.m ∧ IntegrableOn (X.ker' ψ θ t P' h) X.fd' X.m') ∧
    (∃ h, ∫ g in X.fd', X.ker' ψ θ t P' h g ∂X.m' ≠ 0) ∧
    ∀ h, ∫ g in X.fd, X.ker ψ θ t P h g ∂X.m = c t * ∫ g in X.fd', X.ker' ψ θ t P' h g ∂X.m'
end TriM
end GlobalTheory.SpaceMove


