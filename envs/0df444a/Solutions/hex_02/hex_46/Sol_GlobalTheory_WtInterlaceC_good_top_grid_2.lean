-- Prove2me | solution 2 for GlobalTheory.WtInterlaceC.good_top_grid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:19:51.612805+00:00
-- url     : https://prove2.me/submissions/d6cb70ff-e331-47f3-8c9b-1141328bb3a2

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_24.hex_51.Thm_GlobalTheory_WtInterlaceC_Good_union
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_WtInterlaceC_good_pair
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_WtInterlaceC_good_single
import Theorems.hex_3b.hex_e2.Thm_GlobalTheory_WtInterlaceC_good_congr
import Theorems.hex_91.hex_c5.Thm_GlobalTheory_WtInterlaceC_good_family
import Theorems.hex_e9.hex_c8.Thm_GlobalTheory_WtInterlaceC_good_U
import Theorems.hex_6b.hex_4c.Thm_GlobalTheory_WtInterlaceC_one_pow_not_mem_height_one_asIdeal
import Theorems.hex_88.hex_b9.Thm_GlobalTheory_WtInterlaceC_lb_U
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_WtInterlaceC_ub_U
import Theorems.hex_e0.hex_37.Thm_GlobalTheory_WtInterlaceC_chiGrid_row_entries_lower_bound
import Theorems.hex_fd.hex_95.Thm_GlobalTheory_WtInterlaceC_chiGrid_row_entries_upper_bound
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d1.hex_6b.Thm_Formalism_HermitianLatticeCounting_P_good_family
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_32.Thm_GlobalTheory_FunObj_a_le
import Theorems.hex_90.hex_d9.Thm_GlobalTheory_FunObj_low_lt_a
import Theorems.hex_cb.hex_a0.Thm_GlobalTheory_FunObj_num_b_le
import Theorems.hex_69.hex_b6.Thm_GlobalTheory_FunObj_num_cloud
import Theorems.hex_b9.hex_90.Thm_GlobalTheory_FunObj_num_eb
import Theorems.hex_94.hex_21.Thm_GlobalTheory_FunObj_v_lt_a
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_23.hex_85.Thm_GlobalTheory_SignedHC_GridData_entries_parD
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
import Theorems.hex_67.hex_83.Thm_GlobalTheory_SignedHC_GridData_mem_cloudHalf
import Theorems.hex_d4.hex_ba.Thm_GlobalTheory_SignedHC_GridData_mem_lows
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_SignedHC_GridData_mem_weightX
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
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
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.WtInterlaceC
theorem _root_.solution : Good 0 1 1 ((Γ).weightX D.R.m) (entries ((Γ).parD D.R.m D.R.m)) := by
  have hm : (Γ).m = D.R.m := rfl
  have hk : (Γ).k = D.R.k := rfl
  have hk2 : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have FU := good_family (fun i => (Γ).blockC' i ∪ {(Γ).a i}) (fun i => (Γ).blockC i) 1 D.R.m
    (fun i h1 h2 => good_U D C τ h1 (by omega)) fun i j h1 h2 h3 x hx y hy =>
      lt_of_lt_of_le (ub_U D C τ (by omega) (by omega) hy)
        ((a_add_le (G := Γ) h2).trans (lb_U D C τ h1 (by omega) hx))
  have FV := good_family (fun j => {(Γ).vHalf j}) (fun j => {((Γ).v j : ℚ)}) 2 (D.R.k - 1)
    (fun j _ _ => good_pair (by unfold GridData.vHalf; linarith)) fun i j h1 h2 h3 x hx y hy => by
      have hv : (Γ).v j < (Γ).v i := (Γ).v_anti i j h1 h2 (by rw [hk]; omega)
      have hv' : ((Γ).v j : ℚ) + 1 ≤ (Γ).v i := by exact_mod_cast hv
      simp only [mem_union, mem_singleton, GridData.vHalf] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
  have FW := good_family (fun l => (Γ).blockMPlus l) (fun l => {-((Γ).b l : ℚ)} ∪ (Γ).blockM l) 1 D.R.m
    (fun l h1 h2 => one_pow_not_mem_height_one_asIdeal D C τ h1 (by omega)) fun i j h1 h2 h3 x hx y hy => by
      have e1 := num_eb D C τ (l := i) h1 (by omega)
      have e2 := num_b_le D C τ (i := i + 1) (j := j) (by omega) h2 (by omega)
      have e3 := chiGrid_row_entries_lower_bound D C τ h1 (by omega) hx
      have e4 := chiGrid_row_entries_upper_bound D C τ (by omega) (by omega) hy
      have ht : (0 : ℚ) ≤ D.R.t := by positivity
      linarith
  have memU : ∀ y ∈ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC' i ∪ {(Γ).a i}) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC i), ∃ i, 1 ≤ i ∧ i ≤ D.R.m ∧
        y ∈ ((Γ).blockC' i ∪ {(Γ).a i}) ∪ (Γ).blockC i := by
    intro y hy
    rw [← biUnion_union] at hy
    obtain ⟨i, hi, hy⟩ := mem_biUnion.1 hy
    rw [mem_Ico] at hi
    exact ⟨i, hi.1, by omega, hy⟩
  have memV : ∀ y ∈ (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({(Γ).vHalf j} : Finset ℚ)) ∪
      (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({((Γ).v j : ℚ)} : Finset ℚ)), ∃ j, 2 ≤ j ∧ j ≤ D.R.k ∧
        (y = (Γ).vHalf j ∨ y = (Γ).v j) := by
    intro y hy
    rw [← biUnion_union] at hy
    obtain ⟨j, hj, hy⟩ := mem_biUnion.1 hy
    rw [mem_Ico] at hj
    simp only [mem_union, mem_singleton] at hy
    exact ⟨j, hj.1, by omega, hy⟩
  have memW : ∀ y ∈ (Ico 1 (1 + D.R.m)).biUnion (fun l => (Γ).blockMPlus l) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun l => {-((Γ).b l : ℚ)} ∪ (Γ).blockM l), ∃ l, 1 ≤ l ∧ l ≤ D.R.m ∧
        y ∈ (Γ).blockMPlus l ∪ ({-((Γ).b l : ℚ)} ∪ (Γ).blockM l) := by
    intro y hy
    rw [← biUnion_union] at hy
    obtain ⟨l, hl, hy⟩ := mem_biUnion.1 hy
    rw [mem_Ico] at hl
    exact ⟨l, hl.1, by omega, hy⟩
  have T1 := (good_single ((Γ).a 0)).union FU (fun x hx y hy => by
      obtain ⟨i, h1, h2, hy⟩ := memU y hy
      have hx' : x = (Γ).a 0 := by simpa using hx
      rw [hx']
      exact lt_of_lt_of_le (ub_U D C τ h1 h2 hy) (a_add_le (G := Γ) (by omega)))
    (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  have lb1 : ∀ x ∈ ({(Γ).a 0} ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC' i ∪ {(Γ).a i})) ∪
      (∅ ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC i)), (Γ).a (Γ).m ≤ x := by
    intro x hx
    simp only [empty_union] at hx
    rcases mem_union.1 hx with hx | hx
    · rcases mem_union.1 hx with hx | hx
      · rw [mem_singleton.1 hx]; exact a_le D C τ (Nat.zero_le _)
      · obtain ⟨i, h1, h2, hx⟩ := memU x (mem_union_left _ hx)
        exact (a_le D C τ (by rw [hm]; exact h2)).trans (lb_U D C τ h1 h2 hx)
    · obtain ⟨i, h1, h2, hx⟩ := memU x (mem_union_right _ hx)
      exact (a_le D C τ (by rw [hm]; exact h2)).trans (lb_U D C τ h1 h2 hx)
  have T2 := T1.union FV (fun x hx y hy => by
      obtain ⟨j, h1, h2, hy⟩ := memV y hy
      have := v_lt_a D C τ h1 h2
      have := lb1 x hx
      rcases hy with rfl | rfl
      · unfold GridData.vHalf; linarith
      · linarith)
    (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  have hb1 : -((Γ).b 1 : ℚ) < (Γ).a (Γ).m := low_lt_a D C τ le_rfl
  have T3 := T2.union FW (fun x hx y hy => by
      obtain ⟨l, h1, h2, hy⟩ := memW y hy
      have e1 := chiGrid_row_entries_upper_bound D C τ h1 h2 hy
      have e2 := num_b_le D C τ (i := 1) (j := l) le_rfl h1 h2
      have lx : -((Γ).b 1 : ℚ) < x := by
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · linarith [lb1 x (mem_union_left _ hx)]
          · obtain ⟨j, h1, h2, hx⟩ := memV x (mem_union_left _ hx)
            have := num_cloud D C τ h1 h2
            rcases hx with rfl | rfl
            · unfold GridData.vHalf; linarith
            · linarith
        · rcases mem_union.1 hx with hx | hx
          · linarith [lb1 x (mem_union_right _ hx)]
          · obtain ⟨j, h1, h2, hx⟩ := memV x (mem_union_right _ hx)
            have := num_cloud D C τ h1 h2
            rcases hx with rfl | rfl
            · unfold GridData.vHalf; linarith
            · linarith
      linarith)
    (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  have hA : {(Γ).a 0} ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC' i ∪ {(Γ).a i}) ∪
      (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({(Γ).vHalf j} : Finset ℚ)) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun l => (Γ).blockMPlus l) = (Γ).weightX D.R.m := by
    ext x
    simp only [mem_union, mem_singleton, mem_biUnion, mem_Ico, GridData.mem_weightX, GridData.mem_tops,
      GridData.mem_cloudHalf, hm, hk]
    constructor
    · rintro (((hx | ⟨i, ⟨h1, h2⟩, hx | hx⟩) | ⟨j, ⟨h1, h2⟩, hx⟩) | ⟨l, ⟨h1, h2⟩, hx⟩)
      · exact Or.inl ⟨0, Nat.zero_le _, hx⟩
      · exact Or.inr (Or.inr (Or.inl ⟨i, h1, by omega, hx⟩))
      · exact Or.inl ⟨i, by omega, hx⟩
      · exact Or.inr (Or.inl ⟨j, h1, by omega, hx⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨l, h1, by omega, hx⟩))
    · rintro (⟨i, hi, hx⟩ | ⟨j, h1, h2, hx⟩ | ⟨i, h1, h2, hx⟩ | ⟨l, h1, h2, hx⟩)
      · rcases Nat.eq_zero_or_pos i with rfl | h
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inl (Or.inr ⟨i, ⟨h, by omega⟩, Or.inr hx⟩))
      · exact Or.inl (Or.inr ⟨j, ⟨h1, by omega⟩, hx⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨i, ⟨h1, by omega⟩, Or.inl hx⟩))
      · exact Or.inr ⟨l, ⟨h1, by omega⟩, hx⟩
  have hB : ∅ ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC i) ∪
      (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({((Γ).v j : ℚ)} : Finset ℚ)) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun l => {-((Γ).b l : ℚ)} ∪ (Γ).blockM l) = entries ((Γ).parD D.R.m D.R.m) := by
    ext x
    rw [GridData.entries_parD]
    simp only [empty_union, mem_union, mem_singleton, mem_biUnion, mem_Ico, mem_Icc, GridData.mem_cloud,
      GridData.mem_lows, hm, hk]
    constructor
    · rintro ((⟨i, ⟨h1, h2⟩, hx⟩ | ⟨j, ⟨h1, h2⟩, hx⟩) | ⟨l, ⟨h1, h2⟩, hx | hx⟩)
      · exact Or.inr ⟨i, ⟨by omega, by omega⟩, hx⟩
      · exact Or.inl (Or.inl (Or.inl ⟨j, h1, by omega, hx⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨l, h1, by omega, hx⟩))
      · exact Or.inl (Or.inr ⟨l, ⟨h1, by omega⟩, hx⟩)
    · rintro (((⟨j, h1, h2, hx⟩ | ⟨l, h1, h2, hx⟩) | ⟨l, ⟨h1, h2⟩, hx⟩) | ⟨i, ⟨h1, h2⟩, hx⟩)
      · exact Or.inl (Or.inr ⟨j, ⟨h1, by omega⟩, hx⟩)
      · exact Or.inr ⟨l, ⟨h1, by omega⟩, Or.inl hx⟩
      · exact Or.inr ⟨l, ⟨h1, by omega⟩, Or.inr hx⟩
      · exact Or.inl (Or.inl ⟨i, ⟨by omega, by omega⟩, hx⟩)
  exact good_congr T3 hA hB
end GlobalTheory.WtInterlaceC
