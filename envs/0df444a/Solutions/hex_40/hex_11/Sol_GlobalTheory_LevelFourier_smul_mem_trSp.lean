-- Prove2me | solution 1 for GlobalTheory.LevelFourier.smul_mem_trSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:53:16.87004+00:00
-- url     : https://prove2.me/submissions/26d25020-8ade-4a1f-b9c0-46501d41d150

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_56.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerImagesOrthogonalDisjointSplitSupport
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumPairUniformLevelBound
import Theorems.hex_3e.hex_ba.Thm_GlobalTheory_LevelFourier_charSum
import Theorems.hex_ba.hex_e5.Thm_GlobalTheory_LevelFourier_char_sum
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_LevelFourier_gens
import Theorems.hex_bc.hex_da.Thm_GlobalTheory_LevelFourier_root_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3f.hex_4e.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_charSum
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a5.hex_56.Thm_GlobalTheory_BadOrth_finCosets
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_67.hex_a6.Thm_GlobalTheory_DatumFourier_thetaAt_eq_sum
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_36.hex_de.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_mem_of_dual
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_PlaceModel_mem_of_dual
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_PlaceModel_symplO_add_left
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_PlaceModel_symplO_add_right
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelFourier
set_option maxHeartbeats 4000000
namespace GlobalTheory.LevelFourier
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (sW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (f₀ : WO V W → ℂ), VacPair ψ θ V W χV χW om ΛV ΛW sW f₀ → ∃ K : ℕ, ∀ (M : ℕ) (e : AE D) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (O : Subring ℂ) (Φ φ : WO V W → ℂ), M ≠ 0 → Nat.Coprime M (GlobalTheory.Tow.badN D) → IsIdemSum e P → (∀ PP ∈ P, ((M : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) → zeta M ∈ O → GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries.IsLevelFn (cA D e) (latO V W ΛV ΛW fun _ => True) M Φ → (∀ x, Φ x ∈ O) → IsThetaAt ψ (symplO V W) (heisO ψ V W) (cA D e) (latO V W ΛV ΛW fun _ => True) 1 f₀ Φ φ → ((M : ℂ) ^ K) • φ ∈ trSp ψ V W ΛV ΛW f₀ e M O := by
  intro D ψ θ V W χV χW om ΛV ΛW sW f₀ hP
  obtain ⟨-, -, -, -, hSV, hSW, -, -, hvac⟩ := hP
  have hψ : IsStdChar D ψ (-1) := hvac.1
  have hdual := (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ V W ΛV ΛW hψ hSV hSW).1
  set Λ := latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True with hΛ
  obtain ⟨K, g, hgΛ, hgen⟩ := gens D V W ΛV ΛW hSV.1.fg hSW.1.fg
  refine ⟨K, fun M e P O Φ φ hM _ he _ hz hlev hO hθ => ?_⟩
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hoe := GlobalTheory.PlaceModelSum.isOrthSum_of_isIdemSum he
  have hoc := hoe.conj
  have hee : e * e = e := hoe.idem
  have hcc : cA D e * cA D e = cA D e := hoc.idem
  have half' : ∀ {a : AE D} {u : WO V W}, IsHalf a u ↔ a • u = u := fun {a u} =>
    (GlobalTheory.PlaceModel.isHalf_iff V W).trans (GlobalTheory.PlaceModel.mem_half V W)
  let r : AE D := algebraMap D.host.F (AE D) ((M : D.host.F)⁻¹)
  have hrk : r * (M : AE D) = 1 := by
    rw [← map_natCast (algebraMap D.host.F (AE D)) M, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM), map_one]
  have hcr : cA D r = r := by
    have h1 : cA D r * (M : AE D) = 1 := by rw [← map_natCast (cA D) M, ← map_mul, hrk, map_one]
    calc cA D r = cA D r * ((M : AE D) * r) := by rw [mul_comm (M : AE D) r, hrk, mul_one]
      _ = r := by rw [← mul_assoc, h1, one_mul]
  have hnat : ∀ z : WO V W, M • z = (M : AE D) • z := fun z => (Nat.cast_smul_eq_nsmul (AE D) M z).symm
  have hkrz : ∀ z : WO V W, M • (r • z) = z := fun z => by rw [hnat, smul_smul, mul_comm, hrk, one_smul]
  let h : Fin K → WO V W := fun i => r • (e • g i)
  let y : (Fin K → Fin M) → WO V W := fun c => ∑ i, (c i : ℕ) • h i
  have heh : ∀ i, e • h i = h i := fun i => by
    simp only [h]; rw [smul_comm e r, smul_smul e e, hee]
  have hye : ∀ c, IsHalf e (y c) := fun c => half'.2 (by
    simp only [y]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_comm, heh])
  have hMh : ∀ i, M • h i = e • g i := fun i => hkrz _
  have heg : ∀ i, e • g i ∈ Λ := fun i => GlobalTheory.PlaceModelSum.idem_smul_latO hee (hgΛ i)
  have hMy : ∀ c, M • y c ∈ Λ := fun c => by
    simp only [y]; rw [Finset.smul_sum]
    exact sum_mem fun i _ => by rw [smul_comm, hMh]; exact AddSubgroup.nsmul_mem _ (heg i) _

  have hprod : ∀ t c, ψ (symplO V W t (y c)) = ∏ i, ψ (symplO V W t (h i)) ^ (c i : ℕ) := fun t c => by
    let F := AddMonoidHom.mk' (symplO V W t) (GlobalTheory.PlaceModel.symplO_add_right V W t)
    change ψ (F (y c)) = ∏ i, ψ (F (h i)) ^ (c i : ℕ)
    simp only [y, map_sum, map_nsmul, char_sum, AddChar.map_nsmul_eq_pow]
  have hroot : ∀ t ∈ Λ, ∀ i, ψ (symplO V W t (h i)) ^ M = 1 := fun t ht i =>
    (root_mem hψ hSV hSW hM (O := ⊤) (Subring.mem_top _) ht (by rw [hMh]; exact heg i)).1

  have hdualT : ∀ t ∈ Λ, IsHalf (cA D e) t → (∀ i, ψ (symplO V W t (h i)) = 1) →
      ∃ u ∈ Λ, IsHalf (cA D e) u ∧ t = M • u := by
    intro t ht hth hall
    have hx : r • t ∈ GlobalTheory.PlaceModel.half V W (cA D e) := by
      rw [GlobalTheory.PlaceModel.mem_half, smul_comm, half'.1 hth]
    have hmem := hoc.mem_of_dual hdual (r • t) hx (fun z hz => by
      obtain ⟨hzΛ, hzh⟩ := AddSubgroup.mem_inf.1 hz
      rw [GlobalTheory.LatVac.cA_cA, GlobalTheory.PlaceModel.mem_half] at hzh
      obtain ⟨n, u, hu, hzn⟩ := hgen M hMpos z hzΛ
      let ρ : WO V W →+ WO V W :=
        (DistribMulAction.toAddMonoidHom _ r).comp (DistribMulAction.toAddMonoidHom _ e)
      have hρ : r • z = ∑ i, n i • h i + e • u := by
        have e1 : r • z = ρ z := by
          simp only [ρ, AddMonoidHom.comp_apply, DistribMulAction.toAddMonoidHom_apply, hzh]
        rw [e1, hzn, map_add, map_sum, map_nsmul]
        simp only [map_zsmul]
        congr 1
        exact hkrz (e • u)
      rw [GlobalTheory.PlaceModel.symplO_smul, hcr, hρ]
      let F := AddMonoidHom.mk' (symplO V W t) (GlobalTheory.PlaceModel.symplO_add_right V W t)
      change ψ (F _) = 1
      rw [map_add, AddChar.map_add_eq_mul, map_sum, char_sum]
      simp only [map_zsmul, AddChar.map_zsmul_eq_zpow]
      change (∏ i, ψ (symplO V W t (h i)) ^ n i) * ψ (symplO V W t (e • u)) = 1
      rw [Finset.prod_eq_one fun i _ => by rw [hall i, _root_.one_zpow], one_mul]
      exact GlobalTheory.LatVac.char_sympl_eq_one hψ hSV hSW ht (GlobalTheory.PlaceModelSum.idem_smul_latO hee hu))
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 hmem
    exact ⟨r • t, h1, (GlobalTheory.PlaceModel.isHalf_iff V W).2 h2, (hkrz t).symm⟩
  have hconv : ∀ u ∈ Λ, ∀ i, ψ (symplO V W (M • u) (h i)) = 1 := fun u hu i => by
    have a1 : symplO V W (M • u) (h i) = M • symplO V W u (h i) :=
      (AddMonoidHom.mk' (fun x => symplO V W x (h i)) fun x x' =>
        GlobalTheory.PlaceModel.symplO_add_left V W x x' _).map_nsmul M u
    have a2 : symplO V W u (M • h i) = M • symplO V W u (h i) :=
      (AddMonoidHom.mk' (symplO V W u) (GlobalTheory.PlaceModel.symplO_add_right V W u)).map_nsmul M (h i)
    rw [a1, ← a2, hMh]
    exact GlobalTheory.LatVac.char_sympl_eq_one hψ hSV hSW hu (heg i)

  have hA : ∀ t ∈ Λ, IsHalf (cA D e) t → ∑ c, ψ (symplO V W t (y c)) =
      if ∃ u ∈ Λ, IsHalf (cA D e) u ∧ t = M • u then (M : ℂ) ^ K else 0 := by
    intro t ht hth
    simp only [hprod t]
    rw [charSum M K hM _ (hroot t ht)]
    by_cases hc : ∃ u ∈ Λ, IsHalf (cA D e) u ∧ t = M • u
    · rw [if_pos hc, if_pos]
      obtain ⟨u, hu, -, rfl⟩ := hc
      exact hconv u hu
    · rw [if_neg hc, if_neg]
      exact fun hall => hc (hdualT t ht hth hall)

  obtain ⟨C, hCh, hC⟩ := GlobalTheory.BadOrth.finCosets D V W ΛV ΛW hSV hSW (cA D e) hcc M hMpos
  let L : AddSubgroup (WO V W) :=
    AddSubgroup.map (nsmulAddMonoidHom M) (Λ ⊓ GlobalTheory.PlaceModel.half V W (cA D e))
  have memL : ∀ x, x ∈ L ↔ ∃ u ∈ Λ, IsHalf (cA D e) u ∧ x = M • u := fun x => by
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.1 hx
      exact ⟨u, (AddSubgroup.mem_inf.1 hu).1, (GlobalTheory.PlaceModel.isHalf_iff V W).2 (AddSubgroup.mem_inf.1 hu).2, rfl⟩
    · rintro ⟨u, hu, hue, rfl⟩
      exact AddSubgroup.mem_map.2 ⟨u, AddSubgroup.mem_inf.2 ⟨hu, (GlobalTheory.PlaceModel.isHalf_iff V W).1 hue⟩, rfl⟩
  let mkL : WO V W → WO V W ⧸ L := QuotientAddGroup.mk
  have hmkL : ∀ a b, mkL a = mkL b ↔ a - b ∈ L := fun a b => by
    rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]
  let C' := C.filter (· ∈ Λ)
  let Q : Finset (WO V W ⧸ L) := C'.image mkL
  have hrepex : ∀ q ∈ Q, ∃ c ∈ C', mkL c = q := fun q hq => Finset.mem_image.1 hq
  let rep : WO V W ⧸ L → WO V W := fun q => if hq : q ∈ Q then (hrepex q hq).choose else 0
  have hrep : ∀ q ∈ Q, rep q ∈ Λ ∧ IsHalf (cA D e) (rep q) ∧ mkL (rep q) = q := fun q hq => by
    simp only [rep, dif_pos hq]
    obtain ⟨h1, h2⟩ := (hrepex q hq).choose_spec
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    exact ⟨h4, hCh _ h3, h2⟩
  have hcover : ∀ t ∈ Λ, IsHalf (cA D e) t → mkL t ∈ Q := fun t ht hth => by
    obtain ⟨c, hc, u, hu, hue, htc⟩ := hC t hth (AddSubgroup.nsmul_mem _ ht M)
    have hcΛ : c ∈ Λ := by
      rw [show c = t - M • u by rw [htc]; abel]
      exact sub_mem ht (AddSubgroup.nsmul_mem _ hu M)
    refine Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, hcΛ⟩, (hmkL c t).2 ?_⟩
    rw [htc, show c - (c + M • u) = M • (-u) by rw [smul_neg]; abel]
    exact AddSubgroup.mem_map.2 ⟨-u, AddSubgroup.mem_inf.2 ⟨neg_mem hu, neg_mem ((GlobalTheory.PlaceModel.isHalf_iff V W).1 hue)⟩, rfl⟩

  let a : (Fin K → Fin M) → ℂ := fun c =>
    ((M : ℂ) ^ K)⁻¹ * ∑ q ∈ Q, Φ (rep q) * ψ (symplO V W (-(rep q)) (y c))
  have hMK : ((M : ℂ) ^ K) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have hΦ : ∀ t, Φ t = halfInd (cA D e) Λ t * ∑ c, a c * ψ (symplO V W t (y c)) := by
    intro t
    rw [halfInd]
    split_ifs with ht
    · rw [one_mul]
      have hsub : ∀ q c, ψ (symplO V W (t - rep q) (y c)) =
          ψ (symplO V W (-(rep q)) (y c)) * ψ (symplO V W t (y c)) := fun q c => by
        rw [sub_eq_add_neg, add_comm, GlobalTheory.PlaceModel.symplO_add_left, AddChar.map_add_eq_mul]
      have e1 : ∑ c, a c * ψ (symplO V W t (y c)) =
          ((M : ℂ) ^ K)⁻¹ * ∑ q ∈ Q, Φ (rep q) * ∑ c, ψ (symplO V W (t - rep q) (y c)) := by
        simp only [a, hsub, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => by ring
      have e2 : ∀ q ∈ Q, ∑ c, ψ (symplO V W (t - rep q) (y c)) = if mkL t = q then (M : ℂ) ^ K else 0 :=
        fun q hq => by
          obtain ⟨hq1, hq2, hq3⟩ := hrep q hq
          rw [hA _ (sub_mem ht.1 hq1) (half'.2 (by rw [smul_sub, half'.1 ht.2, half'.1 hq2]))]
          refine if_congr ?_ rfl rfl
          rw [← memL, ← hmkL, hq3]
      rw [e1, Finset.sum_congr rfl fun q hq => by rw [e2 q hq, mul_ite, mul_zero], Finset.sum_ite_eq,
        if_pos (hcover t ht.1 ht.2)]
      obtain ⟨-, -, hr3⟩ := hrep (mkL t) (hcover t ht.1 ht.2)
      obtain ⟨w, hw, hwh, hwe⟩ := (memL _).1 ((hmkL _ _).1 hr3)
      have hΦr : Φ (rep (mkL t)) = Φ t := by
        rw [show rep (mkL t) = t + M • w by rw [← hwe]; abel]
        exact hlev.2 w hw hwh t
      rw [hΦr, mul_comm (Φ t), ← mul_assoc, inv_mul_cancel₀ hMK, one_mul]
    · rw [zero_mul]
      by_contra h0
      exact ht ⟨(hlev.1 t h0).1, (hlev.1 t h0).2⟩
  have hY : ∀ c, IsHalf (cA D (cA D e)) (y c) := fun c => by rw [GlobalTheory.LatVac.cA_cA]; exact hye c
  have hφ := GlobalTheory.DatumFourier.thetaAt_eq_sum y a hθ hY hΦ
  have hb : ∀ c, (∑ q ∈ Q, Φ (rep q) * ψ (symplO V W (-(rep q)) (y c))) ∈ O := fun c =>
    sum_mem fun q hq => mul_mem (hO _) (root_mem hψ hSV hSW hM hz (neg_mem (hrep q hq).1) (hMy c)).2
  rw [hφ, Finset.smul_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  have e2 : ((M : ℂ) ^ K) • (a c • heisO ψ V W (y c) f₀) = (⟨_, hb c⟩ : O) • heisO ψ V W (y c) f₀ := by
    rw [smul_smul, Subring.smul_def]
    congr 1
    simp only [a]
    rw [← mul_assoc, mul_inv_cancel₀ hMK, one_mul]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y c, hye c, hMy c, rfl⟩)
end GlobalTheory.LevelFourier
