-- Prove2me | Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:42.996484+00:00
-- url     : https://prove2.me/theorems/0eb9891b-383a-5982-8140-eb26a06cecfb
-- title:
--   Not Mem Sq Of Ramification Idx
-- statement:
--   Definitions and structural lemmas for Not Mem Sq Of Ramification Idx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_ec.hex_63.Thm_Formalism_L2_Host_isPsi_one
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_9c.hex_a1.Thm_GlobalTheory_Mem_Chr_isTwist_one
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_45.hex_cb.Thm_GlobalTheory_Mem_Top_TwFin_resChar_conj
import Theorems.hex_71.hex_d4.Thm_GlobalTheory_Mem_Top_finite_offSet
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_PtTie_IsSymAct_pow_eq_one
import Theorems.hex_6e.hex_6d.Thm_GlobalTheory_PtTie_IsTransPull_pow_eq_one
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4f.hex_20.Thm_GlobalTheory_RingCls_pow_eq_one
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_14.hex_a3.Thm_P2M_Formalism_BasicNotions_Examples__PlacesToy_mem_conjW_pow_c73c9fbba4a3
import Theorems.hex_dc.hex_9a.Thm_P2M_Formalism_BasicNotions_Examples__PlacesToy_prime_mem_unique_e91ad699f71a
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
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
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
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


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
namespace GlobalTheory.Mem.Top.TwChar
theorem torsionFree_field (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] : Module.IsTorsionFree E Ω := inferInstance
attribute [local instance 10000] torsionFree_field
section Roots
variable {O : Type} [CommRing O] [IsDomain O] {n : ℕ}
def rootIso [NeZero n] {ζ : O} (h : IsPrimitiveRoot ζ n) : rootsOfUnity n O ≃* rootsOfUnity n ℂ :=
  mulEquivOfCyclicCardEq
    (h.card_rootsOfUnity.trans (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).card_rootsOfUnity.symm)
variable {Γ : Type} [Group Γ]
def cxChar (ι : rootsOfUnity n O ≃* rootsOfUnity n ℂ) (ψ : Γ →* Oˣ) (h : ∀ g, ψ g ∈ rootsOfUnity n O) : Γ →* ℂˣ :=
  (rootsOfUnity n ℂ).subtype.comp (ι.toMonoidHom.comp (ψ.codRestrict _ h))
variable (ι : rootsOfUnity n O ≃* rootsOfUnity n ℂ) (ψ : Γ →* Oˣ) (h : ∀ g, ψ g ∈ rootsOfUnity n O)
omit [IsDomain O] in
theorem cxChar_apply (g : Γ) : cxChar ι ψ h g = (ι ⟨ψ g, h g⟩ : ℂˣ) := rfl
omit [IsDomain O] in
theorem cxChar_eq_one (g : Γ) : cxChar ι ψ h g = 1 ↔ ψ g = 1 := by
  rw [cxChar_apply, OneMemClass.coe_eq_one, map_eq_one_iff _ ι.injective, Subtype.ext_iff]
  rfl
end Roots
section Pick
variable {D : D7} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {i : D.ntw.Tw} {A Q : Finset (PlE D.host)} {k : ℕ}
  {ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ}
abbrev RootIso (D : D7) (i : D.ntw.Tw) (k : ℕ) : Type :=
  rootsOfUnity (D.ntw.l i ^ k) (D.ntw.Ok i k) ≃* rootsOfUnity (D.ntw.l i ^ k) ℂ
def rootIsoAt (D : D7) (i : D.ntw.Tw) (k : ℕ) : RootIso D i k :=
  haveI : NeZero (D.ntw.l i ^ k) := ⟨pow_ne_zero _ (D.ntw.lPrime i).out.ne_zero⟩
  rootIso (D.ntw.zk_prim i k)
theorem pick_mem (h : BlochKatoReduction.Gen.PsiOk i A Q k ψ) (g : G D.host.E D.nd.Om) :
    ψ.comp (D.ntw.art i Q) g ∈ rootsOfUnity (D.ntw.l i ^ k) (D.ntw.Ok i k) :=
  (Subgroup.zpowers_le.2 (Units.ext (D.ntw.zk_prim i k).pow_eq_one)) (h.2.2.2.2.2.1 g)
def pickGal (h : BlochKatoReduction.Gen.PsiOk i A Q k ψ) (ι : RootIso D i k) : G D.host.E D.nd.Om →* ℂˣ :=
  cxChar ι (ψ.comp (D.ntw.art i Q)) (pick_mem h)
theorem isOpen_ker_pickGal (h : BlochKatoReduction.Gen.PsiOk i A Q k ψ) (ι : RootIso D i k) :
    IsOpen ((pickGal h ι).ker : Set (G D.host.E D.nd.Om)) := by
  convert h.2.2.2.1 using 1
  ext g
  exact cxChar_eq_one _ _ _ g
def pickChar (ha : IsGlobalArtin art) (h : BlochKatoReduction.Gen.PsiOk i A Q k ψ) (ι : RootIso D i k) : HChar D.host.E :=
  heckeOf ha (pickGal h ι) (isOpen_ker_pickGal h ι)
def ReadsPick (art : Ideles D.host.E →* Gab D.host.E D.nd.Om) (i : D.ntw.Tw) (Q : Finset (PlE D.host)) (k : ℕ)
    (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ) (ι : RootIso D i k) (χ : HChar D.host.E) : Prop :=
  ∀ (x : Ideles D.host.E) (σ : G D.host.E D.nd.Om), art x = toAb D.host.E D.nd.Om σ →
    ∃ u : rootsOfUnity (D.ntw.l i ^ k) (D.ntw.Ok i k), (u : (D.ntw.Ok i k)ˣ) = ψ (D.ntw.art i Q σ) ∧ χ.1 x = ι u
def FrobPick (i : D.ntw.Tw) (Q : Finset (PlE D.host)) (k : ℕ)
    (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ) (ι : RootIso D i k) (χ : HChar D.host.E) : Prop :=
  ∀ v, v ∉ Q → ∀ A' : ValuationSubring D.nd.Om, IsPlaceOver A' v → ∀ σ : G D.host.E D.nd.Om,
    IsFrob (F := D.host.E) A' (normV v) σ →
    ∃ u : rootsOfUnity (D.ntw.l i ^ k) (D.ntw.Ok i k), (u : (D.ntw.Ok i k)ˣ) = ψ (D.ntw.art i Q σ) ∧
      χ.val v = ((ι u : rootsOfUnity (D.ntw.l i ^ k) ℂ) : ℂˣ)⁻¹
end Pick
section Enlarge
variable {B B' : Base}
def incl (h : Enl B B') : B.LL →+* B'.LL :=
  (B'.embLL.rangeRestrictFieldEquiv.symm : B'.embLL.fieldRange →+* B'.LL).comp
    (B.embLL.codRestrict B'.embLL.fieldRange fun x => h.2.2.2 ⟨x, rfl⟩)
theorem embLL_incl (h : Enl B B') (x : B.LL) : B'.embLL (incl h x) = B.embLL x :=
  congrArg Subtype.val (B'.embLL.rangeRestrictFieldEquiv.apply_symm_apply ⟨B.embLL x, h.2.2.2 ⟨x, rfl⟩⟩)
theorem incl_star (h : Enl B B') (x : B.LL) : incl h (star x) = star (incl h x) :=
  B'.embLL.injective (by rw [B'.starLL_cx, embLL_incl, embLL_incl, B.starLL_cx])
def plUnder (h : Enl B B') (w : B'.places.Pl) : B.places.Pl where
  asIdeal := Ideal.comap (RingOfIntegers.mapRingHom (incl h)) (w : HeightOneSpectrum (𝓞 B'.LL)).asIdeal
  isPrime := haveI := (w : HeightOneSpectrum (𝓞 B'.LL)).isPrime; Ideal.comap_isPrime _ _
  ne_bot := fun e => by
    have h1 : ((Examples₂.PlacesToy.resCharW w : ℕ) : 𝓞 B.LL) ∈
        Ideal.comap (RingOfIntegers.mapRingHom (incl h)) (w : HeightOneSpectrum (𝓞 B'.LL)).asIdeal := by
      rw [Ideal.mem_comap, map_natCast]
      exact Examples₂.PlacesToy.resCharW_mem w
    rw [e, Ideal.mem_bot] at h1
    exact (Examples₂.PlacesToy.resCharW_prime w).ne_zero (by exact_mod_cast h1)
theorem mem_plUnder (h : Enl B B') (w : B'.places.Pl) (x : 𝓞 B.LL) :
    x ∈ HeightOneSpectrum.asIdeal (plUnder h w) ↔ RingOfIntegers.mapRingHom (incl h) x ∈ HeightOneSpectrum.asIdeal w := Iff.rfl
theorem resChar_plUnder (h : Enl B B') (w : B'.places.Pl) : B.places.resChar (plUnder h w) = B'.places.resChar w :=
  Examples₂.PlacesToy.prime_mem_unique (plUnder h w) (Examples₂.PlacesToy.resCharW_prime _) (Examples₂.PlacesToy.resCharW_prime _)
    (Examples₂.PlacesToy.resCharW_mem _) (by rw [mem_plUnder, map_natCast]; exact Examples₂.PlacesToy.resCharW_mem w)
theorem plUnder_conj (h : Enl B B') (w : B'.places.Pl) : plUnder h (B'.places.conj w) = B.places.conj (plUnder h w) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  have h1 := Examples₂.PlacesToy.mem_conjW_pow (K := B'.LL) w (RingOfIntegers.mapRingHom (incl h) x) 1
  have h2 := Examples₂.PlacesToy.mem_conjW_pow (K := B.LL) (plUnder h w) x 1
  simp only [pow_one] at h1 h2
  have e : RingOfIntegers.mapRingHom (incl h) (Examples₂.PlacesToy.starO x) =
      Examples₂.PlacesToy.starO (RingOfIntegers.mapRingHom (incl h) x) := RingOfIntegers.ext (incl_star h x)
  exact h1.trans (by rw [← e]; exact h2.symm)
def tr {P P' : Pre} (e : P' = P) (F : Pre → Type) (x : F P) : F P' := cast (congrArg F e.symm) x
def TwProp (P : Pre) (l k : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 P.host.E))) (χ : HChar P.host.E) : Prop :=
  IsPsi (H := P.host) l Q χ ∧ χ.OrderDvd (l ^ k) ∧ Chr.IsTwist P.host (offSet P) χ ∧ ∀ v ∈ Q, ((l : ℕ) : 𝓞 P.host.E) ∉ v.asIdeal
theorem TwProp.tr {P P' : Pre} (e : P' = P) {l k : ℕ} {Q : Finset (HeightOneSpectrum (𝓞 P.host.E))} {χ : HChar P.host.E}
    (h : TwProp P l k Q χ) :
    TwProp P' l k (tr e (fun P => Finset (HeightOneSpectrum (𝓞 P.host.E))) Q) (tr e (fun P => HChar P.host.E) χ) := by
  subst e
  exact h
theorem twProp (T : TwDat B) (w : B.places.Pl) : TwProp B.toPre (B.places.resChar w) (T.k w) (T.Q w) (T.psi w) :=
  ⟨T.psi_is w, T.psi_ord w, T.psi_tw w, T.Q_l w⟩
theorem tr_one {P P' : Pre} (e : P' = P) : tr e (fun P => HChar P.host.E) 1 = 1 := by
  subst e
  rfl
def pull (h : Enl B B') (T : TwDat B) : TwDat B' where
  pl := T.pl
  Q w := tr h.1 (fun P => Finset (HeightOneSpectrum (𝓞 P.host.E))) (T.Q (plUnder h w))
  k w := T.k (plUnder h w)
  psi w := tr h.1 (fun P => HChar P.host.E) (T.psi (plUnder h w))
  psi_is w := resChar_plUnder h w ▸ ((twProp T (plUnder h w)).tr h.1).1
  psi_ord w := resChar_plUnder h w ▸ ((twProp T (plUnder h w)).tr h.1).2.1
  psi_tw w := ((twProp T (plUnder h w)).tr h.1).2.2.1
  Q_l w := resChar_plUnder h w ▸ ((twProp T (plUnder h w)).tr h.1).2.2.2
  off w hw := by
    obtain ⟨h1, h2⟩ := T.off (plUnder h w) (by rwa [resChar_plUnder])
    exact ⟨by rw [h1, tr_one], h2⟩
  conj w := by
    rw [plUnder_conj, (T.conj _).1, (T.conj _).2]
    exact ⟨rfl, rfl⟩
end Enlarge
section Data
def ofFamily (B : Base) (pl : Finset ℕ) {I : Type} (s : B.places.Pl → I) (Q : I → Finset (HeightOneSpectrum (𝓞 B.host.E)))
    (k : I → ℕ) (χ : I → HChar B.host.E)
    (h : ∀ w, B.places.resChar w ∈ pl → TwProp B.toPre (B.places.resChar w) (k (s w)) (Q (s w)) (χ (s w)))
    (hs : ∀ w, B.places.resChar w ∈ pl → s (B.places.conj w) = s w) : TwDat B where
  pl := pl
  Q w := if B.places.resChar w ∈ pl then Q (s w) else ∅
  k w := if B.places.resChar w ∈ pl then k (s w) else 0
  psi w := if B.places.resChar w ∈ pl then χ (s w) else 1
  psi_is w := by
    split_ifs with hw
    exacts [(h w hw).1, isPsi_one _]
  psi_ord w := by
    split_ifs with hw
    exacts [(h w hw).2.1, one_pow _]
  psi_tw w := by
    split_ifs with hw
    exacts [(h w hw).2.2.1, Chr.isTwist_one _ _]
  Q_l w := by
    split_ifs with hw
    exacts [(h w hw).2.2.2, fun _ h => absurd h (Finset.notMem_empty _)]
  off w hw := ⟨if_neg hw, if_neg hw⟩
  conj w := by
    rw [TwFin.resChar_conj]
    split_ifs with hw
    exacts [by rw [hs w hw]; exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
open Classical in

def avoidPlaces (P : Pre) (s : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 P.host.E)) :=
  (((finite_offSet P).union s.finite_toSet).inter_of_left {p | p.Prime}).toFinset.attach.biUnion fun p =>
    (placesOver_finite_av P.host.E p.1 (((Set.Finite.mem_toFinset _).1 p.2).2.ne_zero)).toFinset
end Data
open Classical in

def settingChar {D : D7} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} (ha : IsGlobalArtin art)
    (A Q : D.ntw.Tw → Finset (PlE D.host)) (k : D.ntw.Tw → ℕ) (ψ : ∀ i, D.ntw.RCG i (Q i) →* (D.ntw.Ok i (k i))ˣ)
    (ι : ∀ i, RootIso D i (k i)) (i : D.ntw.Tw) : HChar D.host.E :=
  if h : BlochKatoReduction.Gen.PsiOk i (A i) (Q i) (k i) (ψ i) then pickChar ha h (ι i) else 1
open Classical in

def ofFamilyOn (B : Base) (pl : Finset ℕ) (Wt : Set B.places.Pl) (hsub : ∀ w ∈ Wt, B.places.resChar w ∈ pl)
    (hc : ∀ w, B.places.conj w ∈ Wt ↔ w ∈ Wt) {I : Type} (s : B.places.Pl → I)
    (Q : I → Finset (HeightOneSpectrum (𝓞 B.host.E))) (k : I → ℕ) (χ : I → HChar B.host.E)
    (h : ∀ w ∈ Wt, TwProp B.toPre (B.places.resChar w) (k (s w)) (Q (s w)) (χ (s w)))
    (hs : ∀ w ∈ Wt, s (B.places.conj w) = s w) : TwDat B where
  pl := pl
  Q w := if w ∈ Wt then Q (s w) else ∅
  k w := if w ∈ Wt then k (s w) else 0
  psi w := if w ∈ Wt then χ (s w) else 1
  psi_is w := by
    split_ifs with hw
    exacts [(h w hw).1, isPsi_one _]
  psi_ord w := by
    split_ifs with hw
    exacts [(h w hw).2.1, one_pow _]
  psi_tw w := by
    split_ifs with hw
    exacts [(h w hw).2.2.1, Chr.isTwist_one _ _]
  Q_l w := by
    split_ifs with hw
    exacts [(h w hw).2.2.2, fun _ h => absurd h (Finset.notMem_empty _)]
  off w hw := ⟨if_neg fun h => hw (hsub w h), if_neg fun h => hw (hsub w h)⟩
  conj w := by
    by_cases hw : w ∈ Wt
    · have hw' := (hc w).2 hw
      simp only [if_pos hw, if_pos hw', hs w hw, and_self]
    · have hw' := mt (hc w).1 hw
      simp only [if_neg hw, if_neg hw', and_self]
end GlobalTheory.Mem.Top.TwChar
end


