-- Prove2me | Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:58:17.390509+00:00
-- url     : https://prove2.me/theorems/cfa48833-911d-5ae5-b5c6-52ebb72d836d
-- title:
--   Weak Approximation Finite Place
-- statement:
--   Definitions and structural lemmas for Weak Approximation Finite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/WeakApproximationFinitePlace.lean

import Definitions.hex_84.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_HasLevel
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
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
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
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
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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


set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
namespace PositivityTheory.Rg.Rsw.L
variable {D : D7} {a b c n r t : ℕ}
abbrev Pl (D : D7) : Type := HeightOneSpectrum (𝓞 D.host.F)
abbrev cv (D : D7) (v : Pl D) : AE D →+* Fv D.host.F v ⊗[D.host.F] D.host.E := compFin D.host.F D.host.E v
abbrev mm (x : Mx D a b) (y : Mx D b c) : Mx D a c := HMul.hMul x y
open Classical in

def IsIdem (S : Finset (Pl D)) (e : AE D) : Prop :=
  (∀ w, compInf D.host.F D.host.E w e = 1) ∧ ∀ v, cv D v e = if v ∈ S then 1 else 0
def IntOff (S : Finset (Pl D)) (x : Mx D a b) : Prop := ∀ v ∉ S, ∀ i j, cv D v (x i j) ∈ intLoc D.host.F D.host.E v
open Classical in

def Good (S : Finset (Pl D)) (e : AE D) (Φ : Mx D a b → ℂ) : Prop := ∀ x, Φ x = if IntOff S x then Φ (e • x) else 0
abbrev KOff (D : D7) (n : ℕ) (S : Finset (Pl D)) : Subgroup (G D n) :=
  levelOff D.sp.cm.sig (Jst D n) (stdLattice D.host.E (n + n)) S
abbrev KAt (D : D7) (n : ℕ) (v : Pl D) : Subgroup (G D n) := K D n ⊓ atPts D.sp.cm.sig (Jst D n) {v}
def hermS (D : D7) (n : ℕ) (e : AE D) : AddSubgroup (hermA D n) where
  carrier := {x | e • x.1 = x.1}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_add, smul_add] at *
    rw [hx, hy]
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_neg, smul_neg] at *
    rw [hx]
def IsN (g : G D n) : Prop := ∃ x : Mx D n n, mat g = blk4 1 x 0 1
def IsM (g : G D n) : Prop := ∃ x : GL (Fin n) (AE D), mat g = blk4 x.1 0 0 (adj (x⁻¹).1)
def IsW (g : G D n) : Prop := mat g = blk4 0 1 (-1) 0
def jn (hn : r + t = n) (x : Mx D a r) (v : Mx D a t) : Mx D a n :=
  (Matrix.fromCols x v).submatrix id (finSumFinEquiv.trans (finCongr hn)).symm
def ip (V : HSp D) (x : Mx D V.rank a) (y : Mx D V.rank b) : Mx D a b := mm (adj x) (mm (gA V) y)
def yv (V : HSp D) (b₀ : HermE D r) (z : Mx D V.rank r × Mx D V.rank t) : Mx D r t := mm (rat b₀.1⁻¹) (ip V z.1 z.2)
def qv (V : HSp D) (b₀ : HermE D r) (z : Mx D V.rank r × Mx D V.rank t) : Mx D t t :=
  ip V z.2 z.2 - pr b₀ (yv V b₀ z) (yv V b₀ z)
def Free (e : AE D) (z : Mx D a r × Mx D a t) : Prop :=
  ∃ (L₁ : Mx D r a) (L₂ : Mx D t a), mm L₁ z.1 = e • 1 ∧ mm L₁ z.2 = 0 ∧ mm L₂ z.1 = 0 ∧ mm L₂ z.2 = e • 1
structure IsOrb (V : HSp D) (b₀ : HermE D r) (e : AE D) (ν : Measure (Mx D V.rank r × Mx D V.rank t)) : Prop where
  fin : IsFiniteMeasureOnCompacts ν
  supp : ν {z | ¬ (e • z.1 = z.1 ∧ e • z.2 = z.2 ∧ ip V z.1 z.1 = e • rat b₀.1 ∧ qv V b₀ z = 0)} = 0
  invU : ∀ h : GA D V, e • (mt V h - 1) = mt V h - 1 → ν.map (fun z => (mm (mt V h) z.1, mm (mt V h) z.2)) = ν
  invS : ∀ y : Mx D r t, e • y = y → ν.map (fun z => (z.1, z.2 + mm z.1 y)) = ν
  cov : ∀ g : GL (Fin t) (AE D), e • (g.1 - 1) = g.1 - 1 →
    ν.map (fun z => (z.1, mm z.2 g.1)) = ((absA D (Matrix.GeneralLinearGroup.det g))⁻¹ ^ (r + t) : ℝ≥0) • ν
structure Stg {B W : HSp D} (d : HypDec B W t) (hn : W.rank + t = n) (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle)
    (θ : InfFam D) (μB : Measure (Mx D B.rank n)) (μW : Measure (Mx D W.rank n))
    (ωB : G D n →* Module.End ℂ (schwartzA θ B.rank n)) (ωW : G D n →* Module.End ℂ (schwartzA θ W.rank n)) : Prop where
  big : W.rank + 2 < 2 * t
  lt : W.rank < t
  pos : 1 ≤ W.rank
  hψ : IsCharAF D.host.F ψ
  hχ : IsHeckeChar D χ
  hη : ResEta D χ W.rank
  hθ : IsInfFam θ
  hμB : ∃ 𝓕, IsCovolOne (ratMx D B.rank n) μB 𝓕
  hμW : ∃ 𝓕, IsCovolOne (ratMx D W.rank n) μW 𝓕
  hB : IsWeilSch ψ χ θ B μB ωB
  hW : IsWeilSch ψ χ θ W μW ωW
structure IkD {B W : HSp D} (d : HypDec B W t) (n : ℕ) where
  l : Lvl B
  good : l.Good
  νK : Measure l.K
  haarK : νK.IsHaarMeasure
  probK : IsProbabilityMeasure νK
  μ₁ : Measure (Mx D t n)
  cov₁ : ∃ 𝓕, IsCovolOne (ratMx D t n) μ₁ 𝓕
  m : Measure (GA D W)
  haar : m.IsHaarMeasure
def ikp {B W : HSp D} {d : HypDec B W t} (I : IkD d n) (Φ : Mx D B.rank n → ℂ) : Mx D W.rank n → ℂ :=
  ikS d I.μ₁ (projS I.νK Φ)
def orb (W : HSp D) (m : Measure (GA D W)) (Ψ : Mx D W.rank n → ℂ) (x : Matrix (Fin W.rank) (Fin n) D.host.E) : ℂ :=
  ∫ h, Ψ (mm (mt W h⁻¹) (rat x)) ∂m
def ext0 (hn : r + t = n) (x₀ : Matrix (Fin a) (Fin r) D.host.E) : Matrix (Fin a) (Fin n) D.host.E :=
  (Matrix.fromCols x₀ (0 : Matrix (Fin a) (Fin t) D.host.E)).submatrix id (finSumFinEquiv.trans (finCongr hn)).symm
def pch (ψ : AddChar (AF D.host.F) ℂ) (x T : Mx D n n) : ℂ := ψ (halfTr (Matrix.trace (mm x T)))
structure Cut (D : D7) (n : ℕ) (v : Pl D) where
  s : Finset (hermA D n)
  co : hermA D n → ℂ
  inf : ∀ x ∈ s, ∀ w i j, compInf D.host.F D.host.E w (x.1 i j) = 0
  off : ∀ x ∈ s, ∀ v' ≠ v, ∀ i j, cv D v' (x.1 i j) = 0
def cutF {v : Pl D} (ψ : AddChar (AF D.host.F) ℂ) (C : Cut D n v) (T : Mx D n n) : ℂ := ∑ x ∈ C.s, C.co x * pch ψ x.1 T
def cutR {v : Pl D} (nb : hermA D n → G D n) (C : Cut D n v) (F : G D n → ℂ) (g : G D n) : ℂ :=
  ∑ x ∈ C.s, C.co x * F (g * nb x)
def IntAt (v : Pl D) (x : hermA D n) : Prop :=
  (∀ w i j, compInf D.host.F D.host.E w (x.1 i j) = 0) ∧ (∀ v' ≠ v, ∀ i j, cv D v' (x.1 i j) = 0) ∧
    ∀ i j, cv D v (x.1 i j) ∈ intLoc D.host.F D.host.E v
def Cut.Kills {v : Pl D} (ψ : AddChar (AF D.host.F) ℂ) (C : Cut D n v) (r : ℕ) : Prop :=
  ∀ β : HermE D n, β.1.rank < r → (∀ x : hermA D n, IntAt v x → pch ψ x.1 (rat β.1) = 1) → cutF ψ C (rat β.1) = 0
def IdemEx : Prop := ∀ (D : D7) (S : Finset (Pl D)), (∃ e, IsIdem S e) ∧ ∀ e, IsIdem S e → e * e = e ∧ cA D e = e
def GoodEv : Prop := ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (a b : ℕ), ∀ Φ ∈ schwartzA θ a b,
  ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ e, IsIdem S e → Good S e Φ
def BumpEx : Prop := ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (a b : ℕ) (S : Finset (Pl D)) (e : AE D), IsIdem S e →
  ∀ C : Set (Mx D a b), IsCompact C → (∀ x ∈ C, IntOff S x) → ∃ η : Fin a → Mx D 1 b → ℂ,
    ∀ i, η i ∈ schwartzA θ 1 b ∧ HasCompactSupport (η i) ∧ Good S e (η i) ∧ (∀ y, 0 ≤ (η i y).re ∧ (η i y).re ≤ 1 ∧ (η i y).im = 0) ∧
      ∀ x ∈ C, η i (x.submatrix (fun _ => i) id) = 1
def Major : Prop := ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (a b : ℕ) (S : Finset (Pl D)) (e : AE D), IsIdem S e →
  ∀ Φ ∈ schwartzA θ a b, Good S e Φ → ∃ Φ₀ ∈ schwartzA θ a b, Good S e Φ₀ ∧ (∀ x, 0 ≤ (Φ₀ x).re ∧ (Φ₀ x).im = 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Φ₁ ∈ schwartzA θ a b, Good S e Φ₁ ∧ HasCompactSupport Φ₁ ∧ ∀ x, ‖Φ x - Φ₁ x‖ ≤ ε * (Φ₀ x).re
def GenG : Prop := ∀ (D : D7) (n : ℕ) (A : Set (G D n)), IsClosed A → 1 ∈ A →
  (∀ g, IsN g ∨ IsM g ∨ IsW g → ∀ x ∈ A, g * x ∈ A) → A = Set.univ
def GenK : Prop := ∀ (D : D7) (n : ℕ), ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ A : Set (G D n), IsClosed A → 1 ∈ A →
  (∀ g ∈ KOff D n S, (IsN g ∨ IsM g ∨ ∃ w u, IsW w ∧ IsN u ∧ u ∈ KOff D n S ∧ g = w * u * w⁻¹) → ∀ x ∈ A, g * x ∈ A) →
  (KOff D n S : Set (G D n)) ⊆ A
def WMaj : Prop := ∀ (D : D7) (n : ℕ) (V : HSp D) ψ, IsCharAF D.host.F ψ → ∀ χ, IsHeckeChar D χ → ResEta D χ V.rank →
  ∀ θ, IsInfFam θ → ∀ μ, (∃ 𝓕, IsCovolOne (ratMx D V.rank n) μ 𝓕) → ∀ ω, IsWeilSch ψ χ θ V μ ω → ∀ Φ : schwartzA θ V.rank n,
    Continuous (fun u : G D n × Mx D V.rank n => (ω u.1 Φ).1 u.2) ∧
    ∀ C : Set (G D n), IsCompact C → ∃ M ∈ schwartzA θ V.rank n, ∀ g ∈ C, ∀ x, ‖(ω g Φ).1 x‖ ≤ ‖M x‖
def FixW : Prop := ∀ (D : D7) (n : ℕ) (V : HSp D) ψ, IsCharAF D.host.F ψ → ∀ χ, IsHeckeChar D χ → ResEta D χ V.rank →
  ∀ θ, IsInfFam θ → ∀ μ, (∃ 𝓕, IsCovolOne (ratMx D V.rank n) μ 𝓕) → ∀ ω, IsWeilSch ψ χ θ V μ ω →
    ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ e, IsIdem S e → ∀ Φ : schwartzA θ V.rank n, Good S e Φ.1 → ∀ u ∈ KOff D n S, ω u Φ = Φ
def FixTh : Prop := ∀ (D : D7) (ρ p : ℕ) (m : Meas D ρ p) ψ, IsCharAF D.host.F ψ → ∀ χ, IsHeckeChar D χ → ∀ θ, IsInfFam θ →
  ∀ b₀ : HermE D ρ, b₀.1.det ≠ 0 →
    ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ e, IsIdem S e → ∀ Ω, IsTh ψ χ θ b₀ m.μ Ω → Good S e (Ω 1) → ∀ u ∈ KOff D p S, ∀ h, Ω (h * u) = Ω h
def ThProd : Prop := ∀ (D : D7) (ρ p : ℕ) (m : Meas D ρ p) ψ, IsCharAF D.host.F ψ → ∀ b₀ : HermE D ρ, IsDiagInv b₀ →
  ∀ χ, IsHeckeChar D χ → ResEta D χ ρ → 1 ≤ ρ → ∀ θ, IsInfFam θ → ∀ η : Fin ρ → Mx D 1 p → ℂ, (∀ i, η i ∈ schwartzA θ 1 p) →
    ∃ Ω, IsTh ψ χ θ b₀ m.μ Ω ∧ ∀ y, Ω 1 y = ∏ i, η i (y.submatrix (fun _ => i) id)
def RowTotal : Prop := ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (ρ p : ℕ) (μ : Measure (Mx D ρ p)), μ.IsAddHaarMeasure →
  ∀ u : Mx D ρ p → ℂ, Continuous u → (∀ η : Fin ρ → Mx D 1 p → ℂ, (∀ i, η i ∈ schwartzA θ 1 p ∧ HasCompactSupport (η i)) →
    ∫ y, u y * conj (∏ i, η i (y.submatrix (fun _ => i) id)) ∂μ = 0) → u = 0
def MuCell : Prop := ∀ (D : D7) (p : ℕ) (mu : (G D p → ℂ) → ℂ), IsResMu mu → ∀ nb, IsNMap nb → ∀ w, IsW w →
  ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ e, IsIdem S e → ∀ lam : Measure (hermS D p e), lam.IsAddHaarMeasure →
    (∀ f, IsRho f → (∀ u ∈ KOff D p S, ∀ g, f (g * u) = f g) → mu f = 0) ∨
    ∃ c : ℝ, 0 < c ∧ ∀ f, IsRho f → (∀ u ∈ KOff D p S, ∀ g, f (g * u) = f g) →
      Integrable (fun x : hermS D p e => f (w * nb x.1)) lam ∧ mu f = c * ∫ x, f (w * nb x.1) ∂lam
structure IsFib (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V : HSp D) (b₀ : HermE D r) (μ : Measure (Mx D V.rank r))
    (lam : Measure (hermA D r)) (fib : Measure (Mx D V.rank r)) : Prop where
  fin : IsFiniteMeasureOnCompacts fib
  supp : fib {x | ip V x x ≠ rat b₀.1} = 0
  inv : ∀ h : GA D V, fib.map (fun x => mm (mt V h) x) = fib
  int : ∀ φ ∈ schwartzA θ V.rank r, Integrable φ fib ∧ W ψ V μ lam φ b₀ = ∫ x, φ x ∂fib
def FibEx : Prop := ∀ (D : D7) (r : ℕ) (V : HSp D), 2 * r < V.rank → ∀ ψ, IsCharAF D.host.F ψ → ∀ θ, IsInfFam θ →
  ∀ μ, (∃ 𝓕, IsCovolOne (ratMx D V.rank r) μ 𝓕) → ∀ lam, (∃ 𝓖, IsCovolOneH lam 𝓖) → ∀ b₀ : HermE D r, b₀.1.det ≠ 0 →
    ∃ fib, IsFib ψ θ V b₀ μ lam fib
def PartFT : Prop := ∀ (D : D7) (n r t : ℕ) (hn : r + t = n) (M : Maps D hn) (V : HSp D) ψ, IsCharAF D.host.F ψ →
  ∀ χ, IsHeckeChar D χ → ResEta D χ V.rank → ∀ θ, IsInfFam θ → ∀ μ, (∃ 𝓕, IsCovolOne (ratMx D V.rank n) μ 𝓕) →
  ∀ ω, IsWeilSch ψ χ θ V μ ω → ∀ μr μt, (∃ 𝓕, IsCovolOne (ratMx D V.rank r) μr 𝓕) → (∃ 𝓕, IsCovolOne (ratMx D V.rank t) μt 𝓕) →
  ∀ Φ : schwartzA θ V.rank n, (ω M.w Φ).1 0 = ∫ x, Φ.1 (jn hn x 0) ∂μr ∧ (fun x => Φ.1 (jn hn x 0)) ∈ schwartzA θ V.rank r ∧
    ∀ w, IsW w → ∀ x v₀, (ω (M.emb w) Φ).1 (jn hn x v₀) = ∫ v, Φ.1 (jn hn x v) * ψ (trA (Matrix.trace (ip V v₀ v))) ∂μt
def RCell : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) ψ χ θ μB μW ωB ωW,
    Stg d hn ψ χ θ μB μW ωB ωW →
  ∀ (M : Maps D hn) (m : Meas D W.rank t) (b₀ : HermE D W.rank), b₀.1.det ≠ 0 →
  ∀ μr μt, (∃ 𝓕, IsCovolOne (ratMx D B.rank W.rank) μr 𝓕) → (∃ 𝓕, IsCovolOne (ratMx D B.rank t) μt 𝓕) →
  ∀ fib, IsFib ψ θ B b₀ μr m.lz fib → ∀ Ω, IsTh ψ χ θ b₀ m.μ Ω → ∀ (Φ : schwartzA θ B.rank n) nb, IsNMap nb → ∀ w, IsW w →
    Integrable (fun z => Φ.1 (jn hn z.1 z.2)) (fib.prod μt) ∧ ∀ x : hermA D t,
      Rsec M m ψ b₀ (fun g => (ωB g Φ).1 0) 1 Ω (w * nb x) =
        ∫ z, Φ.1 (jn hn z.1 z.2) * conj (Ω 1 (yv B b₀ z)) * pch ψ x.1 (qv B b₀ z) ∂(fib.prod μt)
def PosExt : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (A : Submodule ℂ (X → ℂ)), (∀ f ∈ A, Continuous f ∧ HasCompactSupport f) →
  (∀ f ∈ A, ∀ g ∈ A, f * g ∈ A) → (∀ f ∈ A, star f ∈ A) → (∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
  (∀ C, IsCompact C → ∃ f ∈ A, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) ∧ ∀ x ∈ C, f x = 1) →
  (∀ L : A →ₗ[ℂ] ℂ, (∀ f : A, (∀ x, 0 ≤ (f.1 x).re ∧ (f.1 x).im = 0) → 0 ≤ (L f).re ∧ (L f).im = 0) →
    ∃ ν : Measure X, IsFiniteMeasureOnCompacts ν ∧ ∀ f : A, L f = ∫ x, f.1 x ∂ν) ∧
  ∀ ν ν' : Measure X, IsFiniteMeasureOnCompacts ν → IsFiniteMeasureOnCompacts ν' →
    (∀ f ∈ A, ∫ x, f x ∂ν = ∫ x, f x ∂ν') → ν = ν'
def ApproxId : Prop := ∀ (D : D7) (t : ℕ) ψ, IsCharAF D.host.F ψ → ∀ (S : Finset (Pl D)) e, IsIdem S e →
  ∀ lam : Measure (hermS D t e), lam.IsAddHaarMeasure → ∃ (g : ℕ → hermS D t e → ℂ) (G : ℕ → Mx D t t → ℝ),
    (∀ k, Integrable (g k) lam ∧ (∀ x, ‖g k x‖ ≤ 1) ∧ ∀ T ∈ hermA D t, 0 ≤ G k T ∧ ∫ x, g k x * pch ψ x.1.1 T ∂lam = G k T) ∧
    (∀ x, Tendsto (g · x) atTop (𝓝 1)) ∧
    ∀ C : Set (Mx D t t), IsClosed C → (∀ T ∈ C, T ∈ hermA D t ∧ e • T = T ∧ T ≠ 0) → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ T ∈ C, G k T ≤ ε
def EisMeas : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) ψ χ θ μB μW ωB ωW,
    Stg d hn ψ χ θ μB μW ωB ωW →
  ∀ mu : (G D t → ℂ) → ℂ, IsResMu mu → ∀ (M : Maps D hn) (m : Meas D W.rank t) (b₀ : HermE D W.rank), IsDiagInv b₀ →
  (∀ Ω, IsTh ψ χ θ b₀ m.μ Ω → ∀ Φ : schwartzA θ B.rank n, IsRho (Rsec M m ψ b₀ (fun g => (ωB g Φ).1 0) 1 Ω)) →
  ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ e, IsIdem S e → ∃ ν, IsOrb (t := t) B b₀ e ν ∧ ∀ Φ : schwartzA θ B.rank n, Good S e Φ.1 →
    ∀ Ω, IsTh ψ χ θ b₀ m.μ Ω → Good S e (Ω 1) → HasCompactSupport (Ω 1) →
      mu (Rsec M m ψ b₀ (fun g => (ωB g Φ).1 0) 1 Ω) = ∫ z, Φ.1 (jn hn z.1 z.2) * conj (Ω 1 (yv B b₀ z)) ∂ν
def NullSing : Prop := ∀ (D : D7) (r t : ℕ) (V : HSp D) (b₀ : HermE D r), b₀.1.det ≠ 0 → ∀ (S : Finset (Pl D)) e, IsIdem S e →
  ∀ ν, IsOrb (t := t) V b₀ e ν → ν {z | ¬ Free e z} = 0
def Trans : Prop := ∀ (D : D7) (r t : ℕ) (V : HSp D) (b₀ : HermE D r), b₀.1.det ≠ 0 → ∀ (S : Finset (Pl D)) e, IsIdem S e →
  IsOpen {z : Mx D V.rank r × Mx D V.rank t | Free e (e • z.1, e • z.2)} ∧
  ∀ z z' : Mx D V.rank r × Mx D V.rank t, Free e z → Free e z' →
    (e • z.1 = z.1 ∧ e • z.2 = z.2 ∧ ip V z.1 z.1 = e • rat b₀.1 ∧ qv V b₀ z = 0) →
    (e • z'.1 = z'.1 ∧ e • z'.2 = z'.2 ∧ ip V z'.1 z'.1 = e • rat b₀.1 ∧ qv V b₀ z' = 0) →
    ∃ (h : GA D V) (y : Mx D r t), e • (mt V h - 1) = mt V h - 1 ∧ e • y = y ∧
      z' = (mm (mt V h) z.1, mm (mt V h) (z.2 + mm z.1 y))
def Uniq : Prop := ∀ (D : D7) (r t : ℕ) (V : HSp D) (b₀ : HermE D r), b₀.1.det ≠ 0 → ∀ (S : Finset (Pl D)) e, IsIdem S e →
  ∀ ν ν', IsOrb (t := t) V b₀ e ν → IsOrb (t := t) V b₀ e ν' → ν' ≠ 0 → ∃ κ : ℝ≥0, ν = κ • ν'
def NoFrame : Prop := ∀ (D : D7) (t : ℕ) (B W : HSp D), Nonempty (HypDec B W t) → ∀ b₀ : HermE D W.rank, b₀.1.det ≠ 0 →
  (¬ ∃ x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E, gramQ W x₀ = b₀.1) →
  ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ e, IsIdem S e → ∀ z : Mx D B.rank W.rank × Mx D B.rank t, Free e z → ¬ (ip B z.1 z.1 = e • rat b₀.1 ∧ e • z.1 = z.1 ∧ e • z.2 = z.2 ∧ qv B b₀ z = 0)
def LatBound : Prop := ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (n : ℕ), ∀ M ∈ schwartzA θ V.rank n,
  ∃ C : ℝ≥0, ∀ h : GA D V, ∑' x : {x : Matrix (Fin V.rank) (Fin n) D.host.E // x.rank = V.rank},
    ‖M (mm (mt V h⁻¹) (rat x.1))‖ₑ ≤ C
def QK : Prop := ∀ (D : D7) (t : ℕ) (B W : HSp D) (d : HypDec B W t) (l : Lvl B), l.Good → ∀ νK : Measure l.K,
  νK.IsHaarMeasure → ∀ s : GA D B → ℝ≥0∞, Measurable s →
  (∀ (q : GlobalTheory.RegSW.stab d) h, s (q * h) = ((GlobalTheory.RegSW.absDet d q ^ (W.rank + t) : ℝ≥0) : ℝ≥0∞) * s h) →
  ∀ g, ∫⁻ k, s (k * g) ∂νK = ∫⁻ k, s k ∂νK
def IkSch : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (I : IkD d n) θ, IsInfFam θ →
  ∀ Φ ∈ schwartzA θ B.rank n, projS I.νK Φ ∈ schwartzA θ B.rank n ∧ ikp I Φ ∈ schwartzA θ W.rank n
def IkEq : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) ψ χ θ μB μW ωB ωW,
    Stg d hn ψ χ θ μB μW ωB ωW →
  ∀ (I : IkD d n) (Φ : schwartzA θ B.rank n) (Ψ : schwartzA θ W.rank n), Ψ.1 = ikp I Φ.1 → ∀ g, (ωW g Ψ).1 = ikp I (ωB g Φ).1
def ThetaSideMeasure : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) (I : IkD d n) θ, IsInfFam θ →
  ∀ (μ : Measure (Mx D W.rank t)), μ.IsAddHaarMeasure → ∀ (b₀ : HermE D W.rank), b₀.1.det ≠ 0 → ∀ x₀, gramQ W x₀ = b₀.1 →
  ∃ ν : Measure (Mx D B.rank W.rank × Mx D B.rank t), IsOrb B b₀ 1 ν ∧
    (∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ν {z | IntOff S z.1 ∧ IntOff S z.2} ≠ 0) ∧
    ∀ Φ ∈ schwartzA θ B.rank n, ∀ η ∈ schwartzA θ W.rank t,
      Integrable (fun z => Φ (jn hn z.1 z.2) * conj (η (yv B b₀ z))) ν ∧
      Continuous (fun y : Mx D W.rank t => orb W I.m (ikp I fun X => Φ (mm X (bl hn 1 y 0 1))) (ext0 hn x₀)) ∧
      ∫ z, Φ (jn hn z.1 z.2) * conj (η (yv B b₀ z)) ∂ν =
        ∫ y, orb W I.m (ikp I fun X => Φ (mm X (bl hn 1 y 0 1))) (ext0 hn x₀) * conj (η y) ∂μ
def ToS : Prop := ∀ (D : D7) (r t : ℕ) (V : HSp D) (b₀ : HermE D r), b₀.1.det ≠ 0 →
  ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ e, IsIdem S e → ∀ ν, IsOrb (t := t) V b₀ 1 ν →
    IsOrb V b₀ e ((ν.restrict {z | IntOff S z.1 ∧ IntOff S z.2}).map fun z => (e • z.1, e • z.2)) ∧
    ∀ z : Mx D V.rank r × Mx D V.rank t, IntOff S z.1 → IntOff S z.2 → IntOff S (yv V b₀ z) ∧ yv V b₀ (e • z.1, e • z.2) = e • yv V b₀ z
def MuId : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) ψ χ θ μB μW ωB ωW,
    Stg d hn ψ χ θ μB μW ωB ωW →
  ∀ mu : (G D t → ℂ) → ℂ, IsResMu mu → ∀ (M : Maps D hn) (m : Meas D W.rank t) (b₀ : HermE D W.rank), IsDiagInv b₀ →
  (∀ Ω, IsTh ψ χ θ b₀ m.μ Ω → ∀ Φ : schwartzA θ B.rank n, IsRho (Rsec M m ψ b₀ (fun g => (ωB g Φ).1 0) 1 Ω)) → ∀ I : IkD d n,
    ((¬ ∃ x₀, gramQ W x₀ = b₀.1) → ∀ (Φ : schwartzA θ B.rank n) Ω, IsTh ψ χ θ b₀ m.μ Ω → HasCompactSupport (Ω 1) →
      mu (Rsec M m ψ b₀ (fun g => (ωB g Φ).1 0) 1 Ω) = 0) ∧
    ∀ x₀, gramQ W x₀ = b₀.1 → ∃ κ : ℂ, ∀ (Φ : schwartzA θ B.rank n) Ω, IsTh ψ χ θ b₀ m.μ Ω → HasCompactSupport (Ω 1) →
      mu (Rsec M m ψ b₀ (fun g => (ωB g Φ).1 0) 1 Ω) =
        κ * ∫ y, orb W I.m (ikp I fun X => Φ.1 (mm X (bl hn 1 y 0 1))) (ext0 hn x₀) * conj (Ω 1 y) ∂m.μ
def CoefId : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) ψ χ θ μB μW ωB ωW,
    Stg d hn ψ χ θ μB μW ωB ωW →
  ∀ I : IkD d n, ∀ H, IsHt H → ∀ Φ : schwartzA θ B.rank n, ∀ U dd E σ,
    IsCont H (fun g => (ωB g Φ).1 0) ((t : ℂ) / 2) U dd E σ → ∀ ε, IsRad U dd ((t : ℂ) / 2) ε →
    ∀ nb lam 𝓖, CoefData (D := D) (n := n) nb lam 𝓖 → ∃ κ : ℂ, ∀ β : HermE D n, β.1.rank = W.rank → ∀ g,
      ((¬ ∃ x, gramQ W x = β.1) → fc ψ lam 𝓖 nb (cf dd E ((t : ℂ) / 2) ε 1) β g = 0) ∧
      ∀ x, gramQ W x = β.1 → fc ψ lam 𝓖 nb (cf dd E ((t : ℂ) / 2) ε 1) β g = κ * orb W I.m (ikp I (ωB g Φ).1) x
def thS (W : HSp D) (m : Measure (GA D W)) (𝓕 : Set (GA D W)) (Ψ : Mx D W.rank n → ℂ) : ℂ :=
  ∫ h in 𝓕, ∑' x : {x : Matrix (Fin W.rank) (Fin n) D.host.E // x.rank = W.rank}, Ψ (mm (mt W h⁻¹) (rat x.1)) ∂m
def ThCoef : Prop := ∀ (D : D7) (n : ℕ) (W : HSp D) ψ, IsCharAF D.host.F ψ → ∀ θ, IsInfFam θ → ∀ (m : Measure (GA D W)) 𝓕,
  m.IsHaarMeasure → IsFundamentalDomain (GQ W) 𝓕 m → ∀ lam 𝓖, IsCovolOneH (D := D) (r := n) lam 𝓖 →
  ∀ Ψ ∈ schwartzA θ W.rank n, m 𝓕 ≠ ⊤ ∧
    Continuous (fun x : hermA D n => thS W m 𝓕 fun X => pch ψ x.1 (ip W X X) * Ψ X) ∧ ∀ β : HermE D n,
    ((¬ ∃ x, x.rank = W.rank ∧ gramQ W x = β.1) →
      ∫ x in 𝓖, thS W m 𝓕 (fun X => pch ψ x.1 (ip W X X) * Ψ X) * conj (pch ψ x.1 (rat β.1)) ∂lam = 0) ∧
    ∀ x₀, x₀.rank = W.rank → gramQ W x₀ = β.1 →
      ∫ x in 𝓖, thS W m 𝓕 (fun X => pch ψ x.1 (ip W X X) * Ψ X) * conj (pch ψ x.1 (rat β.1)) ∂lam = orb W m Ψ x₀
def FourierPt : Prop := ∀ (D : D7) (n : ℕ) ψ, IsCharAF D.host.F ψ → ∀ lam 𝓖, IsCovolOneH (D := D) (r := n) lam 𝓖 →
  ∀ f : hermA D n → ℂ, Continuous f → (∀ γ ∈ ratHerm D n, ∀ x, f (γ + x) = f x) →
    (∀ β : HermE D n, ∫ x in 𝓖, f x * conj (pch ψ x.1 (rat β.1)) ∂lam = 0) → f = 0
def WeakApproximationFinitePlace : Prop := ∀ (D : D7) (n : ℕ) (v : Pl D) (U : Subgroup (G D n)), IsOpen (U : Set (G D n)) → ∀ g : G D n,
  ∃ γ ∈ GF D n, ∃ g' : G D n, proj D.sp.cm.sig (Jst D n) v g' = 1 ∧ ∃ k ∈ U, k ∈ atPts D.sp.cm.sig (Jst D n) {v} ∧ g = γ * g' * k
def JPos : Prop := ∀ (D : D7) (n r t : ℕ), r + t = n → 1 ≤ r → ∀ ψ, IsCharAF D.host.F ψ → ∀ χ, IsHeckeChar D χ → ResEta D χ r →
  ∀ nb, IsNMap nb → ∀ S : Finset (Pl D), ∃ v ∉ S, ∃ (C : Cut D n v) (c : ℂ → ℂ), C.Kills ψ r ∧ Differentiable ℂ c ∧
    c ((t : ℂ) / 2) ≠ 0 ∧ ∀ νv : Measure (KAt D n v), νv.IsHaarMeasure → IsProbabilityMeasure νv →
    ∀ (z : ℂ) (f : G D n → ℂ), Continuous f → IsLaw χ z f → (∀ k ∈ KAt D n v, ∀ g, f (g * k) = f g) →
      ∀ g, ∫ k, cutR nb C f (g * k) ∂νv = c z * f g
def CfRel : Prop := ∀ (D : D7) (n : ℕ) χ, IsHeckeChar D χ → ∀ H : G D n → ℝ≥0, IsHt H → ∀ (s₀ : ℂ) φ, Continuous φ → IsLaw χ s₀ φ →
  ∀ U d E σ, IsCont H φ s₀ U d E σ → ∀ ε, IsRad U d s₀ ε → ∀ nb, IsNMap nb → ∀ (v : Pl D) (C : Cut D n v) (c : ℂ → ℂ),
  Differentiable ℂ c → ∀ νv : Measure (KAt D n v), IsProbabilityMeasure νv →
    (∀ z g, ∫ k, cutR nb C (fam H φ s₀ z) (g * k) ∂νv = c z * fam H φ s₀ z g) →
    ∀ k, 1 ≤ k → (∀ j, k < j → cf d E s₀ ε j = 0) → ∀ g, ∫ u, cutR nb C (cf d E s₀ ε k) (g * u) ∂νv = c s₀ * cf d E s₀ ε k g
def CfInv : Prop := ∀ (D : D7) (n : ℕ) (H : G D n → ℝ≥0) (s₀ : ℂ) φ U d E σ, IsCont H φ s₀ U d E σ → ∀ ε, IsRad U d s₀ ε →
  ∀ u : G D n, (∀ g, H (g * u) = H g) → (∀ g, φ (g * u) = φ g) → ∀ k g, cf d E s₀ ε k (g * u) = cf d E s₀ ε k g
def ThBdd : Prop := ∀ (D : D7) (n : ℕ) (W : HSp D) ψ, IsCharAF D.host.F ψ → ∀ χ, IsHeckeChar D χ → ResEta D χ W.rank →
  ∀ θ, IsInfFam θ → ∀ μ, (∃ 𝓕, IsCovolOne (ratMx D W.rank n) μ 𝓕) → ∀ ω, IsWeilSch ψ χ θ W μ ω → ∀ nb, IsNMap nb →
  ∀ (v : Pl D) (C : Cut D n v), C.Kills ψ W.rank → ∀ Ψ Ψ' : schwartzA θ W.rank n, (∀ k ∈ KAt D n v, ω k Ψ = Ψ) →
    Ψ' = ∑ x ∈ C.s, C.co x • ω (nb x) Ψ →
    Continuous (fun u : G D n × GA D W => theta ω Ψ' u.1 u.2) ∧
    (∀ γ ∈ GF D n, ∀ g h, theta ω Ψ' (γ * g) h = theta ω Ψ' g h) ∧
    (∃ U : Subgroup (G D n), IsOpen (U : Set (G D n)) ∧ ∀ k ∈ U, k ∈ atPts D.sp.cm.sig (Jst D n) {v} → ω k Ψ' = Ψ') ∧
    (∀ K₀ : Set (G D n), IsCompact K₀ → ∃ b : ℝ, ∀ g ∈ K₀, ∀ h, ‖theta ω Ψ' g h‖ ≤ b) ∧
    ∀ (x : hermA D n) (g : G D n), proj D.sp.cm.sig (Jst D n) v g = 1 →
      (∀ X, (ω g Ψ').1 X = cutF ψ C (ip W X X) * (ω g Ψ).1 X) ∧ ∀ h, theta ω Ψ' (nb x * g) h =
        ∑' y : {y : Matrix (Fin W.rank) (Fin n) D.host.E // y.rank = W.rank},
          pch ψ x.1 (ip W (mm (mt W h⁻¹) (rat y.1)) (mm (mt W h⁻¹) (rat y.1))) * (ω g Ψ').1 (mm (mt W h⁻¹) (rat y.1))
def CutLow : Prop := ∀ (D : D7) (n r : ℕ) ψ, IsCharAF D.host.F ψ → ∀ nb, IsNMap nb → ∀ (v : Pl D) (C : Cut D n v), C.Kills ψ r →
  ∀ F : G D n → ℂ, Continuous F → LeftInv (GF D n) F → (∀ k ∈ KAt D n v, ∀ g, F (g * k) = F g) →
    (RankLT ψ F r → cutR nb C F = 0) ∧
    (∃ U : Subgroup (G D n), IsOpen (U : Set (G D n)) ∧ ∀ k ∈ U, k ∈ atPts D.sp.cm.sig (Jst D n) {v} → ∀ g,
      cutR nb C F (g * k) = cutR nb C F g) ∧
    ∀ lam 𝓖, CoefData (D := D) (n := n) nb lam 𝓖 → ∀ (β : HermE D n) g, proj D.sp.cm.sig (Jst D n) v g = 1 →
      fc ψ lam 𝓖 nb (cutR nb C F) β g = cutF ψ C (rat β.1) * fc ψ lam 𝓖 nb F β g ∧
      (β.1.rank < r → fc ψ lam 𝓖 nb (cutR nb C F) β g = 0)
def CutId : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) ψ χ θ μB μW ωB ωW,
    Stg d hn ψ χ θ μB μW ωB ωW →
  ∀ I : IkD d n, ∀ H, IsHt H → ∀ Φ : schwartzA θ B.rank n, ∀ U dd E σ,
    IsCont H (fun g => (ωB g Φ).1 0) ((t : ℂ) / 2) U dd E σ → ∀ ε, IsRad U dd ((t : ℂ) / 2) ε → ∀ nb, IsNMap nb →
    ∀ (v : Pl D) (C : Cut D n v), C.Kills ψ W.rank → (∀ k ∈ KAt D n v, ωB k Φ = Φ ∧ ∀ g, H (g * k) = H g) →
    ∀ 𝓕, IsFundamentalDomain (GQ W) 𝓕 I.m → ∀ Ψ Ψ' : schwartzA θ W.rank n, Ψ.1 = ikp I Φ.1 →
      Ψ' = ∑ x ∈ C.s, C.co x • ωW (nb x) Ψ →
      ∃ κ : ℂ, ∀ g, cutR nb C (cf dd E ((t : ℂ) / 2) ε 1) g = κ * ∫ h in 𝓕, theta ωW Ψ' g h ∂I.m
end PositivityTheory.Rg.Rsw.L
end


