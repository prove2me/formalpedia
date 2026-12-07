-- Prove2me | Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T22:02:53.180428+00:00
-- url     : https://prove2.me/theorems/9545303d-018b-5859-bfa0-576874eb944f
-- title:
--   Comb At Single Zero
-- statement:
--   Definitions and structural lemmas for Comb At Single Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CombAtSingleZero.lean

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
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
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (CharUnramAt)
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinPl
variable {D : D7}
def CombAt (P : Pl D → Prop) {S T : HSp D} (c : WO S T →₀ ℂ) : Prop := ∀ u ∈ c.support, MxAt P u
def extS {S A L : HSp D} (o : OrthDec S A L) (T : HSp D) (c : WO A T →₀ ℂ) : WO S T →₀ ℂ :=
  c.mapDomain fun u => (o.resS T).symm (u, 0)
def extT {T A L : HSp D} (o : OrthDec T A L) (S : HSp D) (c : WO S A →₀ ℂ) : WO S T →₀ ℂ :=
  c.mapDomain fun u => (o.resT S).symm (u, 0)
def kap {L L'' : HSp D} (τ : Matrix (Fin L.rank) (Fin L''.rank) D.host.E) (S : HSp D) (w : WO S L'') : WO L S :=
  GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.ofAdj L S ((rat τ : Mx D L.rank L''.rank) ⬝ w)
def lastBi {V₀ A L S X T L'' : HSp D} (o : OrthDec V₀ A L) (o'' : OrthDec X T L'')
    (τ : Matrix (Fin L.rank) (Fin L''.rank) D.host.E) (Ξ : WO V₀ S → ℂ) (Φ₂ : WO S T → ℂ) : WO A S → WO S X → ℂ :=
  fun u => o''.boxT S Φ₂ fun w => Ξ ((o.resS S).symm (u, kap τ S w))
def BiVacAt (ψ : AddChar (AF D.host.F) ℂ) {A S A' : HSp D} (LA : Lat A) (LS : Lat S) (LA' : Lat A') (P : Pl D → Prop)
    (C : WO A S → WO S A' → ℂ) : Prop :=
  (∀ v, Vac ψ A S LA LS P fun u => C u v) ∧ ∀ u, Vac ψ S A' LS LA' P (C u)
variable {u : D.what₂.Word}
def offS (d : Dat D u) (v : Pl D) : Prop := v ∉ d.c.S
def onS (d : Dat D u) (v : Pl D) : Prop := v ∈ d.c.S
def xiBF (d : Dat D u) (j ρ : ℕ) (h : j + 2 * ρ + 2 = D.R.m) (P₁ : Formalism.IndefR.Links.PolF D (d.st (j + 1)).V.rank (d.st j).V.rank)
    (a : GA D (d.st (j + 1)).V) : WO (d.bes j ρ h).V₀ (D.sp.X (j + 1)) → ℂ :=
  flatBF (d.sBF j ρ h) ((d.p j).ω (d.t j, a * d.t (j + 1)) ((d.p j).pt P₁))
def xiFB (d : Dat D u) (j σ : ℕ) (h : j + 2 * (σ + 1) + 2 = D.R.m)
    (P₂ : Formalism.IndefR.Links.PolF D (d.st (j + 1 + 1)).V.rank (d.st (j + 1)).V.rank) (a : GA D (d.st (j + 1)).V)
    (a' : GA D (d.st (j + 1 + 1)).V) : WO (D.sp.X (j + 1)) (d.bes (j + 1 + 1) σ (idx_step h)).V₀ → ℂ :=
  flatFB (d.sFB j σ h) ((d.p (j + 1)).ω (a * d.t (j + 1), a' * d.t (j + 1 + 1)) ((d.p (j + 1)).pt P₂))
def xiTop (d : Dat D u) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m)
    (P₂ : Formalism.IndefR.Links.PolF D d.top.st.V.rank (d.st (j + 1)).V.rank) : WO (D.sp.X (j + 1)) D.sp.X' → ℂ :=
  fun w => (d.pT j h).ω (d.t (j + 1), 1) ((d.pT j h).pt P₂) ((d.jac j 0 h).d.ext0 D.sp.X' w)
structure OffDat (d : Dat D u) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ι : Type) where

  p : ι → SplitPt D k

  I : List ι

  q : Unif k

  χ : ι → AddChar k Circle
  hχ : ∀ i, HasConductor (χ i) 1

  β : ∀ j i, Frame (p i) (D.sp.X j) (Fin (D.sp.X j).rank)

  Q : ∀ j, ι → Pair k (Fin (D.sp.X j).rank)

  β₀ : ∀ j ρ h i, Frame (p i) (d.bes j ρ h).V₀ (Fin (D.sp.X j).rank ⊕ Fin 1)

  L : ∀ j, Lat (d.st j).V

  M : ∀ j ρ h, Lat (d.bes j ρ h).V₀

  cT : ∀ j, WO (D.sp.X j) (D.sp.X (j + 1)) →₀ ℂ

  cG : ∀ j, WO (D.sp.X j) (D.sp.X (j + 1)) →₀ ℂ

  τ : ∀ j (h : j + 2 * 0 + 2 = D.R.m), Matrix (Fin (d.bes j 0 h).L.rank) (Fin d.Lz.rank) D.host.E

  ζ₀ : Fin d.Lz.rank → D.host.E

  γ : ∀ i, Frame (p i) D.sp.X' (Fin D.sp.X'.rank)

  γ₀ : ∀ n, n = D.R.m → ∀ i, Frame (p i) (D.sp.X n) (Fin D.sp.X'.rank ⊕ Fin 1)
variable {d : Dat D u} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
  (o : OffDat d k ι)
namespace OffDat
def atT (v : Pl D) : Prop := ∃ i, v = (o.p i).v
def pair (j ρ : ℕ) (h : j + 2 * ρ + 2 = D.R.m) : PairDat o.p (D.sp.X j) (d.bes j ρ h).V₀ (Fin (D.sp.X j).rank) :=
  ⟨o.β j, o.β₀ j ρ h, o.Q j⟩
def mid (j : ℕ) : MidDat o.p (D.sp.X j) (Fin (D.sp.X j).rank) := ⟨o.β j, o.Q j⟩
def Ram (j : ℕ) (φ : GA D (D.sp.X j) → ℂ) : Prop := IsContAut (D.sp.X j) φ ∧ ∀ i, RamAt (o.β j i) (o.Q j i) φ
def dbl (j σ : ℕ) (h : j + 2 * (σ + 1) + 2 = D.R.m) :
    DblLat (d.B j (σ + 1) h) ((d.jac j (σ + 1) h).lev (d.x (j + 1)).vol) (d.B (j + 1 + 1) σ (idx_step h)) :=
  ⟨o.L j, o.M j (σ + 1) h, o.L (j + 1), (d.x (j + 1)).L, o.L (j + 1 + 1), o.M (j + 1 + 1) σ (idx_step h)⟩
end OffDat
structure PinOff : Prop where

  nodup : o.I.Nodup
  all : ∀ i, i ∈ o.I
  inj : Function.Injective fun i => (o.p i).v
  off : ∀ i, offS d (o.p i).v

  char : ∀ i, (o.p i).IsChar d.c.ψ (o.χ i) ∧ (o.p i).UnitAA

  moves : ∀ j, j < D.R.m → IsSelfDualC (d.st j).V (o.L j) ∧ ∀ P, Moves (d.st j).V (d.t j) (d.st j).Λ (o.L j) P

  latT : ∀ j, j ≤ D.R.m → ∀ i, (o.β j i).IsLat (d.x j).L (o.Q j i).lat

  shape : ∀ j σ h, DblShape (d.sBF j (σ + 1) h) (d.sFB j σ h) (o.dbl j σ h) (offS d) o.q (o.pair j (σ + 1) h) (o.mid (j + 1))
    (o.pair (j + 1 + 1) σ (idx_step h))

  goodLast : ∀ j h v, offS d v → GoodBF d.c.ψ (d.B j 0 h) ((d.jac j 0 h).lev (d.x (j + 1)).vol) (o.L j) (o.M j 0 h) (o.L (j + 1))
    (d.x (j + 1)).L v ∧ UnrAt (d.sBF j 0 h) v

  gluedLast : ∀ j h i, GluedCore (d.B j 0 h) (o.M j 0 h) o.q (o.β j i) (o.β₀ j 0 h i) (o.Q j i)

  core : ∀ j ρ h v, offS d v → ¬ o.atT v → ∃ LL, IsSelfDualC (d.bes j ρ h).L LL ∧ OrthAt (d.bes j ρ h).o (o.M j ρ h) (d.x j).L LL v

  parts : ∀ j, j < D.R.m → CombAt o.atT (o.cT j) ∧ CombAt (onS d) (o.cG j) ∧
    ∀ f, comb d.c.ψ _ _ (d.k j).c f = comb d.c.ψ _ _ (o.cG j) (comb d.c.ψ _ _ (o.cT j) f)

  rep : ∀ j, j < D.R.m → ∀ f, Vac d.c.ψ _ _ (d.x j).L (d.x (j + 1)).L o.atT f →
    OverAll d.c.ψ (o.β j) (o.β (j + 1)) (d.x j).L (d.x (j + 1)).L (fun i => phiOne (o.Q j i) (o.Q (j + 1) i)) o.I f
      (comb d.c.ψ _ _ (o.cT j) f)

  unrK : ∀ j, j < D.R.m → ∃ χS χT, IsWeilDatumO d.c.ψ _ _ χS χT (d.k j).om ∧
    ∀ i, CharUnramAt D χS (o.p i).v ∧ CharUnramAt D χT (o.p i).v

  weil : ∀ j σ h, ∃ (χA χA' χz : (AE D)ˣ →* Circle) (omz : Om (d.bes j (σ + 1) h).L (D.sp.X (j + 1)))
    (omz' : Om (D.sp.X (j + 1)) (d.bes (j + 1 + 1) σ (idx_step h)).L),
    (d.sBF j (σ + 1) h).χV = χA * χz ∧ (d.sFB j σ h).χW = χA' * χz ∧
    IsWeilDatumO d.c.ψ _ _ χA (d.sBF j (σ + 1) h).χW (d.k j).om ∧ IsWeilDatumO d.c.ψ _ _ χz (d.sBF j (σ + 1) h).χW omz ∧
    IsWeilDatumO d.c.ψ _ _ (d.sFB j σ h).χV χA' (d.k (j + 1)).om ∧ IsWeilDatumO d.c.ψ _ _ (d.sFB j σ h).χV χz omz'

  weilLast : ∀ j h, ∃ (χA χz χS' χT : (AE D)ˣ →* Circle) (omz : Om (d.bes j 0 h).L (D.sp.X (j + 1)))
    (omT : Om (D.sp.X (j + 1)) D.sp.X') (omz'' : Om (D.sp.X (j + 1)) d.Lz),
    (d.sBF j 0 h).χV = χA * χz ∧ IsWeilDatumO d.c.ψ _ _ χA (d.sBF j 0 h).χW (d.k j).om ∧
    IsWeilDatumO d.c.ψ _ _ χz (d.sBF j 0 h).χW omz ∧ IsWeilDatumO d.c.ψ _ _ χS' (χT * χz⁻¹) (d.k (j + 1)).om ∧
    IsWeilDatumO d.c.ψ _ _ χS' χT omT ∧ IsWeilDatumO d.c.ψ _ _ χS' χT (d.pT j h).ω ∧ IsWeilDatumO d.c.ψ _ _ χS' χz⁻¹ omz'' ∧
    ∀ i, CharUnramAt D χS' (o.p i).v ∧ CharUnramAt D χT (o.p i).v

  line : IsLineVec d.Lz o.ζ₀

  tau : ∀ j h, (o.τ j h)ᴴ ⬝ ((d.bes j 0 h).L.gram ⬝ o.τ j h) = (-(D.host.xi0 * star D.host.xi0)) • d.Lz.gram ∧
    ∃ lam : D.host.E, o.τ j h *ᵥ o.ζ₀ = lam • (d.bes j 0 h).ζ ∧ ∀ i, valuation k ((o.p i).pr (incA D lam)) = 1

  top : ∀ j (h : j + 2 * 0 + 2 = D.R.m) v, offS d v → ¬ o.atT v → ∃ (LL : Lat (d.bes j 0 h).L) (LZ : Lat d.Lz),
    IsSelfDualC _ LL ∧ IsSelfDualC _ LZ ∧ OrthAt (d.bes j 0 h).o (o.M j 0 h) (d.x j).L LL v ∧
    OrthAt (d.oT (j + 1 + 1) h) (d.x (j + 1 + 1)).L d.top.Λ LZ v ∧
    ∀ w ∈ latO (D.sp.X (j + 1)) d.Lz ((d.x (j + 1)).L : Set _) (LZ : Set _) (· = v),
      kap (o.τ j h) (D.sp.X (j + 1)) w ∈ latO (d.bes j 0 h).L (D.sp.X (j + 1)) (LL : Set _) ((d.x (j + 1)).L : Set _) (· = v)

  topT : ∀ n (h : n = D.R.m) i, IsSumFrame (d.oT n h) o.ζ₀ (o.γ i) (o.γ₀ n h i) ∧
    ∃ (Λ : Submodule 𝒪[k] (Fin D.sp.X'.rank → k)) (s : 𝓀[k]ˣ), (o.γ i).IsLat d.top.Λ Λ ∧
      (∀ y, y ∈ (o.Q n i).ker ↔ ((o.γ₀ n h i).b' * (o.β n i).b) *ᵥ y ∈ lastKer Λ) ∧
      (o.Q n i).HasVal (((o.β n i).b' * (o.γ₀ n h i).b) *ᵥ (o.q.inv • avec k (Fin D.sp.X'.rank) 1 1)) s
structure RdT : Prop where

  lin : ∀ j, j ≤ D.R.m → ∀ (c : ℂ), ∀ ψ ∈ d.Ram j, ∀ ψ' ∈ d.Ram j, ∀ y, d.rd j (c • ψ + ψ') y = c • d.rd j ψ y + d.rd j ψ' y

  faithful : ∀ j, j ≤ D.R.m → ∀ ψ ∈ d.Ram j, (∀ y, d.rd j ψ y = 0) → ψ = 0

  ram : ∀ j, j ≤ D.R.m → ∀ ψ ∈ d.Ram j, ∀ y, o.Ram j (d.rd j ψ y)

  closed : ∀ j, j ≤ D.R.m → ∀ c : GA D (D.sp.X j) →₀ ℂ, (∀ g ∈ c.support, g ∈ grpAt (D.sp.X j) o.atT) →
    (∀ φ, o.Ram j φ → o.Ram j (c.sum fun g x => x • rTrans g φ)) →
    ∀ ψ ∈ d.Ram j, ∃ ψ' ∈ d.Ram j, ∀ y, d.rd j ψ' y = c.sum fun g x => x • rTrans g (d.rd j ψ y)

  zero : d.Ram 0 = (D.mem u).A.Mram

  keeps : ∀ j, j < D.R.m → ∀ ψ ∈ d.Ram j, (D.mem u).C.K j ψ ∈ d.Ram (j + 1)

  back : ∀ j, j < D.R.m → ∀ y', ∃ (n : ℕ) (y : Fin n → (D.mem u).C.Y j)
    (P : Fin n → Formalism.IndefR.Links.PolF D (D.sp.X (j + 1)).rank (D.sp.X j).rank), ∀ ψ ∈ d.Ram j,
    d.rd (j + 1) ((D.mem u).C.K j ψ) y' = ∑ a, (d.k j).lift d.c.ψ d.c.θ (d.x j) (d.x (j + 1)) (P a) (d.rd j ψ (y a))
structure AtG : Prop where

  supp1 : ∀ j σ (h : j + 2 * (σ + 1) + 2 = D.R.m) P₁, ∀ g ∈ grpOff (d.st (j + 1)).V (offS d), xiBF d j (σ + 1) h P₁ g ≠ 0 →
    InCell (jacGrp (d.jac j (σ + 1) h).d) (d.t (j + 1)) (d.lev (j + 1)) (g * d.t (j + 1))

  supp2 : ∀ j σ (h : j + 2 * (σ + 1) + 2 = D.R.m) P₁ P₂ φ, IsContAut (D.sp.X j) φ → ∀ a ∈ GinfC (d.st (j + 1)).V,
    ∀ g ∈ grpOff (d.st (j + 1 + 1)).V (offS d), d.hand j σ h P₁ P₂ φ (a * d.t (j + 1)) (g * d.t (j + 1 + 1)) ≠ 0 →
      InCell (besGrp (d.bes (j + 1 + 1) σ (idx_step h)).d (d.bes (j + 1 + 1) σ (idx_step h)).o) (d.t (j + 1 + 1))
        (d.lev (j + 1 + 1)) (g * d.t (j + 1 + 1))

  val1 : ∀ j σ (h : j + 2 * (σ + 1) + 2 = D.R.m), ∃ (M : Lat (d.bes j (σ + 1) h).V₀) (LL : Lat (d.bes j (σ + 1) h).L)
    (e : WO (d.bes j (σ + 1) h).V₀ (D.sp.X (j + 1)) →₀ ℂ), IsSelfDualC _ M ∧ IsSelfDualC _ LL ∧
    (∀ v, onS d v → OrthAt (d.bes j (σ + 1) h).o M (d.x j).L LL v) ∧ CombAt (onS d) e ∧ ∀ P₁, ∀ a ∈ GinfC (d.st (j + 1)).V,
      Vac d.c.ψ _ _ M (d.x (j + 1)).L (onS d) (comb d.c.ψ _ _ e (xiBF d j (σ + 1) h P₁ a)) ∧
      xiBF d j (σ + 1) h P₁ a =
        comb d.c.ψ _ _ (extS (d.bes j (σ + 1) h).o _ (o.cG j)) (comb d.c.ψ _ _ e (xiBF d j (σ + 1) h P₁ a))

  val2 : ∀ j σ (h : j + 2 * (σ + 1) + 2 = D.R.m), ∃ (M : Lat (d.bes (j + 1 + 1) σ (idx_step h)).V₀)
    (LL : Lat (d.bes (j + 1 + 1) σ (idx_step h)).L) (e : WO (D.sp.X (j + 1)) (d.bes (j + 1 + 1) σ (idx_step h)).V₀ →₀ ℂ),
    IsSelfDualC _ M ∧ IsSelfDualC _ LL ∧ (∀ v, onS d v → OrthAt (d.bes (j + 1 + 1) σ (idx_step h)).o M (d.x (j + 1 + 1)).L LL v) ∧
    CombAt (onS d) e ∧ ∀ P₂, ∀ a ∈ GinfC (d.st (j + 1)).V, ∀ a' ∈ GinfC (d.st (j + 1 + 1)).V,
      Vac d.c.ψ _ _ (d.x (j + 1)).L M (onS d) (comb d.c.ψ _ _ e (xiFB d j σ h P₂ a a')) ∧
      xiFB d j σ h P₂ a a' = comb d.c.ψ _ _ (extT (d.bes (j + 1 + 1) σ (idx_step h)).o _ (o.cG (j + 1)))
        (comb d.c.ψ _ _ e (xiFB d j σ h P₂ a a'))

  valLast : ∀ j (h : j + 2 * 0 + 2 = D.R.m), ∃ (e : WO (D.sp.X j) (D.sp.X (j + 1)) →₀ ℂ)
    (e' : WO (D.sp.X (j + 1)) (D.sp.X (j + 1 + 1)) →₀ ℂ), CombAt (onS d) e ∧ CombAt (onS d) e' ∧ ∀ P₁ P₂,
      BiVacAt d.c.ψ (d.x j).L (d.x (j + 1)).L (d.x (j + 1 + 1)).L (onS d) (biComb d.c.ψ _ _ _ e e'
        (lastBi (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) (xiBF d j 0 h P₁ 1) (xiTop d j h P₂))) ∧
      lastBi (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) (xiBF d j 0 h P₁ 1) (xiTop d j h P₂) =
        biComb d.c.ψ _ _ _ (o.cG j) (o.cG (j + 1)) (biComb d.c.ψ _ _ _ e e'
          (lastBi (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) (xiBF d j 0 h P₁ 1) (xiTop d j h P₂)))
def IsS (j : ℕ) (ε : ι → 𝓀[k]ˣ) : Prop :=
  ∀ ψ ∈ d.Ram j, d.S j ψ ∈ d.Ram j ∧ ∀ y, d.rd j (d.S j ψ) y =
    o.I.foldr (fun i φ => sOp (o.β j i) (o.Q j i) o.q (resChar (o.χ i) (o.hχ i) o.q) (ε i) φ) (d.rd j ψ y)
def ValAd (j σ : ℕ) (h : j + 2 * (σ + 1) + 2 = D.R.m) (ε : ι → 𝓀[k]ˣ) : Prop :=
  ∀ P₁ P₂, ∀ a ∈ GinfC (d.st (j + 1)).V, ∀ a' ∈ GinfC (d.st (j + 1 + 1)).V, ∃ C, d.IsRealS j C ∧ ∀ φ, o.Ram j φ →
    d.hand j σ h P₁ P₂ φ (a * d.t (j + 1)) (a' * d.t (j + 1 + 1)) =
      d.two j (o.I.foldr (fun i φ' => sOp (o.β j i) (o.Q j i) o.q (resChar (o.χ i) (o.hχ i) o.q) (ε i) φ') φ) C
def ValLastAd (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) (ε : ι → 𝓀[k]ˣ) : Prop :=
  ∀ P₁ P₂, ∃ C, d.IsRealS j C ∧ ∀ φ, o.Ram j φ → ∀ (F : d.top.st.CC d.c) (v : Formalism.IndefR.Links.SmT d.top.M),
    (d.B j 0 h).per d.c.ψ φ (rTrans (d.t j) (liftS (d.p j).ω (d.st (j + 1)).ν (d.st (j + 1)).fd
        (liftS (d.pT j h).ω d.top.ν d.top.fd (F.1 v) ((d.pT j h).pt P₂)) ((d.p j).pt P₁))) =
      ∫ h' in d.top.fd, F.1 v h' * d.two j (o.I.foldr (fun i φ' => sOp (o.β j i) (o.Q j i) o.q
        (resChar (o.χ i) (o.hχ i) o.q) (ε i) φ') φ) C ((d.oT (j + 1 + 1) h).emb (h', 1)) ∂d.top.ν
def withS (d : Dat D u) (S : ∀ j, Col D u j →ₗ[ℂ] Col D u j) : Dat D u := { d with S := S }
def OffTop (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (d : Dat D u) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ι : Type) (o : OffDat d k ι), d.Base → CoCpt D.sp.X' → PinOff o → RdT o → AtG o →
    ∃ S, (withS d S).Supp1 ∧ (withS d S).Supp2 ∧ (withS d S).ValS ∧ (withS d S).ValLastS ∧ (withS d S).CommTo ∧
      ∀ j, j ≤ D.R.m → ∀ ψ ∈ d.Ram j, S j ψ ∈ d.Ram j
def PosRanks (D : D7) : Prop := ∀ j, 0 < (D.sp.X j).rank
def extPairs (hX : PosRanks D) (Q : ∀ j, j ≤ D.R.m → ι → Pair k (Fin (D.sp.X j).rank)) (j : ℕ) :
    ι → Pair k (Fin (D.sp.X j).rank) :=
  if h : j ≤ D.R.m then Q j h else fun _ => stdPair k ⟨0, hX j⟩
@[reducible] def OffDat.withQ (o : OffDat d k ι) (Q : ∀ j, ι → Pair k (Fin (D.sp.X j).rank)) : OffDat d k ι := { o with Q := Q }
variable {o} {Q : ∀ j, ι → Pair k (Fin (D.sp.X j).rank)}
namespace OffTest
example {S A L : HSp D} (o : OrthDec S A L) (T : HSp D) : extS o T (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [extS, Finsupp.mapDomain_single]
  exact congrArg (Finsupp.single · 1) (map_zero (o.resS T).symm)
example (v : Pl D) : offS d v ↔ ¬ onS d v := Iff.rfl
example (H : PinOff o) {v : Pl D} (hv : o.atT v) : offS d v := by
  obtain ⟨i, rfl⟩ := hv
  exact H.off i
example (o : OffDat d k Empty) (j : ℕ) (ε : Empty → 𝓀[k]ˣ) :
    IsS o j ε ↔ ∀ ψ ∈ d.Ram j, d.S j ψ ∈ d.Ram j ∧ ∀ y, d.rd j (d.S j ψ) y = d.rd j ψ y := by
  have : o.I = [] := List.eq_nil_iff_forall_not_mem.2 fun i => i.elim
  simp only [IsS, this, List.foldr_nil]
end OffTest
end GlobalTheory.FinPl
end


