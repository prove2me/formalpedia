-- Prove2me | Definitions.hex_6e.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_UnimodularTower
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_UnimodularTower
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T20:52:06.421498+00:00
-- url     : https://prove2.me/theorems/6ee9beaf-1659-5dd4-be46-0ffb27fe9186
-- title:
--   Unimodular Tower
-- statement:
--   Definitions and structural lemmas for Unimodular Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/UnimodularTower.lean

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_a0.Thm_Formalism_MainNotions_product_first_zeroth_parts_MramI_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChainOnto
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev Fn (D : D7) (u : D.what₂.Word) (i : ℕ) : Type := Formalism.MainNotions.product_first_zeroth_parts.Fn D u i
abbrev Fm (D : D7) (u : D.what₂.Word) (i : ℕ) : Submodule ℂ (Fn D u i) := (D.fm u).Fi i
abbrev Ram (D : D7) (u : D.what₂.Word) (i : ℕ) : Submodule ℂ (Fn D u i) := Formalism.MainNotions.product_first_zeroth_parts.MramI D u i
abbrev Eps (D : D7) (u : D.what₂.Word) : Type := ∀ v : (D.mem u).A.vT, ((D.mem u).A.Fv v)ˣ
def ffStar (D : D7) (u : D.what₂.Word) (i : ℕ) (ε : Eps D u) : Fn D u i →ₗ[ℂ] Fn D u i :=
  (Finset.univ : Finset (D.mem u).A.vT).toList.foldr (fun v g =>
    (Formalism.MainNotions.product_first_zeroth_parts.dia D u i v (ε v) ∘ₗ Formalism.MainNotions.product_first_zeroth_parts.Uop D u i v ∘ₗ Formalism.MainNotions.product_first_zeroth_parts.GsD D u i v) ∘ₗ g) LinearMap.id
structure Passage (D : D7) (u : D.what₂.Word) : Prop where
  ff_ram : ∀ i, i + 2 ≤ D.R.m → ∀ ε, ∀ φ ∈ Ram D u i, ffStar D u i ε φ ∈ Ram D u i
  ker_ram : ∀ i, i + 3 ≤ D.R.m → ∀ φ ∈ Ram D u i, Formalism.MainNotions.product_first_zeroth_parts.KT D u i φ ∈ Ram D u (i + 1)
  comm : ∀ i, i + 3 ≤ D.R.m → ∃ a : ℂ, a ≠ 0 ∧ ∀ ε, ∀ φ ∈ Ram D u i,
    ffStar D u (i + 1) ε (Formalism.MainNotions.product_first_zeroth_parts.KT D u i φ) = a • Formalism.MainNotions.product_first_zeroth_parts.KT D u i (ffStar D u i ε φ)
  bij : ∀ ε, Set.BijOn (ffStar D u 0 ε) (Ram D u 0) (Ram D u 0)
def IsSharp (c : Com D) : Prop :=
  (∃ pb, Lev.IsTypePlaces D.host.g pb c.Pg) ∧
  ∃ ψ0 : ∀ PP : Pl D.host.E, AddChar (kP PP) ℂ, IsGenericPsi c.Pg ψ0 ∧
    ∃ π : Equiv.Perm (Fin D.R.r), IsSymOrd D.R.rS D.R.k π ∧
      (∀ g, g ∈ c.P.H ↔ reord π g ∈ (PsharpSym c.Pg D.R.r D.R.rS D.R.k ψ0).H) ∧
      ∀ g hg hg', c.P.chi ⟨g, hg⟩ = (PsharpSym c.Pg D.R.r D.R.rS D.R.k ψ0).chi ⟨reord π g, hg'⟩
def colPar (D : D7) (u : D.what₂.Word) (j : ℕ) : D.what₂.Tau → SPar :=
  (TPar.ofWord D u (Ptw D).eta (Ptw D).eta_half).Xpar j
def Represents (L : HSp D) (a : D.host.E) : Prop := ∃ z : Fin L.rank → D.host.E, star z ⬝ᵥ L.gram *ᵥ z = a
def dcos {V : HSp D} (R : Subgroup (GA D V)) (b : GA D V) (K : Subgroup (GA D V)) : Set (GA D V) :=
  {h | ∃ r ∈ R, ∃ x ∈ GinfC V, ∃ κ ∈ K, h = r * x * b * κ}
def Unimod {V : HSp D} (R : Subgroup (GA D V)) (μ : Measure R) : Prop :=
  IsClosed (R : Set (GA D V)) ∧ μ.IsHaarMeasure ∧ μ.IsInvInvariant
structure RowOn (V : HSp D) where
  par : D.what₂.Tau → SPar
  M : DSModel V par
  Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)
  β : GL (Fin V.rank) (Lev.EAf D)
  L : LevDat D.host.E ℂ V.rank
  ν : Measure (GA D V)
  fd : Set (GA D V)
abbrev RowOn.st {V : HSp D} (r : RowOn V) : PiLocalization₂ D := ⟨V, r.par, r.M, r.Λ, r.β, r.L, r.ν, r.fd⟩
abbrev RowOn.lev {V : HSp D} (r : RowOn V) : Subgroup (GA D V) := Lev.levG V r.β r.L
structure RowOn.Is (c : Com D) (j : ℕ) {V : HSp D} (r : RowOn V) : Prop where
  is : r.st.Is c j
  rapid : ∀ (y : r.st.CC c) w, RapidDec V (PiLocalization₂.val y w)
structure ColOn (c : Com D) (u : D.what₂.Word) (X : HSp D) (j : ℕ) where
  M : DSModel X (colPar D u j)
  K : Subgroup (GA D X)
  a : Fm D u j →ₗ[ℂ] MultT c.θ M (K : Set (GA D X)) (fun _ => 1)
variable {c : Com D} {u : D.what₂.Word}
abbrev ColOn.sc {X : HSp D} {j : ℕ} (A : ColOn c u X j) (φ : Fm D u j) (v : SmT A.M) : GA D X → ℂ :=
  (A.a φ : SmT A.M →ₗ[ℂ] (GA D X → ℂ)) v
structure ColOn.Is {X : HSp D} {j : ℕ} (A : ColOn c u X j) : Prop where
  rank : X.rank = D.R.N j
  sig : ∀ τ : D.host.E →+* ℂ, X.sig τ = (D.R.N j, 0)
  fin : A.K ≤ GfC X
  opn : ∃ U : Subgroup (GA D X), IsOpen (U : Set (GA D X)) ∧ U ⊓ GfC X ≤ A.K
  inj : Function.Injective A.a
  cont : ∀ φ v, IsContAut X (A.sc φ v)
structure ColStep {X X' : HSp D} {j : ℕ} (A : ColOn c u X j) (A' : ColOn c u X' (j + 1)) where
  om : Om X X'
  f : WO X X' → ℂ
  it : PolF D X'.rank X.rank →ₗ[ℂ] SmT A.M →ₗ[ℂ] SmT A'.M
section ColStep
variable {X X' : HSp D} {j : ℕ} {A : ColOn c u X j} {A' : ColOn c u X' (j + 1)}
def ColStep.pt (k : ColStep A A') : PolF D X'.rank X.rank → (WO X X' → ℂ) :=
  pureTensorO c.ψ c.θ X X' (cart A.M) (cart A'.M) (onb A.M) (onb A'.M) k.f
def ColStep.lift (k : ColStep A A') (vol : Vol X) (φ : GA D X → ℂ) (P : PolF D X'.rank X.rank) : GA D X' → ℂ :=
  liftT k.om vol.μ vol.𝓕 φ (k.pt P)
structure ColStep.Is (k : ColStep A A') (vol : Vol X) : Prop where
  weil : IsWeilDatumO c.ψ X X' (c.μ (j + 1)) (c.μ (j + 1)) k.om
  theta : ∀ P, IsThetaFunO c.ψ X X' (k.pt P)
  maps : ∀ φ ∈ Fm D u j, Formalism.MainNotions.product_first_zeroth_parts.KT D u j φ ∈ Fm D u (j + 1)
  it_ne : k.it ≠ 0
  sum : ∀ (φ : Fm D u j) (φ' : Fm D u (j + 1)), (φ' : Fn D u (j + 1)) = Formalism.MainNotions.product_first_zeroth_parts.KT D u j φ →
    ∀ P v, k.lift vol (A.sc φ v) P = A'.sc φ' (k.it P v)
end ColStep
structure RowStep (j : ℕ) {V V₀ W W₀ : HSp D} {ρ σ : ℕ} {r : RowOn V} {r' : RowOn W} (p : ChainOnto.Step c r.st r'.st)
    (s : Unf.Step c.ψ V V₀ W W₀ ρ σ) : Prop where
  is : p.Is j
  onto : r.st.KF ≤ Submodule.span ℂ {x | ∃ P, ∃ w ∈ r'.st.KF, x = p.It P w}
  χV : s.χV = c.chS j
  χW : s.χW = c.chT j
  om : s.om = p.ω
  μ : s.vW.μ = r'.ν
  fd : s.vW.𝓕 = r'.fd
structure Node (c : Com D) (u : D.what₂.Word) (ρ j : ℕ) where
  B : BesLev D ρ
  row : RowOn B.V
  col : ColOn c u B.A j
  b : GA D B.V
structure Node.Is {ρ j : ℕ} (N : Node c u ρ j) : Prop where
  row : N.row.Is c j
  col : N.col.Is
  line : Represents N.B.L (-((D.mem u).A.T : D.host.E))
  base : N.b ∈ GfC N.B.V
  unimod : Unimod (besGrp N.B.d N.B.o) N.B.μR
structure Dbl {σ j : ℕ} (N : Node c u (σ + 1) j) (N' : Node c u σ (j + 1 + 1)) where
  J : JacLev D (σ + 1)
  row : RowOn J.W
  col : ColOn c u J.W₀ (j + 1)
  b : GA D J.W
  s₁ : StepBF c.ψ N.B J
  s₂ : StepFB c.ψ J N'.B
  l : Link N.B N'.B.L N'.B.ζ
  vL : VolM D N'.B.L.rank J.W₀.rank
  p₁ : ChainOnto.Step c N.row.st row.st
  p₂ : ChainOnto.Step c row.st N'.row.st
  k₁ : ColStep N.col col
  k₂ : ColStep col N'.col
  ε : Eps D u
section Dbl
variable {σ j : ℕ} {N : Node c u (σ + 1) j} {N' : Node c u σ (j + 1 + 1)}
def Dbl.hand (d : Dbl N N') (P₁ : PolF D d.J.W.rank N.B.V.rank) (P₂ : PolF D N'.B.V.rank d.J.W.rank) (φ : GA D N.B.A → ℂ)
    (g : GA D N.B.V) (h₁ : GA D d.J.W) (h₂ : GA D N'.B.V) : GA D N'.B.A → ℂ :=
  Chain.hand d.s₁ d.s₂ d.l d.vL (d.p₁.pt P₁) (d.p₂.pt P₂) φ g h₁ h₂
structure Dbl.Is (d : Dbl N N') : Prop where
  row : d.row.Is c (j + 1)
  col : d.col.Is
  base : d.b ∈ GfC d.J.W
  unimod : Unimod (jacGrp d.J.d) d.J.μR
  step₁ : RowStep (j + 1) d.p₁ d.s₁
  step₂ : RowStep (j + 1 + 1) d.p₂ d.s₂
  ker₁ : d.k₁.Is N.B.vA
  ker₂ : d.k₂.Is d.J.v0
  supp₁ : ∀ P₁ P₂ (φ : Fm D u j), (φ : Fn D u j) ∈ Ram D u j → ∀ v, ∀ x ∈ GinfC N.B.V,
    ∀ h₁ ∉ dcos (jacGrp d.J.d) d.b d.row.lev, ∀ h₂, d.hand P₁ P₂ (N.col.sc φ v) (x * N.b) h₁ h₂ = 0
  supp₂ : ∀ P₁ P₂ (φ : Fm D u j), (φ : Fn D u j) ∈ Ram D u j → ∀ v, ∀ x ∈ GinfC N.B.V, ∀ x₁ ∈ GinfC d.J.W,
    ∀ h₂ ∉ dcos (besGrp N'.B.d N'.B.o) N'.b N'.row.lev, d.hand P₁ P₂ (N.col.sc φ v) (x * N.b) (x₁ * d.b) h₂ = 0
  val : ∀ P₁ P₂, ∀ x ∈ GinfC N.B.V, ∀ x₁ ∈ GinfC d.J.W, ∀ x₂ ∈ GinfC N'.B.V,
    ∃ (n : ℕ) (Q₁ : Fin n → PolF D d.J.W₀.rank N.B.A.rank) (Q₂ : Fin n → PolF D N'.B.A.rank d.J.W₀.rank),
      ∀ φ φ' : Fm D u j, (φ : Fn D u j) ∈ Ram D u j → (φ' : Fn D u j) = ffStar D u j d.ε φ → ∀ v,
        d.hand P₁ P₂ (N.col.sc φ v) (x * N.b) (x₁ * d.b) (x₂ * N'.b) =
          ∑ i, d.k₂.lift d.J.v0 (d.k₁.lift N.B.vA (N.col.sc φ' v) (Q₁ i)) (Q₂ i)
end Dbl
structure Fin2 {j : ℕ} (N : Node c u 0 j) {T : HSp D} (top : RowOn T) where
  t : Last c.ψ T N.B
  row : RowOn t.J.W
  col₁ : ColOn c u t.J.W (j + 1)
  X : HSp D
  L : HSp D
  o : OrthDec X T L
  col₂ : ColOn c u X (j + 1 + 1)
  p₁ : ChainOnto.Step c N.row.st row.st
  p₂ : ChainOnto.Step c row.st top.st
  k₁ : ColStep N.col col₁
  k₂ : ColStep col₁ col₂
  ε : Eps D u
  ι : (D.mem u).P.Mt ≃ₗ[ℂ] top.st.CC c
  br : SmT col₂.M →ₗ[ℂ] SmT top.M →ₗ[ℂ] ℂ
section Fin2
variable {j : ℕ} {N : Node c u 0 j} {T : HSp D} {top : RowOn T}
def Fin2.inner (e : Fin2 N top) (P₁ : PolF D e.t.J.W.rank N.B.V.rank) (P₂ : PolF D T.rank e.t.J.W.rank) (φ : GA D N.B.A → ℂ)
    (g : GA D N.B.V) (h' : GA D T) : ℂ :=
  ∫ h in e.t.s.vW.𝓕, e.t.om (h, h') (e.p₂.pt P₂) 0 * (∫ h₀ in N.B.vA.𝓕,
    φ h₀ * e.t.s.om (embA N.B.d N.B.o h₀, h) (e.t.s.om (g, 1) (e.p₁.pt P₁)) 0 ∂N.B.vA.μ) ∂e.t.s.vW.μ
structure Fin2.Is (e : Fin2 N top) : Prop where
  idx : j + 1 + 1 = D.R.m
  row : e.row.Is c (j + 1)
  top_is : top.st.Is c (j + 1 + 1)
  top_cont : ∀ (y : top.st.CC c) w, IsContAut T (PiLocalization₂.val y w)
  col₁ : e.col₁.Is
  col₂ : e.col₂.Is
  line : e.L.rank = 1 ∧ Represents e.L ((D.mem u).A.T : D.host.E)
  step₁ : RowStep (j + 1) e.p₁ e.t.s
  is₂ : e.p₂.Is (j + 1 + 1)
  onto₂ : e.row.st.KF ≤ Submodule.span ℂ {x | ∃ P, ∃ w ∈ top.st.KF, x = e.p₂.It P w}
  χS : e.t.χS = c.chS (j + 1 + 1)
  χT : e.t.χT = c.chT (j + 1 + 1)
  om : e.t.om = e.p₂.ω
  μ : e.t.vT.μ = top.ν
  fd : e.t.vT.𝓕 = top.fd
  ker₁ : e.k₁.Is N.B.vA
  ker₂ : e.k₂.Is e.t.s.vW
  val : ∀ P₁ P₂, ∀ x ∈ GinfC N.B.V,
    ∃ (n : ℕ) (Q₁ : Fin n → PolF D e.t.J.W.rank N.B.A.rank) (Q₂ : Fin n → PolF D e.X.rank e.t.J.W.rank),
      ∀ φ φ' : Fm D u j, (φ : Fn D u j) ∈ Ram D u j → (φ' : Fn D u j) = ffStar D u j e.ε φ → ∀ v h',
        e.inner P₁ P₂ (N.col.sc φ v) (x * N.b) h' =
          ∑ i, e.k₂.lift e.t.s.vW (e.k₁.lift N.B.vA (N.col.sc φ' v) (Q₁ i)) (Q₂ i) (e.o.emb (h', 1))
  br_ne : e.br ≠ 0
  period : ∀ (φ : Fm D u (j + 1 + 1)) (φ' : Fn D u D.R.m), HEq φ' (φ : Fn D u (j + 1 + 1)) → ∀ (F : (D.mem u).P.Mt) v w,
    ∫ h' in top.fd, PiLocalization₂.val (e.ι F) w h' * e.col₂.sc φ v (e.o.emb (h', 1)) ∂top.ν = e.br v w * (D.mem u).P.Ptil φ' F
end Fin2
inductive Tower (c : Com D) (u : D.what₂.Word) {T : HSp D} (top : RowOn T) : (ρ j : ℕ) → Node c u ρ j → Type 1
  | last {j : ℕ} {N : Node c u 0 j} (e : Fin2 N top) : Tower c u top 0 j N
  | step {σ j : ℕ} {N : Node c u (σ + 1) j} (N' : Node c u σ (j + 1 + 1)) (d : Dbl N N')
      (t : Tower c u top σ (j + 1 + 1) N') : Tower c u top (σ + 1) j N
inductive Tower.Is {T : HSp D} {top : RowOn T} : {ρ j : ℕ} → {N : Node c u ρ j} → Tower c u top ρ j N → Prop
  | last {j : ℕ} {N : Node c u 0 j} (e : Fin2 N top) (hN : N.Is) (he : e.Is) : Tower.Is (.last e)
  | step {σ j : ℕ} {N : Node c u (σ + 1) j} (N' : Node c u σ (j + 1 + 1)) (d : Dbl N N') (t : Tower c u top σ (j + 1 + 1) N')
      (hN : N.Is) (hd : d.Is) (ht : t.Is) : Tower.Is (.step N' d t)
def LinkP {ρ : ℕ} (N : Node c u ρ 0) : Prop :=
  ∃ (cj : N.row.st.CC c →ₗ⋆[ℂ] D.s.HH) (U : Ram D u 0 →ₗ[ℂ] D.s.Cu u) (ℓ : SmT N.col.M →ₗ[ℂ] SmT N.row.M →ₗ[ℂ] ℂ),
    Function.Bijective cj ∧ Function.Injective U ∧ (∀ φ, U φ ∈ ramCu D u) ∧ (∃ v, ∃ w ∈ N.row.st.KF, ℓ v w ≠ 0) ∧
    ∀ (φ : Fm D u 0) (h : (φ : Fn D u 0) ∈ Ram D u 0) (e : N.row.st.CC c) v w,
      N.B.per c.ψ (N.col.sc φ v) (rTrans N.b (PiLocalization₂.val e w)) = ℓ v w * ⟪cj e, D.s.Pu u (U ⟨φ, h⟩)⟫_ℂ
def Laws (D : D7) (u : D.what₂.Word) : Prop :=
  Passage D u ∧ ∃ c : Com D, c.Is ∧ IsSharp c ∧ ∃ (T : HSp D) (top : RowOn T) (N : Node c u D.R.rS 0)
    (t : Tower c u top D.R.rS 0 N), t.Is ∧ LinkP N
def Suffices (D : D7) (u : D.what₂.Word) : Prop :=
  GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.NodeGap D → DoubleStep D → LastLaw D → LevelLaw D → ChainOnto.OntoAll D → Laws D u → GlobalTheory.Core.Rk.KerIncl D u
example (D : D7) : 0 + 2 * D.R.rS + 2 = D.R.m := by
  obtain ⟨t, ht⟩ := D.R.m_even
  have h2 := D.R.two_le_m
  simp only [Ranks.rS]
  omega
example {V : HSp D} (R K : Subgroup (GA D V)) (b : GA D V) : b ∈ dcos R b K :=
  ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simp⟩
example (D : D7) (u : D.what₂.Word) : Ram D u 0 = (D.mem u).A.Mram := Formalism.MainNotions.product_first_zeroth_parts.MramI_zero D u
end GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower
end


