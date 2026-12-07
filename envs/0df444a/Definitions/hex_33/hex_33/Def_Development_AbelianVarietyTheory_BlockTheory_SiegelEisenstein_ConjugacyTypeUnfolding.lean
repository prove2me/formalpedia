-- Prove2me | Definitions.hex_33.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_ConjugacyTypeUnfolding
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_ConjugacyTypeUnfolding
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T20:54:47.412262+00:00
-- url     : https://prove2.me/theorems/3333517c-4266-5452-813b-e0f50bc987eb
-- title:
--   Conjugacy Type Unfolding
-- statement:
--   Definitions and structural lemmas for Conjugacy Type Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/ConjugacyTypeUnfolding.lean

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinPinned
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_43.hex_81.Thm_Formalism_IndefR_RationalEmbedding_iota_symm_isBridge
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_44.hex_be.Thm_Formalism_L2_SG_AdBridge_tauF_tmul
import Theorems.hex_7e.hex_8c.Thm_Formalism_L2_SG_AdBridge_thetaV_tmul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclAnisotropic
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_b6.hex_f4.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclY
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_MixModel_OrthDec_emb_jB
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
import Theorems.hex_8e.hex_8e.Thm_GlobalTheory_MixPer_embA_apply
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec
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
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer
open Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism.L2.SG.HidaSetting (HidaSetting rv incl)
open Formalism.L2.SG.InstExistsPf (instOf)
open Formalism.L2.SG.RowsJoinPinned (iotaX castGA)
open Formalism.MainNotions.S (AutInst uMat)
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyTypeUnfolding
variable {D : D7}
def castV {I I' : AutInst} (h : I = I') (x : Fin I.n → I.E) : Fin I'.n → I'.E := h ▸ x
def crdY {I : AutInst} (h : I = instOf D) (x : Fin I.n → I.E) : Fin (D.sp.Y 0).rank → D.host.E := castV h x
theorem fix_of_fix {I : AutInst} (h : I = instOf D) (x : Fin I.n → I.E) (g : GA D (D.sp.Y 0))
    (hg : Formalism.L2.Theta.mt (D.sp.Y 0) g *ᵥ ratV (crdY h x) = ratV (crdY h x)) :
    (∀ v, uMat ((((Formalism.IndefR.RationalEmbedding.iota D).trans (castGA h.symm)) g).1 v) *ᵥ rv I v x = rv I v x) ∧
      I.fmat (((Formalism.IndefR.RationalEmbedding.iota D).trans (castGA h.symm)) g).2 *ᵥ incl I x = incl I x := by
  subst h
  obtain ⟨h1, h2⟩ := Formalism.IndefR.RationalEmbedding.iota_symm_isBridge D (Formalism.IndefR.RationalEmbedding.iota D g)
  have hs : (Formalism.IndefR.RationalEmbedding.iota D).symm (Formalism.IndefR.RationalEmbedding.iota D g) = g :=
    (Formalism.IndefR.RationalEmbedding.iota D).symm_apply_apply g
  have h1 := fun v => (h1 v).trans (congrArg (fun t => Formalism.L2.SG.AdBridge.ofHAInf (instOf D) t v) hs)
  have h2 := h2.trans (congrArg (Formalism.L2.SG.AdBridge.ofHAFin (instOf D)) hs)
  have hg' : Formalism.L2.SG.AdBridge.hmat (instOf D) g *ᵥ (fun i => (1 : AF (instOf D).F) ⊗ₜ[(instOf D).F] x i) =
      fun i => (1 : AF (instOf D).F) ⊗ₜ[(instOf D).F] x i := hg
  have key : ∀ {R : Type} [CommRing R] (t : AF (instOf D).F ⊗[(instOf D).F] (instOf D).E →+* R),
      (Formalism.L2.SG.AdBridge.hmat (instOf D) g).map t *ᵥ (fun i => t ((1 : AF (instOf D).F) ⊗ₜ[(instOf D).F] x i)) =
        fun i => t ((1 : AF (instOf D).F) ⊗ₜ[(instOf D).F] x i) := by
    intro R _ t
    funext i
    have := congrArg t (congrFun hg' i)
    rw [RingHom.map_mulVec] at this
    exact this
  refine ⟨fun v => ?_, ?_⟩
  · change uMat ((Formalism.IndefR.RationalEmbedding.iota D g).1 v) *ᵥ _ = _
    have k := key (Formalism.L2.SG.AdBridge.thetaV (instOf D) v)
    simp only [Formalism.L2.SG.AdBridge.thetaV_tmul, map_one, one_mul] at k
    have hP : (instOf D).P v * ((instOf D).P v)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 ((instOf D).P_unit v))
    refine (congrArg (· *ᵥ rv (instOf D) v x) (h1 v)).trans ?_
    change (((instOf D).P v)⁻¹ * (Formalism.L2.SG.AdBridge.hmat (instOf D) g).map (Formalism.L2.SG.AdBridge.thetaV (instOf D) v) *
      (instOf D).P v) *ᵥ _ = _
    rw [rv, Matrix.mulVec_mulVec, Matrix.mul_assoc, hP, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, k]
  · change (instOf D).fmat (Formalism.IndefR.RationalEmbedding.iota D g).2 *ᵥ _ = _
    have k := key (Formalism.L2.SG.AdBridge.tauF (instOf D))
    simp only [Formalism.L2.SG.AdBridge.tauF_tmul] at k
    exact (congrArg (· *ᵥ incl (instOf D) x) h2).trans k
section Frame
variable (X : HidaSetting D) (h : X.B.I = instOf D) (u : D.what₂.Word) {V₀ A L : HSp D}
  (d : HypDec (D.sp.Y 0) V₀ D.R.rS) (o : OrthDec V₀ A L) (ζ : Fin L.rank → D.host.E)
structure IsFrame : Prop where
  e_eq : ∀ a i, d.e i a = crdY h (X.eR a) i
  f_eq : ∀ a i, d.e' i a = crdY h (X.fR a) i
  line : IsLineVec L ζ
  z_eq : d.i₀ *ᵥ vecB o ζ = crdY h (X.zR u)
variable {X h u d o ζ}
theorem embA_fix (hF : IsFrame X h u d o ζ) (a : GA D A) (x : Fin X.B.I.n → X.B.I.E) (hx : x ∈ fixSet X u) :
    Formalism.L2.Theta.mt (D.sp.Y 0) (embA d o a) *ᵥ ratV (crdY h x) = ratV (crdY h x) := by
  rcases hx with (⟨b, rfl⟩ | ⟨b, rfl⟩) | rfl
  · have e : ratV (crdY h (X.eR b)) = fun i => d.jX i b := funext fun i => congrArg (incA D) (hF.e_eq b i).symm
    rw [e]
    exact funext fun i => congrFun (congrFun (d.wittDecomp_anisotropicEmbedding_inclX (o.emb (a, 1))) i) b
  · have e : ratV (crdY h (X.fR b)) = fun i => d.jY i b := funext fun i => congrArg (incA D) (hF.f_eq b i).symm
    rw [e]
    exact funext fun i => congrFun (congrFun (d.wittDecomp_anisotropicEmbedding_inclY (o.emb (a, 1))) i) b
  · have e : Formalism.L2.Theta.mt (D.sp.Y 0) (embA d o a) ⬝ (d.j0 ⬝ o.jB) = d.j0 ⬝ o.jB := by
      rw [embA_apply, ← Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclAnisotropic, Matrix.mul_assoc, o.emb_jB, mt_one, Matrix.mul_one]
    rw [← hF.z_eq, vecB, ratV_mulVec, ratV_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact (congrArg (· *ᵥ ratV ζ) ((Matrix.mul_assoc _ _ _).trans e)).trans (Matrix.mulVec_mulVec _ _ _).symm
def toH (hF : IsFrame X h u d o ζ) (a : GA D A) : Hinf X u × Hfin X u :=
  (⟨(iotaX X h (embA d o a)).1, fun v x hx => (fix_of_fix h x _ (embA_fix hF a x hx)).1 v⟩,
   ⟨(iotaX X h (embA d o a)).2, fun x hx => (fix_of_fix h x _ (embA_fix hF a x hx)).2⟩)
def scalForm (hF : IsFrame X h u d o ζ) (hK : X.LevelSubgroupCharacter) (T : Cu X u hK) (ξ : X.Vpi u) : GA D A → ℂ :=
  fun a => (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) ξ (toH hF a)
end Frame
def transl (X : HidaSetting D) (h : X.B.I = instOf D) (u : D.what₂.Word) (f : X.B.I.GA → ℂ) (y : X.B.I.Ginf) :
    GA D (D.sp.Y 0) → ℂ :=
  fun g => f (iotaX X h g * (y, X.xu u))
structure IsConjType (X : HidaSetting D) (f : X.B.I.GA → ℂ) : Prop where
  cont : Continuous f
  bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  left : ∀ γ ∈ X.B.I.GFset, ∀ x, f (γ * x) = f x
  right : ∀ κ ∈ X.K2, ∀ x, f (x * (1, κ)) = star (X.chi2 κ) * f x
def thetaS (D : D7) : D.host.E := 1 / ((D.host.g 0 * D.host.g 1 : ℕ) : D.host.E)
section Per
variable {X : HidaSetting D} {h : X.B.I = instOf D} {u : D.what₂.Word} {V₀ A L : HSp D}
  {d : HypDec (D.sp.Y 0) V₀ D.R.rS} {o : OrthDec V₀ A L} {ζ : Fin L.rank → D.host.E}
  (hF : IsFrame X h u d o ζ) (hK : X.LevelSubgroupCharacter) (ψ : AddChar (AF D.host.F) ℂ)
  (μ : Measure (GA D A)) (𝓕 : Set (GA D A)) (ν : Measure (flagN d)) (𝓝 : Set (flagN d))
  (T : Cu X u hK) (f : X.B.I.GA → ℂ)
def perFun (y : X.B.I.Ginf) : GA D A → flagN d → ℂ :=
  besFun ψ (thetaS D) d o ζ (scalForm hF hK T (X.Wu u y)) (transl X h u f y)
def perAt (y : X.B.I.Ginf) : ℂ :=
  besPer ψ (thetaS D) d o ζ μ 𝓕 ν 𝓝 (scalForm hF hK T (X.Wu u y)) (transl X h u f y)
def Unfolds (Dt : Set X.B.I.GA) (c : ℝ) : Prop :=
  (∀ y, AbsConv μ 𝓕 ν 𝓝 (perFun hF hK ψ T f y)) ∧
  Integrable (perAt hF hK ψ μ 𝓕 ν 𝓝 T f) (X.nuQ u) ∧
  (∀ᵐ x ∂((X.B.I.muA X.B.μf).restrict X.B.fund), Summable fun δ : Dt => ‖Ph X u hK T ((δ : X.B.I.GA) * x)‖) ∧
  Integrable (fun x => f x * Pser X u hK Dt T x) ((X.B.I.muA X.B.μf).restrict X.B.fund) ∧
  ∫ x in X.B.fund, f x * Pser X u hK Dt T x ∂(X.B.I.muA X.B.μf) =
    (c : ℂ) * ∫ y, perAt hF hK ψ μ 𝓕 ν 𝓝 T f y ∂(X.nuQ u) ∧
  (MemLp (Pser X u hK Dt T) 2 ((X.B.I.muA X.B.μf).restrict X.B.fund) →
    ∀ φ : X.B.I.L2 X.B.μf X.B.fund, (φ : X.B.I.GA → ℂ) =ᵐ[(X.B.I.muA X.B.μf).restrict X.B.fund] (fun x => star (f x)) →
      ⟪φ, PuFun X u hK Dt T⟫_ℂ = (c : ℂ) * ∫ y, perAt hF hK ψ μ 𝓕 ν 𝓝 T f y ∂(X.nuQ u))
end Per
def Stmt : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = instOf D) (hK : X.LevelSubgroupCharacter)
    (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
    ∀ (u : D.what₂.Word) (V₀ A L : HSp D) (d : HypDec (D.sp.Y 0) V₀ D.R.rS) (o : OrthDec V₀ A L)
      (ζ : Fin L.rank → D.host.E) (hF : IsFrame X h u d o ζ)
      (μ : Measure (GA D A)) (ν : Measure (flagN d)), μ.IsHaarMeasure → ν.IsHaarMeasure →
      ∃ c : ℝ, 0 < c ∧
        ∀ (𝓕 : Set (GA D A)) (𝓝 : Set (flagN d)), IsFundamentalDomain (GQ A) 𝓕 μ →
          IsFundamentalDomain (NFlagQ (D.sp.Y 0) d.e) 𝓝 ν →
          ∀ Dt : Set X.B.I.GA, IsReps X u Dt →
            ∀ (T : Cu X u hK) (f : X.B.I.GA → ℂ), IsConjType X f → Unfolds hF hK ψ μ 𝓕 ν 𝓝 T f Dt c
example (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter) (Dt : Set X.B.I.GA) (T : Cu X u hK) (f : X.B.I.GA → ℂ)
    (hm : MemLp (Pser X u hK Dt T) 2 ((X.B.I.muA X.B.μf).restrict X.B.fund)) (φ : X.B.I.L2 X.B.μf X.B.fund)
    (hφ : (φ : X.B.I.GA → ℂ) =ᵐ[(X.B.I.muA X.B.μf).restrict X.B.fund] (fun x => star (f x))) :
    ⟪φ, PuFun X u hK Dt T⟫_ℂ = ∫ x in X.B.fund, f x * Pser X u hK Dt T x ∂(X.B.I.muA X.B.μf) := by
  have e : PuFun X u hK Dt T = hm.toLp _ := dif_pos hm
  rw [e, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ, hm.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]
example {X : HidaSetting D} {h : X.B.I = instOf D} {u : D.what₂.Word} {V₀ A L : HSp D} {d : HypDec (D.sp.Y 0) V₀ D.R.rS}
    {o : OrthDec V₀ A L} {ζ : Fin L.rank → D.host.E} (hF : IsFrame X h u d o ζ) : toH hF 1 = 1 := by
  have e : iotaX X h (embA d o 1) = 1 := by rw [map_one, map_one]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
end GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyTypeUnfolding
end


