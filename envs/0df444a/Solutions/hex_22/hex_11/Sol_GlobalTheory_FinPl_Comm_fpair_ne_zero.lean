-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.fpair_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:47:37.642303+00:00
-- url     : https://prove2.me/submissions/8077da13-9ddc-482b-a2b8-34756f75b3d7

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IndicatorFunctionIdentity
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Theorems.hex_64.hex_5a.Thm_GlobalTheory_FinPl_Comm_isCompact_lat
import Theorems.hex_32.hex_f6.Thm_GlobalTheory_FinPl_Comm_dual_compact_open
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4b.hex_b4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IndicatorFunctionIdentity_isOpen_lat
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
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
import Theorems.hex_5e.hex_d8.Thm_GlobalTheory_SplitWeil_exists_cball_addChar_eq_one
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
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


section
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.IndefiniteRowSideFullHecke.IndicatorFunctionIdentity
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (InDual)
open scoped Pointwise Topology
namespace GlobalTheory.FinPl.Comm
section General
variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] [T2Space X]
end General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [MeasurableSpace k] [BorelSpace k]
private theorem exists_valuation_lt_subset_of_mem_nhds_zero (G : Set (n → k)) (hG : G ∈ 𝓝 (0 : n → k)) :
    ∃ γ : ValueGroupWithZero k, γ ≠ 0 ∧ ∀ z : n → k, (∀ i, valuation k (z i) < γ) → z ∈ G := by
  rw [nhds_pi, Filter.mem_pi'] at hG
  obtain ⟨I, t, ht, hsub⟩ := hG
  have hV : (⋂ i, t i) ∈ 𝓝 (0 : k) := Filter.iInter_mem.mpr ht
  obtain ⟨γ, hγ, hγV⟩ := (IsValuativeTopology.hasBasis_nhds_zero' k).mem_iff.mp hV
  refine ⟨γ, hγ, fun z hz => hsub fun i _ => ?_⟩
  exact Set.mem_iInter.mp (hγV (hz i)) i
private theorem measurableSet_of_isCompact_of_mem_nhds_of_add_mem (G : Set (n → k)) (hK : IsCompact G) (hG : G ∈ 𝓝 (0 : n → k))
    (hadd : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G) : MeasurableSet G := by
  obtain ⟨γ, hγ, hbox⟩ := exists_valuation_lt_subset_of_mem_nhds_zero G hG
  have hball : ∀ a : k, IsOpen {x : k | valuation k (x - a) < γ} := by
    intro a
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    rw [IsValuativeTopology.mem_nhds_iff']
    refine ⟨Units.mk0 γ hγ, fun z hz => ?_⟩
    have := Valuation.map_add_lt (valuation k) hz hx
    simpa [sub_add_sub_cancel] using this
  have hcopen : ∀ g : n → k, IsOpen (Set.univ.pi fun i => {x : k | valuation k (x - g i) < γ}) :=
    fun g => isOpen_set_pi Set.finite_univ fun i _ => hball (g i)
  have hcmeas : ∀ g : n → k, MeasurableSet (Set.univ.pi fun i => {x : k | valuation k (x - g i) < γ}) :=
    fun g => MeasurableSet.univ_pi fun i => (hball (g i)).measurableSet
  have hcov : G ⊆ ⋃ g ∈ G, Set.univ.pi fun i => {x : k | valuation k (x - g i) < γ} := by
    intro g hg
    refine Set.mem_biUnion hg (Set.mem_univ_pi.mpr fun i => ?_)
    simpa [zero_lt_iff] using hγ
  obtain ⟨b, hbG, hbfin, hbcov⟩ := hK.elim_finite_subcover_image (fun g _ => hcopen g) hcov
  have heq : G = ⋃ g ∈ b, Set.univ.pi fun i => {x : k | valuation k (x - g i) < γ} := by
    refine Set.Subset.antisymm hbcov ?_
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨g, hg, hzg⟩ := hz
    have hzg' := Set.mem_univ_pi.mp hzg
    have hd : z - g ∈ G := hbox _ fun i => by simpa using hzg' i
    simpa using hadd _ hd g (hbG hg)
  rw [heq]
  exact MeasurableSet.biUnion hbfin.countable fun g _ => hcmeas g
end GlobalTheory.FinPl.Comm
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.IndefiniteRowSideFullHecke.IndicatorFunctionIdentity
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (InDual)
open scoped Pointwise Topology
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [MeasurableSpace k] [BorelSpace k]
open Classical
namespace GlobalTheory.FinPl.Comm
theorem _root_.solution (χ : AddChar k Circle) (hχ : Continuous χ) (ε : k) (hε : ε = 1 ∨ ε = -1) (μ : Measure (n → k))
    [μ.IsAddHaarMeasure] (L : Submodule 𝒪[k] (n → k)) [L.IsLattice k] : fpair χ ε μ (vecInd L) (dualInd L) ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_cball_addChar_eq_one χ hχ
  have hcb : ∀ y : k, valuation k y ≤ valuation k (s : k) → y ∈ cball s := by
    intro y hy
    simp only [cball, Set.mem_setOf_eq]
    exact hy
  have hv1 : ∀ x : k, valuation k (ε * x) = valuation k x := by
    intro x
    rcases hε with rfl | rfl <;> simp
  obtain ⟨T, hT⟩ : ∃ T : Set (n → k), T = {η | ∀ y ∈ L, χ (ε * (η ⬝ᵥ y)) = 1} := ⟨_, rfl⟩
  have hmT : ∀ η, η ∈ T ↔ ∀ y ∈ L, χ (ε * (η ⬝ᵥ y)) = 1 := fun η => by rw [hT]; rfl
  have hLm : MeasurableSet (L : Set (n → k)) :=
    measurableSet_of_isCompact_of_mem_nhds_of_add_mem _ (isCompact_lat L) ((isOpen_lat L).mem_nhds L.zero_mem) fun x hx y hy => L.add_mem hx hy
  have hTc : IsClosed T := by
    have : T = ⋂ y ∈ (L : Set (n → k)), {η | χ (ε * (η ⬝ᵥ y)) = 1} := by
      ext η
      simp only [hmT, Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
    rw [this]
    exact isClosed_biInter fun y _ =>
      isClosed_eq (hχ.comp (continuous_const.mul (continuous_id.dotProduct continuous_const))) continuous_const
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have hD0 : InDual L 0 := by
    intro y _
    simp
  have hS'o : IsOpen ({η : n → k | InDual L ((s : k)⁻¹ • η)} ∩ {η | InDual L η}) :=
    ((dual_compact_open L).2.preimage (continuous_const_smul _)).inter (dual_compact_open L).2
  have h0S' : (0 : n → k) ∈ {η : n → k | InDual L ((s : k)⁻¹ • η)} ∩ {η | InDual L η} :=
    ⟨by simpa using hD0, hD0⟩
  have hS'sub : {η : n → k | InDual L ((s : k)⁻¹ • η)} ∩ {η | InDual L η} ⊆ T ∩ {η | InDual L η} := by
    rintro η ⟨h1, h2⟩
    refine ⟨(hmT η).mpr fun y hy => hs _ ?_, h2⟩
    have h3 := (show InDual L ((s : k)⁻¹ • η) from h1) y hy
    rw [smul_dotProduct, smul_eq_mul, Valuation.mem_integer_iff] at h3
    apply hcb
    rw [hv1]
    calc valuation k (η ⬝ᵥ y) = valuation k ((s : k) * ((s : k)⁻¹ * (η ⬝ᵥ y))) := by
          rw [mul_inv_cancel_left₀ hs0]
      _ = valuation k (s : k) * valuation k ((s : k)⁻¹ * (η ⬝ᵥ y)) := map_mul _ _ _
      _ ≤ valuation k (s : k) * 1 := mul_le_mul' le_rfl h3
      _ = valuation k (s : k) := mul_one _
  have hTDm : MeasurableSet (T ∩ {η | InDual L η}) := by
    refine measurableSet_of_isCompact_of_mem_nhds_of_add_mem _ ((dual_compact_open L).1.inter_left hTc)
      (Filter.mem_of_superset (hS'o.mem_nhds h0S') hS'sub) ?_
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
    refine ⟨(hmT _).mpr fun z hz => ?_, show InDual L (x + y) from fun z hz => ?_⟩
    · rw [add_dotProduct, mul_add, AddChar.map_add_eq_mul, (hmT x).mp hx1 z hz, (hmT y).mp hy1 z hz, one_mul]
    · rw [add_dotProduct]
      exact add_mem ((show InDual L x from hx2) z hz) ((show InDual L y from hy2) z hz)
  have hin : ∀ η : n → k, ∫ y, vecInd L y * (χ (ε * (η ⬝ᵥ y)) : ℂ) ∂μ =
      T.indicator (fun _ => ((μ.real (L : Set (n → k)) : ℝ) : ℂ)) η := by
    intro η
    by_cases hη : η ∈ T
    · rw [Set.indicator_apply, if_pos hη]
      have hη' := (hmT η).mp hη
      have : (fun y => vecInd L y * (χ (ε * (η ⬝ᵥ y)) : ℂ)) = (L : Set (n → k)).indicator fun _ => (1 : ℂ) := by
        funext y
        by_cases hy : y ∈ L
        · simp [vecInd, hy, hη' y hy]
        · simp [vecInd, hy]
      rw [this, integral_indicator_const _ hLm]
      simp
    · rw [Set.indicator_apply, if_neg hη]
      have hex : ∃ y ∈ L, χ (ε * (η ⬝ᵥ y)) ≠ 1 := by
        by_contra hcon
        push_neg at hcon
        exact hη ((hmT η).mpr hcon)
      obtain ⟨y₀, hy₀, hne⟩ := hex
      have hc : (χ (ε * (η ⬝ᵥ y₀)) : ℂ) ≠ 1 := fun h => hne (Circle.coe_injective (h.trans Circle.coe_one.symm))
      have hf : ∀ y, vecInd L (y + y₀) * (χ (ε * (η ⬝ᵥ (y + y₀))) : ℂ) =
          (χ (ε * (η ⬝ᵥ y₀)) : ℂ) * (vecInd L y * (χ (ε * (η ⬝ᵥ y)) : ℂ)) := by
        intro y
        simp only [vecInd, L.add_mem_iff_left hy₀, dotProduct_add, mul_add, AddChar.map_add_eq_mul,
          Circle.coe_mul]
        ring
      have h1 := integral_add_right_eq_self (μ := μ) (fun y => vecInd L y * (χ (ε * (η ⬝ᵥ y)) : ℂ)) y₀
      simp only [hf, integral_const_mul] at h1
      have h2 : (1 - (χ (ε * (η ⬝ᵥ y₀)) : ℂ)) * ∫ y, vecInd L y * (χ (ε * (η ⬝ᵥ y)) : ℂ) ∂μ = 0 := by
        linear_combination -h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h).symm hc
      · exact h
  have hout : ∀ η, T.indicator (fun _ => ((μ.real (L : Set (n → k)) : ℝ) : ℂ)) η * dualInd L η =
      (T ∩ {η | InDual L η}).indicator (fun _ => ((μ.real (L : Set (n → k)) : ℝ) : ℂ)) η := by
    intro η
    by_cases h1 : η ∈ T <;> by_cases h2 : InDual L η <;> simp [Set.indicator, dualInd, h1, h2]
  simp only [fpair, hin, hout]
  rw [integral_indicator_const _ hTDm]
  have hL0 : μ (L : Set (n → k)) ≠ 0 := (isOpen_lat L).measure_ne_zero μ ⟨0, L.zero_mem⟩
  have hLt : μ (L : Set (n → k)) ≠ ⊤ := (isCompact_lat L).measure_lt_top.ne
  have hI0 : μ (T ∩ {η | InDual L η}) ≠ 0 := fun h =>
    hS'o.measure_ne_zero μ ⟨0, h0S'⟩ (measure_mono_null hS'sub h)
  have hIt : μ (T ∩ {η | InDual L η}) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt (dual_compact_open L).1.measure_lt_top).ne
  exact smul_ne_zero (ENNReal.toReal_pos hI0 hIt).ne'
    (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hL0 hLt).ne')
end GlobalTheory.FinPl.Comm
