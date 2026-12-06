-- Prove2me | solution 1 for GlobalTheory.TensorDecomp.tensor_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:32.75571+00:00
-- url     : https://prove2.me/submissions/b15c193f-9896-4108-8c4d-efeb040a6bf5

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
import Theorems.hex_03.hex_d6.Thm_GlobalTheory_TensorDecomp_eq_cyc_of_min
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_TensorDecomp_absIrr_of_irr
import Theorems.hex_78.hex_9b.Thm_GlobalTheory_TensorDecomp_prodAt_base
import Theorems.hex_ef.hex_00.Thm_GlobalTheory_TensorDecomp_mu_apply
import Theorems.hex_10.hex_6f.Thm_GlobalTheory_TensorDecomp_mu_update
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_02.hex_65.Thm_GlobalTheory_Chain_IoLift_position_tprod
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_MultilinearContraction_contractMultilinear_apply
import Theorems.hex_9b.hex_66.Thm_GlobalTheory_MultilinearContraction_contract_tprod
import Theorems.hex_bd.hex_62.Thm_GlobalTheory_MultilinearContraction_prodForm_tprod
import Theorems.hex_3a.hex_a6.Thm_GlobalTheory_MultilinearContraction_prodMultilinear_apply
import Theorems.hex_a6.hex_56.Thm_GlobalTheory_TensorIrr_eq_top_of_stable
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
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MultilinearContraction.contractMultilinear_apply
attribute [local simp] GlobalTheory.MultilinearContraction.contract_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodForm_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodMultilinear_apply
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
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
namespace GlobalTheory.TensorDecomp
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W] (G : ι → Type) (a : ∀ i, G i → Module.End ℂ W), (∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g) → (∀ N : Submodule ℂ W, (∀ i g, ∀ x ∈ N, a i g x ∈ N) → N = ⊥ ∨ N = ⊤) → ∃ (X : ι → Type) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module ℂ (X i)) (_ : ∀ i, FiniteDimensional ℂ (X i)) (b : ∀ i, G i → Module.End ℂ (X i)) (m : ∀ i, X i →ₗ[ℂ] W) (e : (⨂[ℂ] i, X i) ≃ₗ[ℂ] W), (∀ i, Function.Injective (m i)) ∧ (∀ i g x, m i (b i g x) = a i g (m i x)) ∧ (∀ i, ∀ N : Submodule ℂ (X i), (∀ g, ∀ x ∈ N, b i g x ∈ N) → N = ⊥ ∨ N = ⊤) ∧ ∀ i g (x : ∀ i, X i), e (PiTensorProduct.tprod ℂ (Function.update x i (b i g (x i)))) = a i g (e (PiTensorProduct.tprod ℂ x)) := by
  intro ι _ _ W _ _ _ _ G a hc hirr
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
  have hex : ∃ n, ∃ w : W, w ≠ 0 ∧ ∑ i, finrank ℂ (cyc a i w) = n := ⟨_, v₀, hv₀, rfl⟩
  obtain ⟨w₀, hw₀, hw₀n⟩ := Nat.find_spec hex
  have hmin : ∀ w : W, w ≠ 0 → ∑ i, finrank ℂ (cyc a i w₀) ≤ ∑ i, finrank ℂ (cyc a i w) := by
    intro w hw
    rw [hw₀n]
    exact Nat.find_min' hex ⟨w, hw, rfl⟩
  have hsec : ∀ i, ∃ t : cyc a i w₀ →ₗ[ℂ] alg a i, (ev a i w₀).rangeRestrict ∘ₗ t = LinearMap.id :=
    fun i => (ev a i w₀).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  choose s hs0 using hsec
  have hs : ∀ i y, (s i y : Module.End ℂ W) w₀ = y := by
    intro i y
    exact congrArg Subtype.val (LinearMap.congr_fun (hs0 i) y)
  have hirr_i : ∀ i, ∀ N : Submodule ℂ (cyc a i w₀), (∀ g, ∀ x ∈ N, res a i w₀ g x ∈ N) → N = ⊥ ∨ N = ⊤ := by
    intro i N hN
    by_cases hN0 : N = ⊥
    · exact Or.inl hN0
    right
    have hmap : N.map (cyc a i w₀).subtype = cyc a i w₀ := by
      refine eq_cyc_of_min hc hmin i _ (Submodule.map_subtype_le _ _) ?_ ?_
      · rintro g _ ⟨y, hy, rfl⟩
        exact ⟨res a i w₀ g y, hN g y hy, rfl⟩
      · intro h
        exact hN0 (Submodule.map_injective_of_injective (cyc a i w₀).injective_subtype
          (h.trans (Submodule.map_bot _).symm))
    apply Submodule.map_injective_of_injective (cyc a i w₀).injective_subtype
    rw [hmap, Submodule.map_subtype_top]
  have habs : ∀ i, AbsIrr (res a i w₀) := by
    intro i
    haveI : Nontrivial (cyc a i w₀) :=
      ⟨⟨⟨w₀, self_mem_cyc i w₀⟩, 0, fun h => hw₀ (congrArg Subtype.val h)⟩⟩
    exact absIrr_of_irr _ (hirr_i i)
  obtain ⟨e0, he0⟩ : ∃ e0 : (⨂[ℂ] i, cyc a i w₀) →ₗ[ℂ] W,
      ∀ x, e0 (PiTensorProduct.tprod ℂ x) = mu hc s hs x :=
    ⟨PiTensorProduct.lift (mu hc s hs), fun x => PiTensorProduct.lift.tprod x⟩
  have hint : ∀ i g, e0 ∘ₗ intersection_update_fsHerm_neg_one i (res a i w₀ g) = a i g ∘ₗ e0 := by
    intro i g
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, position_tprod, he0]
    exact mu_update hc s hs x i g
  have hbase : e0 (PiTensorProduct.tprod ℂ (fun i => (⟨w₀, self_mem_cyc i w₀⟩ : cyc a i w₀))) = w₀ := by
    rw [he0, mu_apply]
    exact prodAt_base hc s hs Finset.univ
  have hsurj : LinearMap.range e0 = ⊤ := by
    have hstab : ∀ i g, ∀ x ∈ LinearMap.range e0, a i g x ∈ LinearMap.range e0 := by
      rintro i g _ ⟨t, rfl⟩
      have h := LinearMap.congr_fun (hint i g) t
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
      exact LinearMap.mem_range.2 ⟨_, h⟩
    rcases hirr _ hstab with h | h
    · exfalso
      apply hw₀
      have hm : w₀ ∈ LinearMap.range e0 := ⟨_, hbase⟩
      rw [h] at hm
      exact (Submodule.mem_bot ℂ).1 hm
    · exact h
  have hker : LinearMap.ker e0 = ⊥ := by
    by_contra hne
    have hstab : ∀ i g, ∀ x ∈ LinearMap.ker e0, intersection_update_fsHerm_neg_one i (res a i w₀ g) x ∈ LinearMap.ker e0 := by
      intro i g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have h := LinearMap.congr_fun (hint i g) x
      simp only [LinearMap.comp_apply] at h
      rw [h, hx, map_zero]
    have htop := GlobalTheory.TensorIrr.eq_top_of_stable ι (fun i => cyc a i w₀) G (fun i => res a i w₀) habs
      (LinearMap.ker e0) hstab hne
    apply hw₀
    rw [← hbase]
    have hm : PiTensorProduct.tprod ℂ (fun i => (⟨w₀, self_mem_cyc i w₀⟩ : cyc a i w₀)) ∈ LinearMap.ker e0 := by
      rw [htop]
      exact Submodule.mem_top
    exact LinearMap.mem_ker.1 hm
  let e := LinearEquiv.ofBijective e0 ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hsurj⟩
  refine ⟨fun i => cyc a i w₀, fun i => inferInstance, fun i => inferInstance, fun i => inferInstance,
    fun i => res a i w₀, fun i => (cyc a i w₀).subtype, e, fun i => (cyc a i w₀).injective_subtype,
    fun i g x => rfl, hirr_i, ?_⟩
  intro i g x
  show e0 _ = a i g (e0 _)
  rw [he0, he0]
  exact mu_update hc s hs x i g
end GlobalTheory.TensorDecomp
