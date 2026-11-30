-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:02:43.822163+00:00
-- url     : https://prove2.me/submissions/d86bb008-f560-464f-9b8d-eb2fbca2922e

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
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
import Theorems.hex_01.hex_02.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_eq
import Theorems.hex_6e.hex_2a.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_transversal
import Theorems.hex_d9.hex_f3.Thm_PositivityTheory_RgUd_Form_U_Atom_isOpen_ann
import Theorems.hex_1f.hex_df.Thm_PositivityTheory_RgUd_Form_U_Atom_sum_transversal_char
import Theorems.hex_b5.hex_81.Thm_PositivityTheory_RgUd_Form_U_Atom_transversal_nonempty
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hψ : Continuous ψ) (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hψ hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (Ξ : AddSubgroup (Fin (m + 1) → k)) (hΞ : IsLat Ξ) (y : V)
    (hy : ∀ t, (∀ ξ ∈ Ξ, ψ (ξ ⬝ᵥ t) = 1) → π (colEl k m N h t) y = y) {A : AddSubgroup (Fin (m + 1) → k)}
    (hA : IsLat A) :
    ∃ (R : Finset (Fin (m + 1) → k)) (c : ℂ), (∀ ξ ∈ R, ξ ∈ Ξ) ∧
      (∀ ξ ∈ Ξ, ∃! ξ', ξ' ∈ R ∧ ξ - ξ' ∈ Ξ ⊓ annSub k ψ A) ∧ y = c • ∑ ξ ∈ R, avg ψ h π ξ A y := by
  classical
  let L : AddSubgroup (Fin (m + 1) → k) :=
    { carrier := {t | ∀ ξ ∈ Ξ, ψ (ξ ⬝ᵥ t) = 1}
      add_mem' := fun {a b} ha hb ξ hξ => by rw [dotProduct_add, AddChar.map_add_eq_mul, ha ξ hξ, hb ξ hξ, one_mul]
      zero_mem' := fun ξ _ => by simp
      neg_mem' := fun {a} ha ξ hξ => by rw [dotProduct_neg, AddChar.map_neg_eq_inv, ha ξ hξ, inv_one] }
  have hLo : IsOpen (L : Set (Fin (m + 1) → k)) := by
    have := isOpen_ann ψ hψ (m + 1) Ξ hΞ.1
    convert this using 1
    exact Set.ext fun t => forall₂_congr fun ξ _ => by rw [dotProduct_comm]
  have hUo : IsOpen ((L ⊓ A : AddSubgroup (Fin (m + 1) → k)) : Set (Fin (m + 1) → k)) := by
    rw [AddSubgroup.coe_inf]
    exact hLo.inter hA.2
  obtain ⟨T, hT, hTr⟩ := exists_transversal A (L ⊓ A) hA.1 hUo inf_le_right
  have hΞ'o : IsOpen ((Ξ ⊓ annSub k ψ A : AddSubgroup (Fin (m + 1) → k)) : Set (Fin (m + 1) → k)) := by
    rw [AddSubgroup.coe_inf]
    exact hΞ.2.inter (isOpen_ann ψ hψ (m + 1) A hA.1)
  obtain ⟨R, hR, hRtr⟩ := exists_transversal Ξ (Ξ ⊓ annSub k ψ A) hΞ.1 hΞ'o inf_le_left
  have hdata : ∀ ξ ∈ R, AvgData ψ h π ξ A y (L ⊓ A, T) := fun ξ hξ =>
    ⟨inf_le_right, hUo, fun a ha => hy a (AddSubgroup.mem_inf.1 ha).1,
      fun a ha => (AddSubgroup.mem_inf.1 ha).1 ξ (hR ξ hξ), hT, hTr⟩
  have hcard : (T.filter (fun t => t ∈ L)).card = 1 := by
    obtain ⟨t₀, ⟨ht₀T, ht₀U⟩, huniq⟩ := hTr 0 A.zero_mem
    refine Finset.card_eq_one.2 ⟨t₀, Finset.ext fun t => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨htT, htL⟩
      refine huniq t ⟨htT, ?_⟩
      rw [zero_sub]
      exact AddSubgroup.mem_inf.2 ⟨L.neg_mem htL, A.neg_mem (hT t htT)⟩
    · rintro rfl
      refine ⟨ht₀T, ?_⟩
      have := (AddSubgroup.mem_inf.1 ht₀U).1
      rw [zero_sub] at this
      simpa using L.neg_mem this
  have inner : ∀ t ∈ T, ∑ ξ ∈ R, (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) y =
      if t ∈ L then (R.card : ℂ) • y else 0 := by
    intro t htT
    rw [← Finset.sum_smul]
    by_cases ht : t ∈ L
    · rw [if_pos ht, hy t ht]
      have : ∀ ξ ∈ R, starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ) = 1 := fun ξ hξ => by
        rw [show ψ (ξ ⬝ᵥ t) = 1 from ht ξ (hR ξ hξ)]
        simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [if_neg ht]
      obtain ⟨ξ₁, hξ₁, hne⟩ : ∃ ξ ∈ Ξ, ψ (ξ ⬝ᵥ t) ≠ 1 := by
        by_contra hc
        push Not at hc
        exact ht hc
      have hs := sum_transversal_char (A := Ξ) (H := Ξ ⊓ annSub k ψ A) inf_le_left hR hRtr
        (fun ξ => starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ))
        (fun a b => by rw [add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul])
        (fun ξ hξ => by
          rw [show ψ (ξ ⬝ᵥ t) = 1 from (AddSubgroup.mem_inf.1 hξ).2 t (hT t htT)]
          simp)
        hξ₁ (fun hc => hne (Circle.ext (by simpa using congrArg (starRingEnd ℂ) hc)))
      rw [hs, zero_smul]
  have hsum : ∑ ξ ∈ R, avg ψ h π ξ A y = ((T.card : ℂ)⁻¹ * R.card) • y := by
    rw [Finset.sum_congr rfl fun ξ hξ => avg_eq h π ψ (hdata ξ hξ), ← Finset.smul_sum, Finset.sum_comm,
      Finset.sum_congr rfl inner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, one_smul,
      mul_smul]
  have hT0 : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 (transversal_nonempty hTr)).ne'
  have hR0 : (R.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 (transversal_nonempty hRtr)).ne'
  refine ⟨R, (T.card : ℂ) / R.card, hR, hRtr, ?_⟩
  rw [hsum, smul_smul, show (T.card : ℂ) / R.card * ((T.card : ℂ)⁻¹ * R.card) = 1 by field_simp, one_smul]
end PositivityTheory.RgUd.Form.U.Atom
