-- Prove2me | solution 1 for GlobalTheory.cmType_equiv_fixingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:16.402176+00:00
-- url     : https://prove2.me/submissions/ee506976-aa1b-4ebb-b50d-76c8af76851a

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_44.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugation
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_exists_algEquiv_comp_of_normal_rat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (X : Formalism.L2.Col.Fields), X.Core → IsGalois ℚ X.E → ∃ (τ₀ : X.Tau) (H : Subgroup (X.E ≃ₐ[ℚ] X.E)) (γ : H ≃ X.Tau) (c : X.E ≃ₐ[ℚ] X.E), H.index = 2 ∧ (∀ g ∈ H, ∀ x ∈ X.Kq, g x = x) ∧ (∀ (h : H) (x : X.E), X.emb (γ h) x = X.emb τ₀ (h.1 x)) ∧ (∀ x, c x = star x) ∧ c ∉ H := by
  intro X hX hG
  classical
  have hpos : 0 < Fintype.card X.Tau := by
    rw [hX.card_Tau]; exact Module.finrank_pos
  obtain ⟨τ₀⟩ := Fintype.card_pos_iff.1 hpos
  let L : IntermediateField ℚ X.E := X.Kq.toIntermediateField (fun q => by
    intro τ τ'
    simp)
  have hL : Module.finrank ℚ L = 2 := hX.quad
  let H : Subgroup (X.E ≃ₐ[ℚ] X.E) := L.fixingSubgroup
  have hH : ∀ g, g ∈ H ↔ ∀ x ∈ X.Kq, g x = x := fun g => IntermediateField.mem_fixingSubgroup_iff L g
  have hidx : H.index = 2 := by
    rw [← hL]; exact (IntermediateField.finrank_eq_fixingSubgroup_index X.E L).symm
  have hcardG : Nat.card (X.E ≃ₐ[ℚ] X.E) = Fintype.card X.Tau * 2 := by
    rw [IsGalois.card_aut_eq_finrank, hX.card_Tau, ← hX.rankE, Module.finrank_mul_finrank]
  have hcardH : Nat.card X.Tau = Nat.card H := by
    have := H.card_mul_index
    rw [hidx, hcardG] at this
    rw [Nat.card_eq_fintype_card]
    omega
  choose g hg using fun τ => exists_algEquiv_comp_of_normal_rat (X.emb τ₀) (X.emb τ)
  have hgH : ∀ τ, g τ ∈ H := fun τ => (hH _).2 fun x hx => by
    apply (X.emb τ₀).injective
    rw [← hg]
    exact hx τ τ₀
  let δ : X.Tau → H := fun τ => ⟨g τ, hgH τ⟩
  have hδ : Function.Injective δ := by
    intro τ τ' h
    have h' : g τ = g τ' := congrArg Subtype.val h
    apply hX.emb_inj
    ext x
    rw [hg, hg τ', h']
  have hbij : Function.Bijective δ :=
    (Nat.bijective_iff_injective_and_card δ).2 ⟨hδ, hcardH⟩
  let e : X.Tau ≃ H := Equiv.ofBijective δ hbij
  have hγ : ∀ (h : H) (x : X.E), X.emb (e.symm h) x = X.emb τ₀ (h.1 x) := by
    intro h x
    have : g (e.symm h) = h.1 := congrArg Subtype.val (e.apply_symm_apply h)
    rw [hg, this]
  let c : X.E ≃ₐ[ℚ] X.E := AlgEquiv.ofRingEquiv (f := (starRingAut : RingAut X.E)) (fun q => by simp)
  have hc : ∀ x, c x = star x := fun x => rfl
  refine ⟨τ₀, H, e.symm, c, hidx, fun g hg => (hH g).1 hg, hγ, hc, fun hcH => ?_⟩
  apply hX.emb_ne (e.symm ⟨c, hcH⟩) τ₀
  ext x
  rw [hγ]
  rfl
end GlobalTheory
