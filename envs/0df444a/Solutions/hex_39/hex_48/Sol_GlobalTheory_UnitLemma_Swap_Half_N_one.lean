-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.Half.N_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:11:34.200356+00:00
-- url     : https://prove2.me/submissions/7297704c-c5db-4b92-bdc4-a3e64a238e28

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_03.hex_81.Thm_GlobalTheory_UnitLemma_Swap_orbSum_hom
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_UnitLemma_Swap_Half_map_sigma
import Theorems.hex_75.hex_17.Thm_GlobalTheory_UnitLemma_Swap_Half_map_e
import Theorems.hex_16.hex_c6.Thm_GlobalTheory_UnitLemma_Swap_Half_integral
import Theorems.hex_8f.hex_00.Thm_GlobalTheory_UnitLemma_Swap_Half_eq_lift
import Theorems.hex_64.hex_ff.Thm_GlobalTheory_UnitLemma_Swap_Half_img_lift
import Theorems.hex_aa.hex_a9.Thm_GlobalTheory_UnitLemma_Swap_Half_img_mem
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_UnitLemma_Swap_Half_lift_mem
import Theorems.hex_a8.hex_91.Thm_GlobalTheory_UnitLemma_Swap_Half_mulLat_lift
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
open GlobalTheory.UnitLemma.Swap.Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
namespace GlobalTheory.UnitLemma.Swap.Half
theorem _root_.solution (h : Half B e π) (he : e ∈ Algebra.adjoin K.O ({B.g} : Set B.A)) (hs : B.P.Separable)
    (hu : B.g * B.σ B.g = 1) (hi : IsIntegral K.O B.g) : B.N 1 = countGL K.O K.E (π B.g) := by

  have hsurj : Function.Surjective ((Units.map (π : B.A →* C)).comp B.T.subtype) := by
    intro u
    obtain ⟨w, hw⟩ := h.surj (u : C)
    obtain ⟨w', hw'⟩ := h.surj ((u⁻¹ : Cˣ) : C)
    have he2 : e * e = e := h.idem
    have hsw : B.σ e = 1 - e := eq_sub_of_add_eq' h.swap
    have hes : e * B.σ e = 0 := by rw [hsw, mul_sub, mul_one, he2, sub_self]
    have hss : B.σ e * B.σ e = B.σ e := by rw [← map_mul, he2]
    have hww : e * (w * w') = e := by
      apply h.ext
      · rw [map_mul, map_mul, hw, hw', h.map_e, Units.mul_inv, mul_one]
      · rw [map_mul, map_mul, h.map_sigma, zero_mul]
    set t₀ : B.A := e * w + B.σ (e * w') with ht₀
    have hσt : B.σ t₀ = B.σ e * B.σ w + e * w' := by
      rw [ht₀, map_add, B.σ_σ, map_mul]
    have h1 : t₀ * B.σ t₀ = 1 := by
      have hww' : B.σ e * (B.σ w' * B.σ w) = B.σ e := by
        rw [← map_mul, ← map_mul, mul_comm w' w, hww]
      calc t₀ * B.σ t₀ = e * e * (w * w') + (e * B.σ e) * (w * B.σ w)
            + (B.σ e * B.σ e) * (B.σ w' * B.σ w) + (e * B.σ e) * (w' * B.σ w') := by
              rw [hσt, ht₀, map_mul]; ring
        _ = e + B.σ e := by rw [he2, hes, hss, hww, hww']; ring
        _ = 1 := h.swap
    refine ⟨⟨Units.mkOfMulEqOne t₀ (B.σ t₀) h1, h1⟩, ?_⟩
    apply Units.ext
    show π t₀ = (u : C)
    rw [ht₀, map_add, map_mul, map_mul, map_mul, h.map_e, hw, h.map_sigma, one_mul, zero_mul, add_zero]
  show orbSum K.O B.T (B.X 1) (fun _ => 1) =
    orbSum K.O ⊤ {L : Submodule K.O C | IsLat K.O K.E L ∧ ∀ y ∈ L, π B.g * y ∈ L} (fun _ => 1)
  refine orbSum_hom B.T ((Units.map (π : B.A →* C)).comp B.T.subtype) hsurj (B.X 1) _
    { toFun := fun L => ⟨img π L.1, h.img_mem L.2⟩
      invFun := fun M => ⟨lift π M.1, h.lift_mem hs hu hi M.2.1 M.2.2⟩
      left_inv := fun L => Subtype.ext (h.eq_lift he L.2).symm
      right_inv := fun M => Subtype.ext (h.img_lift M.1) } ?_ ?_
  ·
    intro t L M
    show M.1 = mulLat K.O ((t : B.Aˣ) : B.A) L.1 ↔
      img π M.1 = mulLat K.O ((Units.map (π : B.A →* C) (t : B.Aˣ) : Cˣ) : C) (img π L.1)
    constructor
    · intro hM
      calc img π M.1 = img π (mulLat K.O ((t : B.Aˣ) : B.A) (lift π (img π L.1))) := by
            rw [hM, ← h.eq_lift he L.2]
        _ = img π (lift π (mulLat K.O ((Units.map (π : B.A →* C) (t : B.Aˣ) : Cˣ) : C) (img π L.1))) := by
            rw [mulLat_lift]
        _ = _ := h.img_lift _
    · intro hM
      calc M.1 = lift π (img π M.1) := h.eq_lift he M.2
        _ = lift π (mulLat K.O ((Units.map (π : B.A →* C) (t : B.Aˣ) : Cˣ) : C) (img π L.1)) := by rw [hM]
        _ = mulLat K.O ((t : B.Aˣ) : B.A) (lift π (img π L.1)) := (mulLat_lift t _).symm
        _ = mulLat K.O ((t : B.Aˣ) : B.A) L.1 := by rw [← h.eq_lift he L.2]
  ·
    intro t
    have ht : ((t : B.Aˣ) : B.A) * B.σ ((t : B.Aˣ) : B.A) = 1 := t.2
    have hinv : (((t : B.Aˣ)⁻¹ : B.Aˣ) : B.A) = B.σ ((t : B.Aˣ) : B.A) := Units.inv_eq_of_mul_eq_one_right ht
    have hcoe : ∀ s : B.Aˣ, ((Units.map (π : B.A →* C) s : Cˣ) : C) = π (s : B.A) := fun s => rfl
    show (IsIntegral K.O ((t : B.Aˣ) : B.A) ∧ IsIntegral K.O (((t : B.Aˣ)⁻¹ : B.Aˣ) : B.A)) ↔
      (IsIntegral K.O ((Units.map (π : B.A →* C) (t : B.Aˣ) : Cˣ) : C) ∧
        IsIntegral K.O (((Units.map (π : B.A →* C) (t : B.Aˣ))⁻¹ : Cˣ) : C))
    rw [← map_inv, hcoe, hcoe, hinv]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.map (π.restrictScalars K.O), h2.map (π.restrictScalars K.O)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h.integral h1 ?_, h.integral h2 ?_⟩
      · exact h2
      · rw [B.σ_σ]; exact h1
end GlobalTheory.UnitLemma.Swap.Half
