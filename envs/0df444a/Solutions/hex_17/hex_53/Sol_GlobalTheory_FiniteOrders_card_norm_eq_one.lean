-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:04:41.328779+00:00
-- url     : https://prove2.me/submissions/ab70834a-beb3-4807-8597-a39e69a617ab

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_b2.hex_86.Thm_GlobalTheory_FiniteOrders_exists_mul_star_eq_of_norm_eq_one
import Theorems.hex_0c.hex_bd.Thm_GlobalTheory_FiniteOrders_card_selfAdjoint
import Theorems.hex_bc.hex_33.Thm_GlobalTheory_FiniteOrders_two_le_of_card_eq_sq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module
namespace GlobalTheory.FiniteOrders
section Field
variable {K : Type*} [Field K] [StarRing K]
private theorem mem_ker_normHom (z : Kˣ) : z ∈ (normHom K).ker ↔ (z : K) * star (z : K) = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; simp [normHom]
private theorem mem_ker_quotHom (z : Kˣ) : z ∈ (quotHom K).ker ↔ star (z : K) = z := by
  rw [MonoidHom.mem_ker]
  change z / star z = 1 ↔ _
  rw [div_eq_one, Units.ext_iff, Units.coe_star, eq_comm]
private theorem range_quotHom (hs : ∃ a : K, star a ≠ a) :
    (quotHom K).range = (normHom K).ker := by
  ext u
  rw [mem_ker_normHom]
  constructor
  · rintro ⟨z, rfl⟩
    have h1 : (z : K) ≠ 0 := z.ne_zero
    have h2 : star (z : K) ≠ 0 := star_ne_zero.2 h1
    simp only [quotHom, MonoidHom.mk'_apply, Units.val_div_eq_div_val, Units.coe_star, star_div₀,
      star_star]
    field_simp
  · intro hu
    obtain ⟨z, hz, h⟩ := exists_mul_star_eq_of_norm_eq_one hs hu
    refine ⟨Units.mk0 z hz, Units.ext ?_⟩
    have h2 : star z ≠ 0 := star_ne_zero.2 hz
    simp only [quotHom, MonoidHom.mk'_apply, Units.val_div_eq_div_val, Units.coe_star,
      Units.val_mk0]
    rw [div_eq_iff h2, h]
private theorem card_ker_mul_card_range {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]
end Field
section Sphere
variable {K : Type*} [Field K] [StarRing K]
end Sphere
section Frames
variable {K : Type*} [Field K] [StarRing K]
section
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end
universe u
end Frames
section Groups
variable {K : Type*} [Field K] [StarRing K]
section Abstract
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end Abstract
end Groups
section Linear
variable {F : Type*} [Field F] [Finite F]
end Linear
section Frobenius
end Frobenius
end GlobalTheory.FiniteOrders
end

set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2) (hs : ∃ a : K, star a ≠ a) :
    Nat.card {u : K // u * star u = 1} = q + 1 := by
  have h2 := card_ker_mul_card_range (quotHom K)
  rw [range_quotHom hs, Nat.card_units, hq] at h2
  have e1 : Nat.card (quotHom K).ker = q - 1 := by
    rw [← card_selfAdjoint hq hs, ← Nat.card_units]
    refine Nat.card_congr (Equiv.ofBijective (fun z => Units.mk0
      (⟨((z : Kˣ) : K), (mem_ker_quotHom _).1 z.2⟩ : selfAdjoint K)
      (fun h => (z : Kˣ).ne_zero (congrArg Subtype.val h))) ⟨?_, ?_⟩)
    · intro z w h
      exact Subtype.ext (Units.ext (congrArg (fun t : (selfAdjoint K)ˣ => ((t : selfAdjoint K) : K)) h))
    · intro t
      refine ⟨⟨Units.mk0 ((t : selfAdjoint K) : K) (fun h => t.ne_zero (Subtype.ext h)),
        (mem_ker_quotHom _).2 (t : selfAdjoint K).2⟩, Units.ext (Subtype.ext rfl)⟩
  have e2 : Nat.card (normHom K).ker = Nat.card {u : K // u * star u = 1} := by
    refine Nat.card_congr (Equiv.ofBijective (fun z => ⟨((z : Kˣ) : K), (mem_ker_normHom _).1 z.2⟩)
      ⟨?_, ?_⟩)
    · intro z w h
      exact Subtype.ext (Units.ext (congrArg Subtype.val h))
    · rintro ⟨u, hu⟩
      exact ⟨⟨Units.mk0 u (left_ne_zero_of_mul_eq_one hu), (mem_ker_normHom _).2 hu⟩, rfl⟩
  rw [e1, e2] at h2
  have hq2 := two_le_of_card_eq_sq hq
  have h3 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.add_sub_cancel]; ring
  rw [h3] at h2
  exact Nat.eq_of_mul_eq_mul_left (by omega) h2
end GlobalTheory.FiniteOrders
