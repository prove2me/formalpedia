-- Prove2me | solution 1 for GlobalTheory.CycInertial.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:54.206426+00:00
-- url     : https://prove2.me/submissions/c75aa823-fdad-42ee-86fa-98445a271c86

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
import Theorems.hex_1d.hex_8a.Thm_GlobalTheory_CycInertial_val_le_one
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_CycInertial_val_sub_one_lt
import Theorems.hex_30.hex_32.Thm_GlobalTheory_CycInertial_val_eq_one
import Theorems.hex_c5.hex_f6.Thm_GlobalTheory_CycInertial_exists_shape
import Theorems.hex_b2.hex_24.Thm_GlobalTheory_CycInertial_not_le_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen
section
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
namespace GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
private theorem ringHom_adjoin_primitiveRoot_eq_add_mul_sub_one {z : K} {n : ℕ} [NeZero n] (hz : IsPrimitiveRoot z n)
    (τ : K →+* K) (r : Algebra.adjoin ℤ ({z} : Set K)) :
    ∃ t : Algebra.adjoin ℤ ({z} : Set K), τ r = r + (z - 1) * t := by
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := τ z) (by rw [← map_pow, hz.pow_eq_one, map_one])
  obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (gen z) i
  have ec := congrArg Subtype.val hc
  push_cast [coe_gen] at ec
  obtain ⟨r, hr⟩ := r
  show ∃ t : Algebra.adjoin ℤ ({z} : Set K), τ r = r + (z - 1) * t
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    refine ⟨c - 1, ?_⟩
    push_cast
    rw [← hi]
    linear_combination ec
  | algebraMap m => exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨t₁, h₁⟩ := ihx
    obtain ⟨t₂, h₂⟩ := ihy
    exact ⟨t₁ + t₂, by push_cast; rw [map_add, h₁, h₂]; ring⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨t₁, h₁⟩ := ihx
    obtain ⟨t₂, h₂⟩ := ihy
    refine ⟨t₁ * ⟨y, hy⟩ + ⟨x, hx⟩ * t₂ + (gen z - 1) * t₁ * t₂, ?_⟩
    push_cast [coe_gen, Subtype.coe_mk]
    rw [map_mul, h₁, h₂]
    ring
private theorem inv_lt_one_of_one_lt' {a : Γ} (h : 1 < a) : a⁻¹ < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact absurd h (not_lt.mpr zero_le)
  by_contra h'
  push_neg at h'
  have h₁ := mul_le_mul' (le_refl a) h'
  rw [mul_one, mul_inv_cancel₀ ha] at h₁
  exact absurd h (not_lt.mpr h₁)
end GlobalTheory.CycInertial
end

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution [CharZero K] (w : Valuation K Γ) {l k : ℕ} [Fact l.Prime] (hw : w (l : K) < 1)
    {z : K} (hz : IsPrimitiveRoot z (l ^ (k + 1)))
    (hfrac : ∀ x : K, ∃ r s : Algebra.adjoin ℤ ({z} : Set K), s ≠ 0 ∧ x = r / s) (τ : K →+* K) :
    (∀ x, w x ≤ 1 → w (τ x - x) < 1) ∧ (∀ x, w (τ x) ≤ 1 ↔ w x ≤ 1) := by
  have hl := (Fact.out : l.Prime)
  have hn : l ^ (k + 1) ≠ 0 := pow_ne_zero _ hl.ne_zero
  have : NeZero (l ^ (k + 1)) := ⟨hn⟩
  have hz1 := val_sub_one_lt w hl hw hz.pow_eq_one
  have small : ∀ t : Algebra.adjoin ℤ ({z} : Set K), w ((z - 1) * t) < 1 := fun t => by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (val_le_one w hn hz.pow_eq_one t)).trans_lt (by rwa [mul_one])
  have part1 : ∀ x, w x ≤ 1 → w (τ x - x) < 1 := by
    intro x hx
    obtain ⟨r, s, hs, rfl⟩ := hfrac x
    rcases exists_shape w hw hz r s hs with ⟨r', u, hu, he⟩ | ⟨u, s', hu, hs', he⟩
    · rw [he] at hx ⊢
      have hu1 := val_eq_one w hw hz u hu
      have hu0 : (u : K) ≠ 0 := fun h => by simp [h] at hu1
      obtain ⟨t₁, h₁⟩ := ringHom_adjoin_primitiveRoot_eq_add_mul_sub_one hz τ r'
      obtain ⟨t₂, h₂⟩ := ringHom_adjoin_primitiveRoot_eq_add_mul_sub_one hz τ u
      have hτu : w (τ u) = 1 := by
        rw [h₂, Valuation.map_add_eq_of_lt_left _ (by rw [hu1]; exact small t₂), hu1]
      have hτu0 : τ (u : K) ≠ 0 := fun h => by simp [h] at hτu
      have e : τ ((r' : K) / u) - r' / u =
          (z - 1) * ((t₁ * u - r' * t₂ : Algebra.adjoin ℤ ({z} : Set K)) : K) / (τ u * u) := by
        rw [map_div₀, div_sub_div _ _ hτu0 hu0]
        push_cast
        rw [h₁, h₂]
        ring
      rw [e, map_div₀, Valuation.map_mul w (τ _) _, hτu, hu1, mul_one, div_one]
      exact small _
    · exfalso
      rw [he] at hx
      exact not_le_one w hw hz u s' hu hs' hx
  refine ⟨part1, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    push_neg at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hy : w x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt' hx
    have hτy : w (τ x⁻¹) < 1 := by
      have e : τ x⁻¹ = (τ x⁻¹ - x⁻¹) + x⁻¹ := by ring
      rw [e]
      exact (w.map_add _ _).trans_lt (max_lt (part1 _ hy.le) hy)
    rw [map_inv₀, map_inv₀] at hτy
    have hτx0 : w (τ x) ≠ 0 := by
      rw [Valuation.ne_zero_iff, map_ne_zero]
      exact hx0
    have h₁ := mul_le_mul' h (le_refl (w (τ x))⁻¹)
    rw [mul_inv_cancel₀ hτx0, one_mul] at h₁
    exact absurd hτy (not_lt.mpr h₁)
  · have e : τ x = (τ x - x) + x := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le (part1 x h).le h)
end GlobalTheory.CycInertial
