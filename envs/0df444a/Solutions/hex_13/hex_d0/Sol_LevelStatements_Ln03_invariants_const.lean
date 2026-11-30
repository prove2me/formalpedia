-- Prove2me | solution 1 for LevelStatements.Ln03.invariants_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:52:06.292282+00:00
-- url     : https://prove2.me/submissions/12b40b81-923d-4b6e-b7de-51ab2ccded1a

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Theorems.hex_b2.hex_30.Thm_LevelStatements_Ln03_orderOf_u
import Theorems.hex_dd.hex_8b.Thm_LevelStatements_Ln03_isPrimitiveRoot_pow_eq_pow_iff_zmod_eq
import Theorems.hex_aa.hex_61.Thm_LevelStatements_Ln03_pow_mem_Rs
import Theorems.hex_b7.hex_9c.Thm_LevelStatements_Ln03_Rs_transitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]
private theorem mem_primitiveRoots_iff_isPrimitiveRoot {k : ℕ} (h0 : 0 < k) {ζ : LL} :
    ζ ∈ primitiveRoots k LL ↔ IsPrimitiveRoot ζ k := by
  first
  | exact mem_primitiveRoots h0
  | (haveI : NeZero k := ⟨h0.ne'⟩; exact mem_primitiveRoots)
private theorem isPrimitiveRoot_pow_val_mul_eq_pow_pow {N : ℕ} [NeZero N] {ξ : LL} (hξ : IsPrimitiveRoot ξ N)
    (x y : ZMod N) : ξ ^ (x * y).val = (ξ ^ x.val) ^ y.val := by
  rw [← pow_mul, isPrimitiveRoot_pow_eq_pow_iff_zmod_eq hξ, Nat.cast_mul]
  first
  | rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  | simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
end LevelStatements.Ln03
end

set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]
namespace LevelStatements.Ln03
theorem _root_.solution (hl2 : l ≠ 2) (s : ℕ) (u : ℤ_[l]) (hu : (u - 1).valuation = 1)
    (f : LL → LL)
    (hfu : ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL,
      f (ξ ^ (PadicInt.toZModPow (s + 1) u).val) = f ξ)
    (hfΔ : ∀ a : ZMod (l ^ (s + 1)), a ^ (l - 1) = 1 →
      ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL, f (ξ ^ a.val) = f ξ) :
    ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL, ∀ η ∈ primitiveRoots (l ^ (s + 1)) LL, f ξ = f η := by
  have hl := (Fact.out : l.Prime)
  have hl2le := hl.two_le
  haveI : NeZero (l ^ (s + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have h0 : 0 < l ^ (s + 1) := pow_pos hl.pos _
  have hmul : ∀ a b : (ZMod (l ^ (s + 1)))ˣ,
      (∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL, f (ξ ^ (a : ZMod (l ^ (s + 1))).val) = f ξ) →
      (∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL, f (ξ ^ (b : ZMod (l ^ (s + 1))).val) = f ξ) →
      ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL,
        f (ξ ^ ((a * b : (ZMod (l ^ (s + 1)))ˣ) : ZMod (l ^ (s + 1))).val) = f ξ := by
    intro a b ha hb ξ hξ
    have hξ' := (mem_primitiveRoots_iff_isPrimitiveRoot h0).1 hξ
    rw [Units.val_mul, isPrimitiveRoot_pow_val_mul_eq_pow_pow hξ',
      hb _ (pow_mem_Rs s a hξ), ha ξ hξ]
  have hord := orderOf_u hl2 u hu s
  have hxpow : (PadicInt.toZModPow (s + 1) u) ^ (l ^ s) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  obtain ⟨ub, hub⟩ : ∃ ub : (ZMod (l ^ (s + 1)))ˣ,
      (ub : ZMod (l ^ (s + 1))) = PadicInt.toZModPow (s + 1) u :=
    ⟨Units.ofPowEqOne _ (l ^ s) hxpow (pow_ne_zero _ hl.ne_zero), by
      first
      | exact Units.val_ofPowEqOne _ _ _ _
      | rfl⟩
  have hubord : orderOf ub = l ^ s := by
    rw [← orderOf_units, hub, hord]
  have hS_ub : ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL,
      f (ξ ^ (ub : ZMod (l ^ (s + 1))).val) = f ξ := by
    intro ξ hξ
    rw [hub]
    exact hfu ξ hξ
  have hpowS : ∀ k : ℕ, ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL,
      f (ξ ^ ((ub ^ k : (ZMod (l ^ (s + 1)))ˣ) : ZMod (l ^ (s + 1))).val) = f ξ := by
    intro k
    induction k with
    | zero =>
      intro ξ hξ
      rw [pow_zero, Units.val_one]
      exact hfΔ 1 (one_pow _) ξ hξ
    | succ n ih =>
      intro ξ hξ
      rw [pow_succ ub n]
      exact hmul _ _ ih hS_ub ξ hξ
  have hcopl : Nat.Coprime l (l - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hw : orderOf (ub ^ (l - 1)) = l ^ s := by
    have hcop : (orderOf ub).Coprime (l - 1) := by
      rw [hubord]
      exact Nat.Coprime.pow_left s hcopl
    first
    | rw [Nat.Coprime.orderOf_pow hcop, hubord]
    | rw [orderOf_pow_coprime hcop, hubord]
    | rw [orderOf_pow' ub (by omega : l - 1 ≠ 0), hcop.gcd_eq_one, Nat.div_one, hubord]
  haveI hcyc : IsCyclic (ZMod (l ^ (s + 1)))ˣ := by
    first
    | exact ZMod.isCyclic_units_of_prime_pow l hl hl2 (s + 1)
    | exact ZMod.isCyclic_units_of_prime_pow hl hl2 (s + 1)
    | exact ZMod.isCyclic_units_prime_pow l hl hl2 (s + 1)
  have hwpow : (ub ^ (l - 1)) ^ (l ^ s) = 1 := by
    rw [← hw]
    exact pow_orderOf_eq_one _
  have hcount : ∀ b : (ZMod (l ^ (s + 1)))ˣ, b ^ (l ^ s) = 1 → ∃ k : ℕ, (ub ^ (l - 1)) ^ k = b := by
    intro b hb
    have hsub : (Finset.range (l ^ s)).image (fun k => (ub ^ (l - 1)) ^ k) ⊆
        Finset.univ.filter (fun x : (ZMod (l ^ (s + 1)))ˣ => x ^ (l ^ s) = 1) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, -, rfl⟩ := hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [pow_right_comm (ub ^ (l - 1)) k (l ^ s), hwpow, one_pow]
    have hcard : ((Finset.range (l ^ s)).image (fun k => (ub ^ (l - 1)) ^ k)).card = l ^ s := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have hi' : i < orderOf (ub ^ (l - 1)) := by
        rw [hw]
        simpa using hi
      have hj' : j < orderOf (ub ^ (l - 1)) := by
        rw [hw]
        simpa using hj
      first
      | exact pow_injOn_Iio_orderOf hi' hj' hij
      | (have h2 := (pow_inj_mod).1 hij
         rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h2)
    have hle := IsCyclic.card_pow_eq_one_le (α := (ZMod (l ^ (s + 1)))ˣ) (pow_pos hl.pos s)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
    have hbmem : b ∈ Finset.univ.filter (fun x : (ZMod (l ^ (s + 1)))ˣ => x ^ (l ^ s) = 1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hb⟩
    rw [← heq, Finset.mem_image] at hbmem
    obtain ⟨k, -, hk⟩ := hbmem
    exact ⟨k, hk⟩
  have hcardG : Fintype.card (ZMod (l ^ (s + 1)))ˣ = l ^ s * (l - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hl]
  have key : ∀ a : (ZMod (l ^ (s + 1)))ˣ, ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL,
      f (ξ ^ (a : ZMod (l ^ (s + 1))).val) = f ξ := by
    intro a
    obtain ⟨k, hk⟩ := hcount (a ^ (l - 1)) (by
      rw [← pow_mul, mul_comm, ← hcardG, pow_card_eq_one])
    have ht : ((ub ^ k)⁻¹ * a) ^ (l - 1) = 1 := by
      rw [mul_pow, inv_pow, ← hk, ← pow_mul, ← pow_mul, mul_comm k]
      first
      | exact inv_mul_cancel _
      | simp
    have hSt : ∀ ξ ∈ primitiveRoots (l ^ (s + 1)) LL,
        f (ξ ^ (((ub ^ k)⁻¹ * a : (ZMod (l ^ (s + 1)))ˣ) : ZMod (l ^ (s + 1))).val) = f ξ := by
      intro ξ hξ
      apply hfΔ _ _ ξ hξ
      rw [← Units.val_pow_eq_pow_val, ht, Units.val_one]
    have ha : a = ub ^ k * ((ub ^ k)⁻¹ * a) := (mul_inv_cancel_left _ _).symm
    intro ξ hξ
    rw [ha]
    exact hmul _ _ (hpowS k) hSt ξ hξ
  intro ξ hξ η hη
  obtain ⟨a, ha, -⟩ := Rs_transitive s hξ hη
  have ha' : ξ ^ (a : ZMod (l ^ (s + 1))).val = η := ha
  rw [← ha', key a ξ hξ]
end LevelStatements.Ln03
