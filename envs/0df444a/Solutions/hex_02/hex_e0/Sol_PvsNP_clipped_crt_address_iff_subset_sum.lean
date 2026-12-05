-- Prove2me | solution 1 for PvsNP.clipped_crt_address_iff_subset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:20:59.949833+00:00
-- url     : https://prove2.me/submissions/ebc6b5e0-1ed2-473a-843d-18b334fdd313

import Mathlib

set_option autoImplicit false

namespace PvsNP.ClippedCRTWindow

open scoped BigOperators

/-- Rounding each selected contribution down is harmless in a half-step window
when the sum of all rounding errors is less than half one exact lattice step. -/
theorem rounded_subset_window {ι : Type*} (chosen : Finset ι) (weight packed : ι → ℤ)
    (base period target cap : ℤ) (positive : 0 < period)
    (local_error : ∀ i ∈ chosen,
      0 ≤ period * weight i - base * packed i ∧ period * weight i - base * packed i ≤ cap)
    (budget : 2 * (chosen.card : ℤ) * cap < period) :
    (2 * (period * target) - period < 2 * (base * ∑ i ∈ chosen, packed i) ∧
      base * (∑ i ∈ chosen, packed i) ≤ period * target) ↔
      (∑ i ∈ chosen, weight i) = target := by
  let S := ∑ i ∈ chosen, weight i
  let Z := ∑ i ∈ chosen, packed i
  let E := ∑ i ∈ chosen, (period * weight i - base * packed i)
  change (2 * (period * target) - period < 2 * (base * Z) ∧
    base * Z ≤ period * target) ↔ S = target
  have error_eq : E = period * S - base * Z := by
    simp only [E, S, Z, Finset.sum_sub_distrib, Finset.mul_sum]
  have error_nonneg : 0 ≤ E := Finset.sum_nonneg fun i hi => (local_error i hi).1
  have error_le : E ≤ (chosen.card : ℤ) * cap := by
    calc
      E ≤ ∑ _i ∈ chosen, cap :=
        Finset.sum_le_sum fun i hi => (local_error i hi).2
      _ = _ := by simp
  have error_small : 2 * E < period := by nlinarith
  constructor
  · intro ⟨lower, upper⟩
    by_contra different
    rcases lt_or_gt_of_ne different with below | above
    · have order : S + 1 ≤ target := by omega
      have scaled := mul_le_mul_of_nonneg_left order positive.le
      rw [mul_add, mul_one] at scaled
      linarith
    · have order : target + 1 ≤ S := by omega
      have scaled := mul_le_mul_of_nonneg_left order positive.le
      rw [mul_add, mul_one] at scaled
      linarith
  · intro exact_sum
    have scaled : period * S = period * target := by rw [exact_sum]
    constructor <;> linarith

theorem floor_contribution_error (weight base part cofactor : ℕ) (positive : 0 < base) :
    let period := (part : ℤ) * cofactor
    let packed := (cofactor : ℤ) * ((weight * part) / base : ℕ)
    period * weight - base * packed = (cofactor : ℤ) * ((weight * part) % base : ℕ) ∧
      0 ≤ period * weight - base * packed ∧
      period * weight - base * packed ≤ (cofactor : ℤ) * ((base - 1 : ℕ) : ℤ) := by
  dsimp only
  have mod_add_div := Nat.mod_add_div (weight * part) base
  have identity : ((weight * part) % base : ℕ) +
      base * ((weight * part) / base) = weight * part := mod_add_div
  have cast_identity : (((weight * part) % base : ℕ) : ℤ) +
      (base : ℤ) * (((weight * part) / base : ℕ) : ℤ) = (weight : ℤ) * part := by
    exact_mod_cast identity
  have weighted := congrArg ((cofactor : ℤ) * ·) cast_identity
  have error_eq : (part : ℤ) * cofactor * weight -
      (base : ℤ) * ((cofactor : ℤ) * ((weight * part) / base : ℕ)) =
      (cofactor : ℤ) * ((weight * part) % base : ℕ) := by
    nlinarith only [weighted]
  refine ⟨error_eq, ?_, ?_⟩
  · rw [error_eq]
    positivity
  · rw [error_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show (weight * part) % base ≤ base - 1 by
      have bound := Nat.mod_lt (weight * part) positive
      omega)

/-- Equal neighboring choices force a single shared choice along a path. -/
theorem path_forces_one_choice (values : List Bool) (start : Bool)
    (compat : (start :: values).IsChain Eq) :
    ∀ bit ∈ values, bit = start := by
  induction values generalizing start with
  | nil => simp
  | cons next tail ih =>
      obtain ⟨eq, rest⟩ := List.isChain_cons_cons.mp compat
      intro bit member
      rcases List.mem_cons.mp member with here | later
      · exact here.trans eq.symm
      · exact (ih next rest bit later).trans eq.symm

/-- Within one common period, a selected residue vector identifies only one address. -/
theorem unique_address_of_prime_residues (ps : Finset ℕ)
    (prime : ∀ p ∈ ps, p.Prime) {a b : ℕ}
    (a_range : a < ∏ p ∈ ps, p) (b_range : b < ∏ p ∈ ps, p)
    (same : ∀ p ∈ ps, a ≡ b [MOD p]) : a = b := by
  have ordered (x y : ℕ) (order : x ≤ y) (range : y < ∏ p ∈ ps, p)
      (eqmod : ∀ p ∈ ps, x ≡ y [MOD p]) : x = y := by
    have divisor : (∏ p ∈ ps, p) ∣ y - x :=
      Finset.prod_primes_dvd _ (fun p hp => (prime p hp).prime)
        (fun p hp => (Nat.modEq_iff_dvd' order).mp (eqmod p hp))
    have zero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt divisor (by omega)
    omega
  rcases le_total a b with ab | ba
  · exact ordered a b ab b_range same
  · exact (ordered b a ba a_range fun p hp => (same p hp).symm).symm

theorem packed_sum_residues {ι : Type*} [DecidableEq ι] (chosen : Finset ι)
    (packed : ι → ℕ) (p : ℕ) (owner : ι)
    (support : ∀ i, i ≠ owner → p ∣ packed i) :
    (∑ i ∈ chosen, packed i) ≡ (if owner ∈ chosen then packed owner else 0) [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
  calc
    ∑ i ∈ chosen, (packed i : ZMod p) =
        ∑ i ∈ chosen, if i = owner then (packed owner : ZMod p) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases eq : i = owner
      · simp [eq]
      · simp [eq, (ZMod.natCast_eq_zero_iff _ _).mpr (support i eq)]
    _ = _ := by
      by_cases member : owner ∈ chosen <;> simp [member]

theorem clipped_address_iff_subset_sum {ι : Type*} [DecidableEq ι] (items : Finset ι)
    (ps : Finset ℕ) (owner : ℕ → ι) (weight packed : ι → ℕ) (base target cap : ℤ)
    (prime : ∀ p ∈ ps, p.Prime)
    (support : ∀ p ∈ ps, ∀ i, i ≠ owner p → p ∣ packed i)
    (inside : ∑ i ∈ items, packed i < ∏ p ∈ ps, p)
    (local_error : ∀ i ∈ items,
      0 ≤ ((∏ p ∈ ps, p : ℕ) : ℤ) * weight i - base * packed i ∧
      ((∏ p ∈ ps, p : ℕ) : ℤ) * weight i - base * packed i ≤ cap)
    (budget : 2 * (items.card : ℤ) * cap < ((∏ p ∈ ps, p : ℕ) : ℤ))
    (cap_nonneg : 0 ≤ cap) :
    let L := ∏ p ∈ ps, p
    (∃ u : ℕ, u < L ∧ 2 * ((L : ℤ) * target) - L < 2 * (base * u) ∧
      base * u ≤ (L : ℤ) * target ∧
      ∃ chosen ⊆ items, ∀ p ∈ ps,
        u ≡ (if owner p ∈ chosen then packed (owner p) else 0) [MOD p]) ↔
    ∃ chosen ⊆ items, (∑ i ∈ chosen, (weight i : ℤ)) = target := by
  dsimp only
  have selection (chosen : Finset ι) (sub : chosen ⊆ items) :
      let u := ∑ i ∈ chosen, packed i
      u < ∏ p ∈ ps, p ∧
      (2 * (((∏ p ∈ ps, p : ℕ) : ℤ) * target) - (∏ p ∈ ps, p : ℕ) <
        2 * (base * u) ∧ base * u ≤ ((∏ p ∈ ps, p : ℕ) : ℤ) * target ↔
      (∑ i ∈ chosen, (weight i : ℤ)) = target) := by
    dsimp only
    refine ⟨(Finset.sum_le_sum_of_subset sub).trans_lt inside, ?_⟩
    have card_le : (chosen.card : ℤ) ≤ items.card := by
      exact_mod_cast Finset.card_le_card sub
    have error_budget : 2 * (chosen.card : ℤ) * cap < ((∏ p ∈ ps, p : ℕ) : ℤ) := by
      have less := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card_le (by decide : (0 : ℤ) ≤ 2)) cap_nonneg
      exact less.trans_lt budget
    have positive : (0 : ℤ) < ((∏ p ∈ ps, p : ℕ) : ℤ) := by exact_mod_cast (Nat.zero_le _ |>.trans_lt inside)
    rw [Nat.cast_sum]
    exact rounded_subset_window chosen (fun i => weight i) (fun i => packed i)
      base _ target cap positive (fun i hi => local_error i (sub hi)) error_budget
  constructor
  · rintro ⟨u, range, lower, upper, chosen, sub, congruences⟩
    obtain ⟨rangeSum, window⟩ := selection chosen sub
    have equal : u = ∑ i ∈ chosen, packed i :=
      unique_address_of_prime_residues ps prime range rangeSum fun p hp =>
        (congruences p hp).trans (packed_sum_residues chosen packed p
          (owner p) (support p hp)).symm
    exact ⟨chosen, sub, window.mp ⟨equal ▸ lower, equal ▸ upper⟩⟩
  · rintro ⟨chosen, sub, exact_sum⟩
    obtain ⟨rangeSum, window⟩ := selection chosen sub
    obtain ⟨lower, upper⟩ := window.mpr exact_sum
    exact ⟨_, rangeSum, lower, upper, chosen, sub, fun p hp =>
      packed_sum_residues chosen packed p (owner p) (support p hp)⟩

end PvsNP.ClippedCRTWindow

open scoped BigOperators

theorem solution {ι : Type*} [DecidableEq ι] (items : Finset ι)
    (ps : Finset ℕ) (owner : ℕ → ι) (weight packed : ι → ℕ) (base target cap : ℤ)
    (prime : ∀ p ∈ ps, p.Prime)
    (support : ∀ p ∈ ps, ∀ i, i ≠ owner p → p ∣ packed i)
    (inside : ∑ i ∈ items, packed i < ∏ p ∈ ps, p)
    (local_error : ∀ i ∈ items,
      0 ≤ ((∏ p ∈ ps, p : ℕ) : ℤ) * weight i - base * packed i ∧
      ((∏ p ∈ ps, p : ℕ) : ℤ) * weight i - base * packed i ≤ cap)
    (budget : 2 * (items.card : ℤ) * cap < ((∏ p ∈ ps, p : ℕ) : ℤ))
    (cap_nonneg : 0 ≤ cap) :
    let L := ∏ p ∈ ps, p
    (∃ u : ℕ, u < L ∧ 2 * ((L : ℤ) * target) - L < 2 * (base * u) ∧
      base * u ≤ (L : ℤ) * target ∧
      ∃ chosen ⊆ items, ∀ p ∈ ps,
        u ≡ (if owner p ∈ chosen then packed (owner p) else 0) [MOD p]) ↔
    ∃ chosen ⊆ items, (∑ i ∈ chosen, (weight i : ℤ)) = target := by
  exact PvsNP.ClippedCRTWindow.clipped_address_iff_subset_sum items ps owner weight packed base target cap prime support inside local_error budget cap_nonneg
