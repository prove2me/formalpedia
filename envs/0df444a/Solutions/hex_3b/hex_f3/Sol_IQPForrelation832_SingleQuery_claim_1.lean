-- Prove2me | solution 1 for IQPForrelation832.SingleQuery.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T09:02:35.900189+00:00
-- url     : https://prove2.me/submissions/c38277d1-8589-4608-a90f-091eaf891c4d

import Definitions.hex_b5.hex_2f.Def_IQPForrelation832_SingleQuery_Programs

namespace IQPForrelation832.SingleQuery

lemma c1_neg (a b : ZMod 2) : (-1:ℝ)^(a+b).val = (-1)^a.val * (-1)^b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 2, pow_add, pow_mul]
  simp

lemma c1_chi_sum {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ZMod 2) :
    (-1:ℝ)^((∑ k ∈ s, f k).val) = ∏ k ∈ s, (-1:ℝ)^(f k).val := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, c1_neg, ih]

lemma c1_char {n : ℕ} (x y : Cube n) : character x y = ∏ k, (-1:ℝ)^((x k * y k).val) := by
  rw [← c1_chi_sum]; rfl

lemma c1_S {n : ℕ} (x : Cube n) :
    (∑ y, character x y) = (if x = 0 then (2 : ℝ)^n else 0) := by
  simp only [c1_char]
  rw [← Fintype.prod_sum (fun k b => (-1:ℝ)^((x k * b).val))]
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hf : ∀ k, ∑ b : ZMod 2, (-1:ℝ)^((x k * b).val) = if x k = 0 then 2 else 0 := by
    intro k
    rw [hu, Finset.sum_pair (by decide)]
    have ha : x k = 0 ∨ x k = 1 := by generalize x k = a; revert a; decide
    rcases ha with h | h <;> rw [h] <;> norm_num [ZMod.val_one]
  rw [Finset.prod_congr rfl fun k _ => hf k]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma c1_shift {n : ℕ} (x y : Cube n) :
    (-1:ℝ)^(weight y) * character x y = character (x + 1) y := by
  rw [c1_char, c1_char, weight, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Pi.add_apply, Pi.one_apply, add_mul, one_mul, c1_neg, mul_comm]

lemma c1_one {n : ℕ} (x : Cube n) : x + 1 = 0 ↔ x = 1 := by
  rw [add_eq_zero_iff_eq_neg]
  have : (-1 : Cube n) = 1 := by funext i; simp only [Pi.neg_apply, Pi.one_apply]; decide
  rw [this]

theorem claim_1' (n : ℕ) (x : Cube n) :
    (∑ y, character x y) = (if x = 0 then (2 : ℝ)^n else 0) ∧
    (∑ y, if Even (weight y) then character x y else 0) =
      (2 : ℝ)^n / 2 * ((if x = 0 then 1 else 0) + (if x = 1 then 1 else 0)) ∧
    (∑ y, if Odd (weight y) then character x y else 0) =
      (2 : ℝ)^n / 2 * ((if x = 0 then 1 else 0) - (if x = 1 then 1 else 0)) := by
  have hE : ∀ y : Cube n, (if Even (weight y) then character x y else 0) =
      (character x y + character (x+1) y) / 2 := by
    intro y; rw [← c1_shift]
    rcases Nat.even_or_odd (weight y) with h | h
    · rw [if_pos h, h.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]; ring
  have hO : ∀ y : Cube n, (if Odd (weight y) then character x y else 0) =
      (character x y - character (x+1) y) / 2 := by
    intro y; rw [← c1_shift]
    rcases Nat.even_or_odd (weight y) with h | h
    · rw [if_neg (Nat.not_odd_iff_even.2 h), h.neg_one_pow]; ring
    · rw [if_pos h, h.neg_one_pow]; ring
  refine ⟨c1_S x, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun y _ => hE y, ← Finset.sum_div, Finset.sum_add_distrib,
      c1_S, c1_S]
    simp only [c1_one]
    split_ifs <;> ring
  · rw [Finset.sum_congr rfl fun y _ => hO y, ← Finset.sum_div, Finset.sum_sub_distrib,
      c1_S, c1_S]
    simp only [c1_one]
    split_ifs <;> ring

end IQPForrelation832.SingleQuery

open IQPForrelation832.SingleQuery

theorem solution (n : ℕ) (x : Cube n) :
    (∑ y, character x y) = (if x = 0 then (2 : ℝ)^n else 0) ∧
    (∑ y, if Even (weight y) then character x y else 0) =
      (2 : ℝ)^n / 2 * ((if x = 0 then 1 else 0) + (if x = 1 then 1 else 0)) ∧
    (∑ y, if Odd (weight y) then character x y else 0) =
      (2 : ℝ)^n / 2 * ((if x = 0 then 1 else 0) - (if x = 1 then 1 else 0)) := claim_1' n x
