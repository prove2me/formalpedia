-- Prove2me | solution 1 for DeepQOperator.eq_43
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:36:50.473149+00:00
-- url     : https://prove2.me/submissions/520de41b-773a-4d7e-8d1a-507d2c0f9a15

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family

open Finset

namespace Sol_DQ_eq_43
open DeepQOperator

/-- Walsh word on naturals. -/
noncomputable def W (r i v : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((Finset.range r).filter (fun k => (i.testBit k && v.testBit k) = true)).card

lemma walsh_eq (r i : ℕ) (v : Fin (2 ^ r)) : walsh r i v = W r i v := rfl

lemma W_sq (r i v : ℕ) : W r i v * W r i v = 1 := by
  unfold W; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma W_cases (r i v : ℕ) : W r i v = 1 ∨ W r i v = -1 := by
  unfold W; exact neg_one_pow_eq_or ℝ _

lemma W_succ (r i v : ℕ) :
    W (r + 1) i v = W r i v * (if (i.testBit r && v.testBit r) = true then -1 else 1) := by
  unfold W
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
  · simp

lemma W_low (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i v = W r i v := by
  rw [W_succ, Nat.testBit_eq_false_of_lt hv]; simp

lemma W_high (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i (2 ^ r + v) = W r i v * (if i.testBit r = true then -1 else 1) := by
  rw [W_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hv]
  congr 1
  · unfold W
    congr 2
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.testBit_two_pow_add_gt hk]
  · simp

lemma sum_W (r i j : ℕ) :
    ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v =
      if (∀ k < r, i.testBit k = j.testBit k) then (2 ^ r : ℝ) else 0 := by
  induction r with
  | zero => simp [W]
  | succ r ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i v * W (r + 1) j v
        = ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v := by
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_low _ _ _ hv, W_low _ _ _ hv]
    have h2 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i (2 ^ r + v) * W (r + 1) j (2 ^ r + v)
        = (∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v) *
          ((if i.testBit r = true then -1 else 1) * (if j.testBit r = true then -1 else 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_high _ _ _ hv, W_high _ _ _ hv]; ring
    rw [h1, h2, ih]
    have key : (∀ k < r + 1, i.testBit k = j.testBit k) ↔
        ((∀ k < r, i.testBit k = j.testBit k) ∧ i.testBit r = j.testBit r) := by
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h r (by omega)⟩
      · rintro ⟨h, h'⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact h k hk
        · subst hk; exact h'
    by_cases hA : ∀ k < r, i.testBit k = j.testBit k
    · by_cases hB : i.testBit r = j.testBit r
      · rw [if_pos hA, if_pos (key.mpr ⟨hA, hB⟩), hB]; split_ifs <;> ring
      · rw [if_pos hA, if_neg (fun h => hB (key.mp h).2)]
        cases hi : i.testBit r <;> cases hj : j.testBit r <;> simp_all
    · rw [if_neg hA, if_neg (fun h => hA (key.mp h).1)]; ring

lemma exists_bit_ne (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ¬ ∀ k < r, i.testBit k = j.testBit k := by
  intro h
  apply hij
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < r
  · exact h k hk
  · have h2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem orth (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ∑ v : Fin (2 ^ r), walsh r i v * walsh r j v = 0 := by
  simp only [walsh_eq]
  rw [Fin.sum_univ_eq_sum_range (fun v => W r i v * W r j v), sum_W,
    if_neg (exists_bit_ne r i j hi hj hij)]

theorem norm_sq (r i : ℕ) : ∑ v : Fin (2 ^ r), walsh r i v * walsh r i v = (2 ^ r : ℝ) := by
  simp only [walsh_eq, W_sq]; simp

lemma abs_sub_eq (x y : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    |x - y| = 1 - x * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem l1 (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ∑ v : Fin (2 ^ r), |walsh r i v - walsh r j v| = (2 ^ r : ℝ) := by
  have : ∀ v : Fin (2 ^ r), |walsh r i v - walsh r j v| = 1 - walsh r i v * walsh r j v :=
    fun v => abs_sub_eq _ _ (W_cases _ _ _) (W_cases _ _ _)
  simp only [this, Finset.sum_sub_distrib, orth r i j hi hj hij]
  simp


lemma gram (m : ℕ) (i j : Fin m) :
    ∑ v : Addr m, walsh (rr m) i v * walsh (rr m) j v = if i = j then (nn m : ℝ) else 0 := by
  have hm : m ≤ 2 ^ rr m := Nat.le_pow_clog (by norm_num) m
  split_ifs with h
  · subst h; rw [norm_sq]; simp
  · exact orth (rr m) i j (by omega) (by omega) (fun h' => h (Fin.ext h'))

theorem bessel (m : ℕ) (a : Addr m → ℝ) :
    ∑ i : Fin m, (∑ v : Addr m, walsh (rr m) i v * a v) ^ 2 / (nn m : ℝ) ≤ ∑ v, a v ^ 2 := by
  set N : ℝ := (nn m : ℝ) with hN
  have hN0 : N ≠ 0 := by rw [hN]; positivity
  set c : Fin m → Addr m → ℝ := fun i v => walsh (rr m) i v with hc
  set p : Fin m → ℝ := fun i => ∑ v, c i v * a v with hp
  change ∑ i, p i ^ 2 / N ≤ _
  have hg : ∀ i j, ∑ v, c i v * c j v = if i = j then N else 0 := gram m
  set e : Addr m → ℝ := fun v => a v - ∑ i, (p i / N) * c i v with he
  have T1 : ∑ v, 2 * a v * (∑ i, (p i / N) * c i v) = 2 * ∑ i, p i ^ 2 / N := by
    calc ∑ v, 2 * a v * (∑ i, (p i / N) * c i v)
        = ∑ v, ∑ i, 2 * (p i / N) * (c i v * a v) := by
          apply Finset.sum_congr rfl; intro v _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i, ∑ v, 2 * (p i / N) * (c i v * a v) := Finset.sum_comm
      _ = ∑ i, 2 * (p i / N) * p i := by
          apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
      _ = 2 * ∑ i, p i ^ 2 / N := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have T2 : ∑ v, (∑ i, (p i / N) * c i v) ^ 2 = ∑ i, p i ^ 2 / N := by
    calc ∑ v, (∑ i, (p i / N) * c i v) ^ 2
        = ∑ v, ∑ i, ∑ j, (p i / N) * (p j / N) * (c i v * c j v) := by
          apply Finset.sum_congr rfl; intro v _
          rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ i, ∑ j, ∑ v, (p i / N) * (p j / N) * (c i v * c j v) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (p i / N) * (p j / N) * (if i = j then N else 0) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.mul_sum, hg]
      _ = ∑ i, p i ^ 2 / N := by
          apply Finset.sum_congr rfl; intro i _
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          field_simp
  have hexp : ∑ v, e v ^ 2 = ∑ v, a v ^ 2 - ∑ i, p i ^ 2 / N := by
    simp only [he, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, T1, T2]; ring
  have h0 : 0 ≤ ∑ v, e v ^ 2 := Finset.sum_nonneg (fun v _ => sq_nonneg _)
  linarith

end Sol_DQ_eq_43

open Finset in
open DeepQOperator in
theorem solution (m : ℕ) (hm : 2 ≤ m) (θ : Coord m → ℝ) :
    ∑ i : Fin m, bScore m i θ ^ 2 ≤ (∑ v : Addr m, θ (Sum.inl v) ^ 2) / (4 * (nn m : ℝ)) ∧
    ((∀ v : Addr m, θ (Sum.inl v) ∈ Set.Icc (-1 : ℝ) 1) → ∑ i : Fin m, bScore m i θ ^ 2 ≤ 1 / 4) := by
  have hN : (0 : ℝ) < (nn m : ℝ) := by positivity
  have hB := Sol_DQ_eq_43.bessel m (fun v => θ (Sum.inl v))
  have h1 : ∑ i : Fin m, bScore m i θ ^ 2 ≤ (∑ v : Addr m, θ (Sum.inl v) ^ 2) / (4 * (nn m : ℝ)) := by
    have : ∑ i : Fin m, bScore m i θ ^ 2 =
        (∑ i : Fin m, (∑ v : Addr m, walsh (rr m) i v * θ (Sum.inl v)) ^ 2 / (nn m : ℝ)) /
          (4 * (nn m : ℝ)) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
      unfold bScore; field_simp; ring
    rw [this]; exact div_le_div_of_nonneg_right hB (by positivity)
  refine ⟨h1, fun hc => le_trans h1 ?_⟩
  have hs : ∑ v : Addr m, θ (Sum.inl v) ^ 2 ≤ (nn m : ℝ) := by
    calc ∑ v : Addr m, θ (Sum.inl v) ^ 2 ≤ ∑ _v : Addr m, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro v _
          obtain ⟨h1, h2⟩ := hc v
          nlinarith
      _ = (nn m : ℝ) := by simp
  rw [div_le_iff₀ (by positivity)]; linarith
