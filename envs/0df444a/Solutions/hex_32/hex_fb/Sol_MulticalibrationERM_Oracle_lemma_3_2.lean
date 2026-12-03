-- Prove2me | solution 1 for MulticalibrationERM.Oracle.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:16:24.586853+00:00
-- url     : https://prove2.me/submissions/45258f1d-2b73-4d47-b568-0cfd52468363

import Mathlib
import Definitions.hex_47.hex_df.Def_MulticalibrationERM_Oracle_Setting
import Definitions.hex_4c.hex_71.Def_MulticalibrationERM_Oracle_Forecast

open MulticalibrationERM.Oracle

lemma syl_sq (k i j : ℕ) : sylvester k i j * sylvester k i j = 1 := by
  induction k generalizing i j with
  | zero => simp [sylvester]
  | succ k ih =>
    simp only [sylvester]
    have := ih (i % 2 ^ k) (j % 2 ^ k)
    split_ifs <;> nlinarith

lemma syl_abs (k i j : ℕ) : |sylvester k i j| ≤ 1 := by
  have := syl_sq k i j
  have h : |sylvester k i j| * |sylvester k i j| = 1 := by rw [← abs_mul, this]; simp
  nlinarith [abs_nonneg (sylvester k i j)]

lemma syl_orth (k : ℕ) : ∀ j j', j < 2 ^ k → j' < 2 ^ k →
    ∑ i ∈ Finset.range (2 ^ k), sylvester k i j * sylvester k i j' =
      if j = j' then (2 ^ k : ℝ) else 0 := by
  induction k with
  | zero =>
    intro j j' hj hj'
    simp at hj hj'
    subst hj hj'
    simp [sylvester]
  | succ k ih =>
    intro j j' hj hj'
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hp : 0 < 2 ^ k := by positivity
    have h1 : ∀ i ∈ Finset.range (2 ^ k), sylvester (k + 1) i j * sylvester (k + 1) i j' =
        sylvester k i (j % 2 ^ k) * sylvester k i (j' % 2 ^ k) := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [sylvester, Nat.mod_eq_of_lt hi]
      have : ¬ (2 ^ k ≤ i) := by omega
      simp [this]
    have h2 : ∀ i ∈ Finset.range (2 ^ k),
        sylvester (k + 1) (2 ^ k + i) j * sylvester (k + 1) (2 ^ k + i) j' =
        (if 2 ^ k ≤ j then -1 else 1) * (if 2 ^ k ≤ j' then -1 else 1) *
        (sylvester k i (j % 2 ^ k) * sylvester k i (j' % 2 ^ k)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have : (2 ^ k + i) % 2 ^ k = i := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
      simp only [sylvester, this]
      have : 2 ^ k ≤ 2 ^ k + i := by omega
      simp only [this, true_and]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum,
      ih _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)]
    by_cases hjj : j = j'
    · subst hjj
      simp only [if_true]
      split_ifs <;> ring
    · simp only [hjj, if_false]
      by_cases hm : j % 2 ^ k = j' % 2 ^ k
      · simp only [hm, if_true]
        have : (2 ^ k ≤ j ∧ ¬ 2 ^ k ≤ j') ∨ (¬ 2 ^ k ≤ j ∧ 2 ^ k ≤ j') := by
          by_contra hc
          apply hjj
          rcases le_or_gt (2 ^ k) j with a | a <;> rcases le_or_gt (2 ^ k) j' with b | b
          · rw [Nat.mod_eq_sub_mod a, Nat.mod_eq_sub_mod b, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hm
            omega
          · exact absurd (Or.inl ⟨a, by omega⟩) hc
          · exact absurd (Or.inr ⟨by omega, b⟩) hc
          · rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at hm
        rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      · simp [hm]

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    HasDistortion (hadamardTests m) (Real.sqrt m) := by
  set k := Nat.clog 2 m with hk
  have hmk : m ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) m
  have hnu : hadNu m = 2 ^ k := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.one_le_sqrt]; exact_mod_cast hm
  · simp [hadamardTests, hnu]
  · intro σ hσ v
    simp only [hadamardTests, List.mem_append, List.mem_map] at hσ
    rcases hσ with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact syl_abs _ _ _
    · rw [abs_neg]; exact syl_abs _ _ _
  · intro b
    set c : ℕ → ℝ := fun i => ∑ v : Fin m, sylvester k i v * b v with hc
    have hsum : ∑ i ∈ Finset.range (2 ^ k), c i ^ 2 = (2 ^ k : ℝ) * ∑ v, b v ^ 2 := by
      have : ∀ i, c i ^ 2 = ∑ v : Fin m, ∑ v' : Fin m,
          b v * b v' * (sylvester k i v * sylvester k i v') := by
        intro i
        simp only [hc, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp only [this]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range (2 ^ k)), ← Finset.mul_sum]
      simp_rw [syl_orth k _ _ (lt_of_lt_of_le (Fin.isLt _) hmk)
        (lt_of_lt_of_le (Fin.isLt _) hmk), Fin.val_eq_val]
      simp [Finset.mul_sum, sq, mul_comm]
    obtain ⟨i, hi, hci⟩ : ∃ i ∈ Finset.range (2 ^ k), ∑ v, b v ^ 2 ≤ c i ^ 2 := by
      apply Finset.exists_le_of_sum_le (by simp)
      rw [hsum]; simp
    have hcs : (∑ v, |b v|) ^ 2 ≤ m * ∑ v, b v ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun v => |b v|)
      simpa [sq_abs] using this
    have hkey : ∑ v, |b v| ≤ Real.sqrt m * |c i| := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun v _ => abs_nonneg (b v)),
        ← Real.sqrt_sq (abs_nonneg (c i)), ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [sq_abs]
      nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    rcases le_or_gt 0 (c i) with h0 | h0
    · refine ⟨fun v => sylvester k i v, ?_, ?_⟩
      · simp only [hadamardTests, List.mem_append, List.mem_map]
        exact Or.inl ⟨i, by simpa [hnu] using hi, rfl⟩
      · rw [abs_of_nonneg h0] at hkey; exact hkey
    · refine ⟨fun v => -sylvester k i v, ?_, ?_⟩
      · simp only [hadamardTests, List.mem_append, List.mem_map]
        exact Or.inr ⟨i, by simpa [hnu] using hi, rfl⟩
      · rw [abs_of_neg h0] at hkey
        simp only [neg_mul, Finset.sum_neg_distrib]
        exact hkey
