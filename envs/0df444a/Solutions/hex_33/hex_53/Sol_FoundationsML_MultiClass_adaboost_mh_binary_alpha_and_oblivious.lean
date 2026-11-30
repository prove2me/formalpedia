-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_binary_alpha_and_oblivious
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:52:56.583019+00:00
-- url     : https://prove2.me/submissions/4986a797-0428-47a0-8993-57368141bffd

import Mathlib

open Finset in
theorem solution (m k : ℕ) (Y : Fin m → Finset (Fin k)) (D : Fin m → Fin k → ℝ)
    (hsum : ∑ i, ∑ l, D i l = 1) (h : Fin m → Fin k → ℝ) (hh : ∀ i l, h i l = 1 ∨ h i l = -1)
    (r : ℝ) (hr : r = ∑ i, ∑ l, D i l * (if l ∈ Y i then 1 else -1) * h i l)
    (hr1 : -1 < r) (hr2 : r < 1) :
    ∑ i, ∑ l, D i l * Real.exp (-(1 / 2 * Real.log ((1 + r) / (1 - r)) *
        (if l ∈ Y i then 1 else -1) * h i l)) = Real.sqrt (1 - r ^ 2) ∧
    (1 - r) / 2 = ∑ i, ∑ l, (if h i l ≠ (if l ∈ Y i then 1 else -1) then D i l else 0) ∧
    ∀ g : Fin k → ℝ, (∀ l, g l = 1 ∨ g l = -1) →
      ∑ i, ∑ l, D i l * (if l ∈ Y i then 1 else -1) * g l ≤
        ∑ i, ∑ l, D i l * (if l ∈ Y i then 1 else -1) *
          (if 0 ≤ ∑ j, D j l * (if l ∈ Y j then 1 else -1) then 1 else -1) := by
  set s : Fin m → Fin k → ℝ := fun i l => if l ∈ Y i then 1 else -1 with hs
  have hs1 : ∀ i l, s i l = 1 ∨ s i l = -1 := by
    intro i l; simp only [hs]; split_ifs <;> simp
  -- product of signs
  have hsh : ∀ i l, s i l * h i l = 1 ∨ s i l * h i l = -1 := by
    intro i l
    rcases hs1 i l with h1 | h1 <;> rcases hh i l with h2 | h2 <;> rw [h1, h2] <;> norm_num
  simp only [show ∀ i l, (if l ∈ Y i then (1:ℝ) else -1) = s i l from fun _ _ => rfl] at hr ⊢
  refine ⟨?_, ?_, ?_⟩
  · set α := 1 / 2 * Real.log ((1 + r) / (1 - r)) with hα
    have pt : ∀ i l, D i l * Real.exp (-(α * s i l * h i l)) =
        D i l * (1 + s i l * h i l) / 2 * Real.exp (-α) +
          D i l * (1 - s i l * h i l) / 2 * Real.exp α := by
      intro i l
      rcases hsh i l with e | e
      · rw [mul_assoc α, e]; ring_nf
      · rw [mul_assoc α, e]; ring_nf
    simp only [pt, sum_add_distrib, ← sum_mul, ← sum_div]
    have hA : ∑ i, ∑ l, D i l * (1 + s i l * h i l) = 1 + r := by
      have e : ∀ i l, D i l * (1 + s i l * h i l) = D i l + D i l * s i l * h i l :=
        fun i l => by ring
      simp only [e, sum_add_distrib, hsum, ← hr]
    have hB : ∑ i, ∑ l, D i l * (1 - s i l * h i l) = 1 - r := by
      have e : ∀ i l, D i l * (1 - s i l * h i l) = D i l - D i l * s i l * h i l :=
        fun i l => by ring
      simp only [e, sum_sub_distrib, hsum, ← hr]
    rw [hA, hB]
    have hp : 0 < 1 + r := by linarith
    have hq : 0 < 1 - r := by linarith
    set q := Real.exp α with hqdef
    have hqpos : 0 < q := Real.exp_pos _
    have hq2 : q * q = (1 + r) / (1 - r) := by
      rw [hqdef, ← Real.exp_add, show α + α = Real.log ((1 + r) / (1 - r)) by rw [hα]; ring,
        Real.exp_log (div_pos hp hq)]
    rw [Real.exp_neg, ← hqdef]
    have hval : (1 + r) / 2 * q⁻¹ + (1 - r) / 2 * q = (1 + r) / q := by
      field_simp
      have : (1 - r) * (q * q) = 1 + r := by rw [hq2]; field_simp
      nlinarith [this]
    rw [hval]
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hp hqpos)]
    field_simp
    have : (1 - r) * (q * q) = 1 + r := by rw [hq2]; field_simp
    nlinarith [this]
  · rw [hr, ← hsum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rcases hs1 i l with h1 | h1 <;> rcases hh i l with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · intro g hg
    rw [sum_comm, sum_comm (f := fun i l => D i l * s i l *
      (if 0 ≤ ∑ j, D j l * s j l then 1 else -1))]
    refine sum_le_sum fun l _ => ?_
    rw [← sum_mul, ← sum_mul]
    rcases hg l with e | e <;> rw [e] <;> split_ifs with hc <;> linarith
