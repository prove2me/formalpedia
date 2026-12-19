-- Prove2me | solution 1 for MixedPB.theorem_1_spending_per_satisfaction_gt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:09:19.217477+00:00
-- url     : https://prove2.me/submissions/23516d4c-07ef-42b3-a1b8-b06ed6c3a902

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P) (p : P) (N' : Finset (Fin n))
    (hN' : N'.Nonempty) (br : Fin n → ℝ)
    (hbr : ∑ i ∈ N', br i < I.cost p)
    (hviol : ∀ i ∈ N', costSatisfaction I i Pstar + I.cost p ≤
      (N'.card : ℝ) / n * (α * I.budget)) :
    ∑ i ∈ N', costSatisfaction I i Pstar <
      (N'.card : ℝ) * ∑ i ∈ N', (α * I.budget / n - br i) := by
  have hk : (0 : ℝ) < N'.card := by exact_mod_cast hN'.card_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  set a : ℝ := α * I.budget / n with ha
  have hca : (N'.card : ℝ) / n * (α * I.budget) = N'.card * a := by
    rw [ha]; field_simp
  have h1 : ∑ i ∈ N', costSatisfaction I i Pstar ≤ N'.card * (N'.card * a - I.cost p) := by
    have := Finset.sum_le_sum fun i hi => (by have := hviol i hi; rw [hca] at this; linarith :
      costSatisfaction I i Pstar ≤ N'.card * a - I.cost p)
    rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
  have h2 : ∑ i ∈ N', (a - br i) = N'.card * a - ∑ i ∈ N', br i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h2]
  have : (N'.card : ℝ) * (N'.card * a - I.cost p) < N'.card * (N'.card * a - ∑ i ∈ N', br i) :=
    mul_lt_mul_of_pos_left (by linarith) hk
  linarith
