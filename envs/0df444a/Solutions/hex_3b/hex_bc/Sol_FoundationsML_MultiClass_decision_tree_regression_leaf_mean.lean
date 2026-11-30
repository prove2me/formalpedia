-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_regression_leaf_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:21:19.408355+00:00
-- url     : https://prove2.me/submissions/20280444-840f-4538-9355-045c87550d6e

import Mathlib

theorem solution {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → ℝ) (c : ℝ) :
    let μ : ℝ := (∑ i ∈ s, y i) / s.card
    ∑ i ∈ s, (y i - c) ^ 2 = ∑ i ∈ s, (y i - μ) ^ 2 + s.card * (c - μ) ^ 2 ∧
      ∑ i ∈ s, (y i - μ) ^ 2 ≤ ∑ i ∈ s, (y i - c) ^ 2 ∧
      (∑ i ∈ s, (y i - c) ^ 2 = ∑ i ∈ s, (y i - μ) ^ 2 → c = μ) := by
  intro μ
  have hcard : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsum : ∑ i ∈ s, y i = s.card * μ := by
    simp only [μ]; field_simp
  clear_value μ
  have hdec : ∑ i ∈ s, (y i - c) ^ 2 = ∑ i ∈ s, (y i - μ) ^ 2 + s.card * (c - μ) ^ 2 := by
    have e : ∀ i, (y i - c) ^ 2 = (y i - μ) ^ 2 + 2 * (μ - c) * (y i - μ) + (c - μ) ^ 2 := by
      intro i; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨hdec, ?_, ?_⟩
  · rw [hdec]; have : 0 ≤ (s.card : ℝ) * (c - μ) ^ 2 := by positivity
    linarith
  · intro h
    rw [hdec] at h
    have h2 : (s.card : ℝ) * (c - μ) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3; linarith
