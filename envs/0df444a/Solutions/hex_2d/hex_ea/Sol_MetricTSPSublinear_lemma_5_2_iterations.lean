-- Prove2me | solution 1 for MetricTSPSublinear.lemma_5_2_iterations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:27.697053+00:00
-- url     : https://prove2.me/submissions/2de2213c-7578-4e36-b1e9-1426dffd0755

import Mathlib

theorem solution (ε Mhat a₀ : ℝ) (hε : 0 < ε) (hM : 0 < Mhat) (ha₀ : 0 < a₀) (J : ℕ) (K : ℕ → ℝ)
    (h0 : 0 ≤ K 0) (hbound : K J ≤ Mhat) (hinc : ∀ j < J, K j + ε * Mhat ≤ K (j + 1)) :
    (J : ℝ) ≤ 1 / ε ∧ a₀ / (10 : ℝ) ^ (1 / ε) ≤ a₀ / (10 : ℝ) ^ J ∧ 0 < a₀ / (10 : ℝ) ^ J := by
  have hgrow : ∀ j ≤ J, K 0 + j * (ε * Mhat) ≤ K j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := hinc i (Nat.lt_of_succ_le hi)
      push_cast; linarith
  have hJ : (J : ℝ) * ε ≤ 1 := by
    have := hgrow J le_rfl
    have h3 : (J : ℝ) * ε * Mhat ≤ Mhat := by nlinarith
    by_contra hc; push Not at hc
    nlinarith
  have hJ' : (J : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; exact hJ
  refine ⟨hJ', ?_, by positivity⟩
  apply div_le_div_of_nonneg_left ha₀.le (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ'
