-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.label_collision_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:33:05.913549+00:00
-- url     : https://prove2.me/submissions/71970399-3d8a-4da4-a0bd-c63f6c092dd1

import Mathlib
set_option autoImplicit false
theorem solution (p k : ℕ) (hp : 0 < p) (m : ℕ → ℕ) (hm : ∀ r ∈ Finset.Ico p (2 * p), m r ≤ k) :
    (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2) ≤ (k : ℝ) ^ 2 / (4 * p) ∧
      ((∀ r ∈ Finset.Ico p (2 * p), m r = k) →
        (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2) = (k : ℝ) ^ 2 / (4 * p)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hcard : ((Finset.Ico p (2 * p)).card : ℝ) = p := by
    rw [Nat.card_Ico]; push_cast [show 2 * p - p = p by omega]; ring
  have hconst : (∑ _r ∈ Finset.Ico p (2 * p), ((k : ℝ) / (2 * p)) ^ 2) = (k : ℝ) ^ 2 / (4 * p) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
    ring
  constructor
  · calc (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2)
        ≤ ∑ _r ∈ Finset.Ico p (2 * p), ((k : ℝ) / (2 * p)) ^ 2 := by
          apply Finset.sum_le_sum
          intro r hr
          have h2 : (m r : ℝ) ≤ k := by exact_mod_cast hm r hr
          exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h2 (by positivity)) 2
      _ = _ := hconst
  · intro heq
    rw [← hconst]
    apply Finset.sum_congr rfl
    intro r hr
    rw [heq r hr]
