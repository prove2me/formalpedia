-- Prove2me | solution 1 for FoundationsML.ModelSelection.square_and_squared_hinge_phi_loss_pointwise_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:19:25.202052+00:00
-- url     : https://prove2.me/submissions/be2cb63d-d666-46be-81ee-a379282ac170

import Mathlib

theorem solution (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∀ u : ℝ, 4 * η * (1 - η) ≤ η * (1 + -u) ^ 2 + (1 - η) * (1 + u) ^ 2) ∧
      η * (1 + -(2 * η - 1)) ^ 2 + (1 - η) * (1 + (2 * η - 1)) ^ 2 = 4 * η * (1 - η) ∧
      (∀ u : ℝ, 4 * η * (1 - η) ≤
        η * (max 0 (1 + -u)) ^ 2 + (1 - η) * (max 0 (1 + u)) ^ 2) ∧
      η * (max 0 (1 + -(2 * η - 1))) ^ 2 + (1 - η) * (max 0 (1 + (2 * η - 1))) ^ 2 =
        4 * η * (1 - η) := by
  have sq : ∀ u : ℝ, 4 * η * (1 - η) ≤ η * (1 + -u) ^ 2 + (1 - η) * (1 + u) ^ 2 := by
    intro u; nlinarith [sq_nonneg (u - (2 * η - 1))]
  have sqe : η * (1 + -(2 * η - 1)) ^ 2 + (1 - η) * (1 + (2 * η - 1)) ^ 2 =
      4 * η * (1 - η) := by ring
  refine ⟨sq, sqe, fun u => ?_, ?_⟩
  · rcases le_or_gt u 1 with hu1 | hu1
    · rcases le_or_gt (-1) u with hu2 | hu2
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        exact sq u
      · rw [max_eq_right (by linarith : (0:ℝ) ≤ 1 + -u), max_eq_left (by linarith : 1 + u ≤ 0)]
        have : 4 ≤ (1 + -u) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this h0]
    · rw [max_eq_left (by linarith : 1 + -u ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ 1 + u)]
      have : 4 ≤ (1 + u) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 1 - η)]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    exact sqe
