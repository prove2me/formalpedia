-- Prove2me | solution 1 for MindUploadLearning.three_delay_ratio_sharp_bounded_error
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:34:38.785915+00:00
-- url     : https://prove2.me/submissions/a1b93c49-c055-4549-b2d6-a6be6aab0093

import Mathlib

theorem solution (d γ ε : ℝ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hd : 2 * ε < d) :
    let est : ℝ → ℝ → ℝ → ℝ := fun x y z => (γ * d + y - z) / (d + x - y)
    let M : ℝ := 2 * ε * (1 + γ) / (d - 2 * ε)
    (∀ x y z, |x| ≤ ε → |y| ≤ ε → |z| ≤ ε → |est x y z - γ| ≤ M) ∧
      |est (-ε) ε (-ε) - γ| = M := by
  dsimp only
  have hd2 : 0 < d - 2 * ε := by linarith
  have hN : 0 ≤ 2 * ε * (1 + γ) := by
    nlinarith [mul_nonneg hε (show 0 ≤ 1 + γ by linarith)]
  constructor
  · intro x y z hx hy hz
    have hx1 : -ε ≤ x := (abs_le.mp hx).1
    have hy2 : y ≤ ε := (abs_le.mp hy).2
    have hD : 0 < d + x - y := by linarith
    have hDle : d - 2 * ε ≤ d + x - y := by linarith
    have hdiff : (γ * d + y - z) / (d + x - y) - γ
        = ((1 + γ) * y - γ * x - z) / (d + x - y) := by
      field_simp
      ring
    rw [hdiff]
    have hnum : |(1 + γ) * y - γ * x - z| ≤ 2 * ε * (1 + γ) := by
      have h1 : |(1 + γ) * y| ≤ (1 + γ) * ε := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + γ by linarith)]
        exact mul_le_mul_of_nonneg_left hy (by linarith)
      have h2 : |γ * x| ≤ γ * ε := by
        rw [abs_mul, abs_of_nonneg hγ]
        exact mul_le_mul_of_nonneg_left hx hγ
      have hsplit : |(1 + γ) * y - γ * x - z| ≤ |(1 + γ) * y| + |γ * x| + |z| := by
        have h4 : |(1 + γ) * y - γ * x - z| ≤ |(1 + γ) * y - γ * x| + |z| := by
          have h5 := abs_add_le ((1 + γ) * y - γ * x) (-z)
          rw [abs_neg] at h5
          calc |(1 + γ) * y - γ * x - z| = |(1 + γ) * y - γ * x + -z| := by
                congr 1
            _ ≤ |(1 + γ) * y - γ * x| + |z| := h5
        have h6 : |(1 + γ) * y - γ * x| ≤ |(1 + γ) * y| + |γ * x| := by
          have h7 := abs_add_le ((1 + γ) * y) (-(γ * x))
          rw [abs_neg] at h7
          calc |(1 + γ) * y - γ * x| = |(1 + γ) * y + -(γ * x)| := by
                congr 1
            _ ≤ |(1 + γ) * y| + |γ * x| := h7
        linarith
      nlinarith [hsplit, h1, h2, hz]
    have hnumabs : |((1 + γ) * y - γ * x - z) / (d + x - y)|
        = |(1 + γ) * y - γ * x - z| / (d + x - y) := by
      rw [abs_div, abs_of_pos hD]
    rw [hnumabs]
    exact div_le_div₀ hN hnum hd2 hDle
  · have h1 : d + -ε - ε = d - 2 * ε := by ring
    have h2 : γ * d + ε - -ε = γ * d + 2 * ε := by ring
    rw [h1, h2]
    have hne : d - 2 * ε ≠ 0 := ne_of_gt hd2
    have hsharp : (γ * d + 2 * ε) / (d - 2 * ε) - γ
        = 2 * ε * (1 + γ) / (d - 2 * ε) := by
      field_simp
      ring
    rw [hsharp]
    exact abs_of_nonneg (div_nonneg hN (le_of_lt hd2))
