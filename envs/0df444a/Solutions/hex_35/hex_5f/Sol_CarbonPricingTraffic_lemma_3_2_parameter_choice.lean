-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_3_2_parameter_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:31:03.98572+00:00
-- url     : https://prove2.me/submissions/385ff5ac-3891-438c-ba06-e81045a05833

import Mathlib

theorem solution (A γ cxy cyy cxx : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ)
    (hper : ∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / A → 1 ≤ a₂ → γ ^ 2 / 4 ≤ a₁ * a₂ →
      cxy ≤ (1 + A * (a₂ - 1)) * cyy + A * a₁ * cxx) :
    cxy ≤ (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1) * cyy +
      (if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) * cxx := by
  have hA0 : 0 < A := by linarith
  split_ifs with h
  · have h1 : γ ^ 2 / 4 ≤ 1 / A := by
      have : 2 / A ≤ 4 / A := div_le_div_of_nonneg_right (by norm_num) hA0.le
      have e : γ ^ 2 / 4 ≤ (4 / A) / 4 := by linarith
      calc γ ^ 2 / 4 ≤ (4 / A) / 4 := e
        _ = 1 / A := by field_simp
    have := hper (γ ^ 2 / 4) 1 (by positivity) h1 le_rfl (by rw [mul_one])
    have e : (1 + A * (1 - 1)) * cyy + A * (γ ^ 2 / 4) * cxx = 1 * cyy + γ ^ 2 * A / 4 * cxx := by
      ring
    linarith
  · push Not at h
    have hγA : 2 < γ ^ 2 * A := by
      rw [div_lt_iff₀ hA0] at h; exact h
    have h1 : 1 / (2 * A) ≤ 1 / A := by
      apply one_div_le_one_div_of_le hA0; linarith
    have h2 : 1 ≤ γ ^ 2 * A / 2 := by linarith
    have h3 : γ ^ 2 / 4 ≤ 1 / (2 * A) * (γ ^ 2 * A / 2) := by
      apply le_of_eq; field_simp; ring
    have := hper (1 / (2 * A)) (γ ^ 2 * A / 2) (by positivity) h1 h2 h3
    have e : (1 + A * (γ ^ 2 * A / 2 - 1)) * cyy + A * (1 / (2 * A)) * cxx
        = (γ ^ 2 * A ^ 2 / 2 - A + 1) * cyy + 1 / 2 * cxx := by
      field_simp; ring
    linarith
