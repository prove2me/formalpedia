-- Prove2me | solution 1 for GlobalTheory.ThKWeil.mul_le_max_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:49:12.93639+00:00
-- url     : https://prove2.me/submissions/1f288879-e820-468a-a5de-891af7a47076

import Mathlib
theorem solution {C H₁ H P : ℝ} (h0 : 0 ≤ H₁) (h1 : H₁ ≤ H) (hP : 0 ≤ P) : C * H₁ * P ≤ max C 0 * H * P := by
  have hc : C ≤ max C 0 := le_max_left _ _
  have hm : 0 ≤ max C 0 := le_max_right _ _
  have h2 : C * H₁ ≤ max C 0 * H₁ := mul_le_mul_of_nonneg_right hc h0
  have h3 : max C 0 * H₁ ≤ max C 0 * H := mul_le_mul_of_nonneg_left h1 hm
  exact mul_le_mul_of_nonneg_right (h2.trans h3) hP
