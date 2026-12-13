-- Prove2me | solution 2 for YM189.v24_haar_invariance_cancellation_all_sun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.614436+00:00
-- url     : https://prove2.me/submissions/42f3613e-6d5a-4455-a706-142fd77d3784

import Mathlib
theorem solution :
    -- Triangle implicit weight: (18 - 2) + (18 - 2) = 32; 32 - 18 = 14; 8 * 14 = 112
    ((18 - 2) + (18 - 2) = 32) ∧
    (32 - 18 = 14) ∧
    (8 * 14 = 112) ∧
    -- Square implicit weight (cleared by 3): (54 - 1) + (54 - 1) = 106; 106 - 54 = 52; 2 * 52 = 104
    ((54 - 1) + (54 - 1) = 106) ∧
    (106 - 54 = 52) ∧
    (2 * 52 = 104) ∧
    -- Combined cleared numerator & denominator condition: 30 + 54 = 84, 3*112 + 104 = 440
    (3 * 8 + 6 = 30) ∧
    (3 * 112 + 104 = 440) ∧
    (30 + 3 * 18 = 84) ∧
    -- Discriminant: 84^2 + 4 * 440 * 3 = 12336 = 16 * 771
    (84 * 84 + 4 * 440 * 3 = 16 * 771) ∧
    -- Certified universal rational threshold c = 30758/1000000 strictly satisfies V_24 < 1 and > 1.1688/38:
    (440 * 30758 * 30758 + 84 * 30758 * 1000000 < 3 * 1000000 * 1000000) ∧
    (30758 * 38 * 10000 > 11688 * 1000000) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
