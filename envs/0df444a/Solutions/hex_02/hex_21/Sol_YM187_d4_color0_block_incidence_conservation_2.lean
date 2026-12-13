-- Prove2me | solution 2 for YM187.d4_color0_block_incidence_conservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.734389+00:00
-- url     : https://prove2.me/submissions/b988b8b6-9ace-4345-9ada-cb1459a91cf9

import Mathlib
theorem solution :
    -- 1-link: 8 stars * (1 same + 14 diff) = 8 same + 112 diff
    (8 * 1 = 8) ∧ (8 * 14 = 112) ∧
    -- B_16: internal (4 same, 29 diff) + external (4 same, 47 raw diff + 9*(4 diff from (4,2))) = (8, 112)
    (4 + 4 = 8) ∧ (29 + 47 + 9 * 4 = 112) ∧
    -- W_v16: internal (4 same, 28 diff) + external (4 same, 28 raw diff + 28*(2 diff from (2,1))) = (8, 112)
    (28 + 28 + 28 * 2 = 112) ∧
    -- Strict internal-degree reduction of W_v16 vs B_16: 28 < 29
    (28 < 29) := by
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
