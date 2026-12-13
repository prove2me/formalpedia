-- Prove2me | solution 2 for PEnergyVectorChromaticSharp.lemma21_sharp_counterexample_certs_p_gt_3_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:26.408164+00:00
-- url     : https://prove2.me/submissions/c536897b-4d4e-4dc9-aa42-6278d78a49ea

import Mathlib
import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp
theorem solution :
    (12817 ^ 5 * 5147 ^ 3 ≤ 2452 ^ 3 * 20000 ^ 5 ∧
     49 ^ 8 * 5000 ^ 5 ≤ 1597 ^ 5 * 100 ^ 8 ∧
     1 ^ 8 * 20000 ^ 5 ≤ 39 ^ 5 * 50 ^ 8 ∧
     2 * (1597 * 4) + 39 < 12817) ∧
    (1753 ^ 4 * 53665 ^ 3 ≤ 13268 ^ 3 * 5000 ^ 4 ∧
     199 ^ 7 * 50000 ^ 4 ≤ 4381 ^ 4 * 800 ^ 7 ∧
     1 ^ 7 * 10000 ^ 4 ≤ 1 ^ 4 * 200 ^ 7 ∧
     4 * 4381 + 5 < 1753 * 10) := by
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
