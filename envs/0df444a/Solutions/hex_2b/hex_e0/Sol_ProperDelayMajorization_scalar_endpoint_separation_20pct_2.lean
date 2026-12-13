-- Prove2me | solution 2 for ProperDelayMajorization.scalar_endpoint_separation_20pct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:22.757928+00:00
-- url     : https://prove2.me/submissions/14c75b0e-fdbd-4eba-aa48-444a6f740aa9

import Mathlib
import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2
theorem solution :
    let twoBeta : List Int := [20, 16, 4]
    let twoBetaTilde : List Int := [20, 10, 10]
    prefixSum 1 twoBeta = prefixSum 1 twoBetaTilde ∧
    prefixSum 3 twoBeta = prefixSum 3 twoBetaTilde ∧
    prefixSum 2 twoBeta = 36 ∧
    prefixSum 2 twoBetaTilde = 30 ∧
    5 * prefixSum 2 twoBeta = 6 * prefixSum 2 twoBetaTilde := by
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
