-- Prove2me | solution 2 for DistanceLaplacianBrouwerCore.cert_path_and_crossover_constants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:26.265416+00:00
-- url     : https://prove2.me/submissions/63b74add-9ccc-42e4-bbce-19d75c9bc15b

import Mathlib
import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore
theorem solution :
    (27 * 100000 * 100000 > (500000 + 6 * 3269) * (500000 + 6 * 3269)) ∧
    (27 * 100000 * 100000 < (500000 + 6 * 3270) * (500000 + 6 * 3270)) ∧
    (2 * 100000 * 100000 > 141420 * 141420) ∧
    (2 * 100000 * 100000 < 141422 * 141422) ∧
    (29 * 29 * (4 * 30 * 30 * 30) ≥ 3 * (6 * 30 * 30 + 3 * 30) * (6 * 30 * 30 + 3 * 30)) ∧
    (7 * 31 > 216) := by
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
