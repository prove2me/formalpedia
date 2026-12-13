-- Prove2me | solution 4 for DrgBannaiItoQuantumRicci.twisted_grassmann_separation_ring_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.553003+00:00
-- url     : https://prove2.me/submissions/6b1cf0af-7cd9-4c8d-ba29-3d54540c9b98

import Mathlib
theorem solution (x : Int) :
    (4 * (x * x - 17 * x) + 777 = 4 * (x * x - 8 * x - 21) + (861 - 36 * x)) ∧
    (4 * ((11 : Int) * 11 - 17 * 11) + 777 = 513) ∧
    (4 * ((5 : Int)  * 5  - 17 * 5)  + 777 = 537) ∧
    (4 * ((3 : Int)  * 3  - 17 * 3)  + 777 = 609) ∧
    (4 * ((-1 : Int) * (-1) - 17 * (-1)) + 777 = 849) ∧
    (4 * ((-3 : Int) * (-3) - 17 * (-3)) + 777 = 1017) ∧
    ((17 : Int) * 17 < 37 * 9) ∧
    ((37 : Int) * (465 * 465) < 7282 * 7282) ∧
    ((18248 : Int) * 18248 < 37 * (3000 * 3000) ∧ (37 : Int) * (3000 * 3000) < 18251 * 18251) ∧
    ((513 : Int) < 537) := by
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
