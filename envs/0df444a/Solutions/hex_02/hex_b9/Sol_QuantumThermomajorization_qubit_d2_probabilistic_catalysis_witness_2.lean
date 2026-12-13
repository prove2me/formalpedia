-- Prove2me | solution 2 for QuantumThermomajorization.qubit_d2_probabilistic_catalysis_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:05.406681+00:00
-- url     : https://prove2.me/submissions/590285fc-bc26-4b7a-9182-099a93930a63

import Mathlib
theorem solution :
    -- Single-copy P_0 = (5/6) / (9/10) = 25/27:
    (5 * 10 * 27 = 6 * 9 * 25) ∧
    -- Tensor p x c (300ths, g x u_2 in 6ths = [1, 1, 2, 2]):
    --   sorted slopes: 140/1 > 60/1 > 70/2 > 30/2; cumsum y = [0, 140, 200, 270, 300]
    (140 + 60 + 70 + 30 = 300) ∧
    -- Tensor q x c (300ths, g x u_2 in 6ths = [2, 2, 1, 1]):
    --   sorted slopes: 189/2 > 81/2 > 21/1 > 9/1; cumsum y = [0, 189, 270, 291, 300]
    (189 + 81 + 21 + 9 = 300) ∧
    -- Verify 97 * L_p(x) >= 95 * L_q(x) at all 4 interior positive breakpoints x in {1, 2, 4, 5}
    -- (and endpoint x = 6 where L_p(6) = L_q(6) = 300):
    -- x = 1: L_p(1) = 140, L_q(1) = 189/2 => 97*280 >= 95*189
    (95 * 189 ≤ 97 * 280) ∧
    -- x = 2: L_p(2) = 200, L_q(2) = 189 => 97*200 >= 95*189
    (95 * 189 ≤ 97 * 200) ∧
    -- x = 4: L_p(4) = 270, L_q(4) = 270 => 97*270 >= 95*270
    (95 * 270 ≤ 97 * 270) ∧
    -- x = 5: L_p(5) = 285, L_q(5) = 291 => EXACT attainment 97*285 = 95*291
    (97 * 285 = 95 * 291) ∧
    -- Strict catalytic boost P_c - P_0 = 95/97 - 25/27 = 140/2619 > 0:
    (95 * 27 - 25 * 97 = 140) ∧
    (25 * 97 < 95 * 27) ∧
    (27 * 97 = 2619) := by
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
