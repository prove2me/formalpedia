-- Prove2me | solution 3 for NDLEnergy.cert_phase_transition_and_finite_n_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:17.326234+00:00
-- url     : https://prove2.me/submissions/1b940523-1e6b-48c6-b867-a89bade1c06d

import Mathlib
import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution :
    (1 + 1) ^ 2 < 8 * 1 ∧
    (2 + 1) ^ 2 < 8 * 2 ∧
    (3 + 1) ^ 2 < 8 * 3 ∧
    (4 + 1) ^ 2 < 8 * 4 ∧
    (5 + 1) ^ 2 < 8 * 5 ∧
    (6 + 1) ^ 2 > 8 * 6 ∧
    -- P_3: transmissions (3, 2, 3), E2 = 2*(1/6 + 1/6 + 4/9) = 14/9 < 2
    14 < 2 * 9 ∧
    -- C_4: transmission 4, E2 = 4*(1+1+4)/16 = 3/2 <= 9/8 + 2*4/9 = 145/72
    3 * 72 ≤ 2 * 145 ∧
    -- C_5: transmission 6, E2 = 5*(1+1+4+4)/36 = 25/18 <= 9/8 + 2*5/16 = 7/4
    25 * 4 ≤ 18 * 7 ∧
    -- P_5: E2 = 5206/3675 < 2
    5206 < 2 * 3675 := by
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
