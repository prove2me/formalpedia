-- Prove2me | solution 3 for QuantumCoherenceGeometry.correlated_coherence_8x2_multi_index_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:05.427231+00:00
-- url     : https://prove2.me/submissions/d2743796-bf37-433a-a143-ca8a649e5354

import Mathlib
theorem solution :
    let p00 := (8 : Int); let p01 := (4 : Int)
    let p10 := (7 : Int); let p11 := (1 : Int)
    let p20 := (6 : Int); let p21 := (2 : Int)
    let p30 := (3 : Int); let p31 := (1 : Int)
    -- Exact marginals (in 64ths):
    (p00 + p01 = 12) ∧ (p10 + p11 = 8) ∧ (p20 + p21 = 8) ∧ (p30 + p31 = 4) ∧
    (2 * (p00 + p10 + p20 + p30) = 48) ∧ (2 * (p01 + p11 + p21 + p31) = 16) ∧
    -- Exact entrywise Int.natAbs L^1 sum = 8 = 64/8:
    8 * (2 * ((Int.natAbs (p00 - 9) : Int) + (Int.natAbs (p01 - 3) : Int) +
              (Int.natAbs (p10 - 6) : Int) + (Int.natAbs (p11 - 2) : Int) +
              (Int.natAbs (p20 - 6) : Int) + (Int.natAbs (p21 - 2) : Int) +
              (Int.natAbs (p30 - 3) : Int) + (Int.natAbs (p31 - 1) : Int))) = 64 ∧
    -- ALL 16 sorted prefix sums of 3*P^(8x2) (in 192nds: [24,24,21,21,18,18,12,12,9,9,6,6,3,3,3,3])
    -- <= sorted prefix sums of 192*(p_H^(8) x c_H) = [24 x 6, 8 x 6, 0 x 4]:
    (3 * p00 ≤ 24) ∧
    (2 * (3 * p00) ≤ 48) ∧
    (2 * (3 * p00) + 3 * p10 ≤ 72) ∧
    (2 * (3 * p00 + 3 * p10) ≤ 96) ∧
    (2 * (3 * p00 + 3 * p10) + 3 * p20 ≤ 120) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20) ≤ 144) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20) + 3 * p01 ≤ 152) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01) ≤ 160) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01) + 3 * p30 ≤ 168) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30) ≤ 176) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30) + 3 * p21 ≤ 184) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21) ≤ 192) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21) + 3 * p11 ≤ 192) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21 + 3 * p11) ≤ 192) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21 + 3 * p11) + 3 * p31 ≤ 192) ∧
    (2 * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21 + 3 * p11 + 3 * p31) = 192) := by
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
