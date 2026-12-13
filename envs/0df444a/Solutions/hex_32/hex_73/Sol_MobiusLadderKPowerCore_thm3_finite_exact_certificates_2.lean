-- Prove2me | solution 2 for MobiusLadderKPowerCore.thm3_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:25.880738+00:00
-- url     : https://prove2.me/submissions/c0e767ca-3d34-42f9-8bf9-7de072ab6294

import Mathlib
import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2
theorem solution :
    pellLucas 10 = 3363 ∧
    Nat.gcd 3363 219 = 3 ∧
    pellLucas 12 = 19601 ∧
    Nat.gcd 19601 311 = 1 ∧
    (2 ^ (2 * 9 - 3 - 1) * ((2 * 9 - 1) + 2 * 2 * (9 - 1 - 2 * 2)) * (9 / 3) ^ (3 - 1) : Nat)
      = 4866048 ∧
    (2 ^ (2 * 21 - 3 - 1) * ((2 * 21 - 1) + 2 * 2 * (21 - 1 - 2 * 5)) * (21 / 3) ^ (3 - 1) : Nat)
      = 1090990412660736 := by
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
