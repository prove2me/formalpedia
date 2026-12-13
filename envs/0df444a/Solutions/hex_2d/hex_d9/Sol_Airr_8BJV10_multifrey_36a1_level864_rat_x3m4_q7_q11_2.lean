-- Prove2me | solution 2 for Airr_8BJV10.multifrey_36a1_level864_rat_x3m4_q7_q11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.26372+00:00
-- url     : https://prove2.me/submissions/17bed614-bc24-4b25-b825-137677dd9df7

import Mathlib
import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10
theorem solution :
    (∀ x y : Fin 7, (x.val ^ 3 + y.val ^ 6) % 7 ≠ 0 →
      let B := (y.val * y.val) % 7
      let A := (y.val ^ 3) % 7
      let t1 := ellTrace 7 ((3 * x.val * B) % 7) ((7 + B ^ 3 % 7 - x.val ^ 3 % 7) % 7)
      let t2 := ellTrace 7 ((5 * x.val) % 7) ((2 * A) % 7)
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - (-3)).natAbs) = true ∧
      is23Smooth (Nat.gcd (t1 - (-4)).natAbs (t2 - 3).natAbs) = true) ∧
    (∀ x y : Fin 11, (x.val ^ 3 + y.val ^ 6) % 11 ≠ 0 →
      let B := (y.val * y.val) % 11
      let A := (y.val ^ 3) % 11
      let t1 := ellTrace 11 ((3 * x.val * B) % 11) ((11 + B ^ 3 % 11 - x.val ^ 3 % 11) % 11)
      let t2 := ellTrace 11 ((x.val) % 11) ((5 * A) % 11)
      is23Smooth (Nat.gcd t1.natAbs (t2 - (-2)).natAbs) = true ∧
      is23Smooth (Nat.gcd t1.natAbs (t2 - 2).natAbs) = true) := by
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
