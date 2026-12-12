-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.fejer_beta22_bullen_bernstein_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:22:51.348268+00:00
-- url     : https://prove2.me/submissions/dc8cd340-12e2-4bcd-8af0-09465f2dff3b

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_09.hex_32.Thm_QuadraturePeanoGrussEuler_pow_nonneg_int
import Theorems.hex_95.hex_59.Thm_QuadraturePeanoGrussEuler_prod_nonneg_pow

open QuadraturePeanoGrussEuler

theorem solution (x y p q : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ q) :
    4 * y * (x + y) ^ 3 - 4 * y ^ 3 * (x + y) + y ^ 4
      = 4 * x ^ 3 * y + 12 * x ^ 2 * y ^ 2 + 8 * x * y ^ 3 + y ^ 4 ∧
    0 ≤ 4 * x ^ 3 * y + 12 * x ^ 2 * y ^ 2 + 8 * x * y ^ 3 + y ^ 4 ∧
    0 ≤ p ^ 3 * (2 * q - p) := by
  refine ⟨by grind, ?_, Int.mul_nonneg (pow_nonneg_int p hp0 3) (by omega)⟩
  have t1 : 0 ≤ 4 * (x ^ 3 * y) := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nonneg_int x hx 3) hy)
  have t2 : 0 ≤ 12 * (x ^ 2 * y ^ 2) := Int.mul_nonneg (by omega) (prod_nonneg_pow x y hx hy 2 2)
  have t3 : 0 ≤ 8 * (x * y ^ 3) := Int.mul_nonneg (by omega) (Int.mul_nonneg hx (pow_nonneg_int y hy 3))
  have t4 : 0 ≤ y ^ 4 := pow_nonneg_int y hy 4
  grind
