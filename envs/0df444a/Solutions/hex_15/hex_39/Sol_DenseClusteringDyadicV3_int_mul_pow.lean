-- Prove2me | solution 1 for DenseClusteringDyadicV3.int_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:49:15.900042+00:00
-- url     : https://prove2.me/submissions/74e2a4f1-bdcf-4fe6-9bc2-77393431324b

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (x y : Int) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => rw [Int.pow_zero, Int.pow_zero, Int.pow_zero]; omega
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    grind
