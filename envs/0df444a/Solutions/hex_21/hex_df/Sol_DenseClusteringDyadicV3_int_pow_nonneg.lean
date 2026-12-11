-- Prove2me | solution 1 for DenseClusteringDyadicV3.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:48:26.287698+00:00
-- url     : https://prove2.me/submissions/8ffabfa0-3e0e-4fb4-a846-5b1383af95d4

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; omega
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx
