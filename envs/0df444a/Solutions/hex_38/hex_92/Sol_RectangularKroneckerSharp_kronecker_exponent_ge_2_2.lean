-- Prove2me | solution 2 for RectangularKroneckerSharp.kronecker_exponent_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:59:31.873302+00:00
-- url     : https://prove2.me/submissions/8feaa9f8-58ab-4a96-946c-a8af38b30c51

import Theorems.hex_23.hex_80.Thm_RectangularKroneckerSharp_sq_nonneg_int

open RectangularKroneckerSharp

theorem solution (m : Int) (hm : m ≥ 3) :
    m * (m * m) - 3 * (m * m) + 2 ≥ 2 := by
  have hsq : m * m ≥ 0 := sq_nonneg_int m
  have h1 : m * (m * m) ≥ 3 * (m * m) := Int.mul_le_mul_of_nonneg_right hm hsq
  omega
