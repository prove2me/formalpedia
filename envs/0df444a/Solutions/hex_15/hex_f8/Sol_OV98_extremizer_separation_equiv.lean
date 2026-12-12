-- Prove2me | solution 1 for OV98.extremizer_separation_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:59:49.975373+00:00
-- url     : https://prove2.me/submissions/fc0dc2d9-ce9b-4d3d-9f4d-fcc0d4e7740b

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (n I den : Int)
    (h1 : (4 * n - 3) * I > 2 * n * den) :
    (2 * n - 3) * I > 2 * n * (den - I) := by
  have hmul : 2 * n * (den - I) = 2 * n * den - 2 * n * I := Int.mul_sub (2 * n) den I
  have hmul2 : (4 * n - 3) * I = (2 * n - 3) * I + 2 * n * I := by
    rw [Int.sub_mul, Int.sub_mul]
    have h4 : 4 * n * I = 2 * n * I + 2 * n * I := by
      have h42 : (4 : Int) * n = 2 * n + 2 * n := by omega
      rw [h42, Int.add_mul]
    omega
  omega
