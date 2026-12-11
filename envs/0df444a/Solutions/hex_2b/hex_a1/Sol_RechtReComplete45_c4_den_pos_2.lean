-- Prove2me | solution 2 for RechtReComplete45.c4_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:28:25.841941+00:00
-- url     : https://prove2.me/submissions/1b008285-76d1-42c1-b825-69fb9080409e

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (n : Int) (hn : n ≥ 4) : c4Den n > 0 := by
  unfold c4Den
  have h1 : n - 1 > 0 := by omega
  have h2 : n - 2 > 0 := by omega
  have h14 : (n - 1) * (n - 1) * (n - 1) * (n - 1) > 0 :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos h1 h1) h1) h1
  have h22 : (n - 2) * (n - 2) > 0 := Int.mul_pos h2 h2
  have h108 : (108 : Int) > 0 := by decide
  have step1 : 108 * ((n - 1) * (n - 1) * (n - 1) * (n - 1)) * ((n - 2) * (n - 2)) > 0 :=
    Int.mul_pos (Int.mul_pos h108 h14) h22
  have eqv : 108 * (n - 1) * (n - 1) * (n - 1) * (n - 1) * (n - 2) * (n - 2) =
      108 * ((n - 1) * (n - 1) * (n - 1) * (n - 1)) * ((n - 2) * (n - 2)) := by grind
  omega
