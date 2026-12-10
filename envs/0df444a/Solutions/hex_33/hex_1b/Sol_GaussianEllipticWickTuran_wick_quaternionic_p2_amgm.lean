-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_quaternionic_p2_amgm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:03:14.712587+00:00
-- url     : https://prove2.me/submissions/a44dfd00-0c95-49c7-9d5d-600a6f82df98

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D
import Theorems.hex_96.hex_3c.Thm_GaussianEllipticWickTuran_am_gm_int
import Theorems.hex_84.hex_f5.Thm_GaussianEllipticWickTuran_int_mul4
import Theorems.hex_e1.hex_11.Thm_GaussianEllipticWickTuran_int_pow2_eq

open GaussianEllipticWickTuran

theorem solution (r zn zd : Int) :
    12 * r * (zn * zd) ^ 2 ≤ (3 * r * zd * zd + zn * zn) ^ 2 := by
  rw [int_pow2_eq (zn * zd), int_pow2_eq (3 * r * zd * zd + zn * zn)]
  have h1 := am_gm_int (3 * r * zd * zd) (zn * zn)
  have h2 : 4 * ((3 * r * zd * zd) * (zn * zn)) = 12 * r * ((zn * zd) * (zn * zd)) := by
    have a : (3 * r * zd * zd) * (zn * zn) = (3 * r) * ((zd * zd) * (zn * zn)) := by
      rw [Int.mul_assoc (3 * r) zd zd, Int.mul_assoc (3 * r) (zd * zd) (zn * zn)]
    have b : (zd * zd) * (zn * zn) = (zn * zd) * (zn * zd) := by
      rw [int_mul4 zd zd zn zn, Int.mul_comm zd zn]
    rw [a, b, ← Int.mul_assoc 4 (3 * r), ← Int.mul_assoc 4 3 r]; rfl
  omega
