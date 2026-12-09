-- Prove2me | solution 1 for FrontierF133.pell_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:27:13.087002+00:00
-- url     : https://prove2.me/submissions/9b28b651-c7a1-4739-88a4-fb865d9bf474

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (a b : Int) :
    (2 * b + a) * (2 * b + a) - 2 * (2 * b + a) * b - b * b = -(b * b - 2 * b * a - a * a) := by
  have h1 : (2 * b + a) * (2 * b + a) - 2 * (2 * b + a) * b =
      (2 * b + a) * (2 * b + a) - (2 * b + a) * (2 * b) := by
    have ha : 2 * (2 * b + a) * b = (2 * b + a) * (2 * b) := by
      rw [Int.mul_comm 2 (2 * b + a), Int.mul_assoc (2 * b + a) 2 b]
    rw [ha]
  have h2 : (2 * b + a) * (2 * b + a) - (2 * b + a) * (2 * b) =
      (2 * b + a) * ((2 * b + a) - 2 * b) := (Int.mul_sub (2 * b + a) (2 * b + a) (2 * b)).symm
  have h3 : (2 * b + a) - 2 * b = a := by omega
  have h4 : (2 * b + a) * a = 2 * b * a + a * a := Int.add_mul (2 * b) a a
  have h5 : 2 * b * a = 2 * a * b := by
    rw [Int.mul_assoc 2 b a, Int.mul_comm b a, ← Int.mul_assoc 2 a b]
  rw [h1, h2, h3, h4]
  omega
