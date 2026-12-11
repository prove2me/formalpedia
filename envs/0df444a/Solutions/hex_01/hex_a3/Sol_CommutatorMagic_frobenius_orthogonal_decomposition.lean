-- Prove2me | solution 1 for CommutatorMagic.frobenius_orthogonal_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:42:44.795079+00:00
-- url     : https://prove2.me/submissions/619bb462-cbd6-401f-883c-837850046298

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (s j1x j2x j1y j2y : Int) :
    56 * (j1x * j1y) + 224 * (j2x * j2y)
      + 21 * ((s - j1x - 2 * j2x) * (s - j1y - 2 * j2y))
    = 12 * (s * s) + 28 * ((j1x - 2 * j2x) * (j1y - 2 * j2y))
      + (7 * j1x + 14 * j2x - 3 * s) * (7 * j1y + 14 * j2y - 3 * s) := by
  have h1 : (s - j1x - 2 * j2x) * (s - j1y - 2 * j2y)
      = s * s - s * j1y - 2 * (s * j2y) - j1x * s + j1x * j1y + 2 * (j1x * j2y)
        - 2 * (j2x * s) + 2 * (j2x * j1y) + 4 * (j2x * j2y) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have a1 : s * (2 * j2y) = 2 * (s * j2y) := by ac_rfl
    have a2 : j1x * (2 * j2y) = 2 * (j1x * j2y) := by ac_rfl
    have a3 : (2 * j2x) * s = 2 * (j2x * s) := by ac_rfl
    have a4 : (2 * j2x) * j1y = 2 * (j2x * j1y) := by ac_rfl
    have a5 : (2 * j2x) * (2 * j2y) = 4 * (j2x * j2y) := by ac_rfl
    rw [a1, a2, a3, a4, a5]; omega
  have h2 : (j1x - 2 * j2x) * (j1y - 2 * j2y)
      = j1x * j1y - 2 * (j1x * j2y) - 2 * (j2x * j1y) + 4 * (j2x * j2y) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have b1 : j1x * (2 * j2y) = 2 * (j1x * j2y) := by ac_rfl
    have b2 : (2 * j2x) * j1y = 2 * (j2x * j1y) := by ac_rfl
    have b3 : (2 * j2x) * (2 * j2y) = 4 * (j2x * j2y) := by ac_rfl
    rw [b1, b2, b3]; omega
  have h3 : (7 * j1x + 14 * j2x - 3 * s) * (7 * j1y + 14 * j2y - 3 * s)
      = 49 * (j1x * j1y) + 98 * (j1x * j2y) - 21 * (j1x * s)
        + 98 * (j2x * j1y) + 196 * (j2x * j2y) - 42 * (j2x * s)
        - 21 * (s * j1y) - 42 * (s * j2y) + 9 * (s * s) := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    have c1 : (7 * j1x) * (7 * j1y) = 49 * (j1x * j1y) := by ac_rfl
    have c2 : (7 * j1x) * (14 * j2y) = 98 * (j1x * j2y) := by ac_rfl
    have c3 : (7 * j1x) * (3 * s) = 21 * (j1x * s) := by ac_rfl
    have c4 : (14 * j2x) * (7 * j1y) = 98 * (j2x * j1y) := by ac_rfl
    have c5 : (14 * j2x) * (14 * j2y) = 196 * (j2x * j2y) := by ac_rfl
    have c6 : (14 * j2x) * (3 * s) = 42 * (j2x * s) := by ac_rfl
    have c7 : (3 * s) * (7 * j1y) = 21 * (s * j1y) := by ac_rfl
    have c8 : (3 * s) * (14 * j2y) = 42 * (s * j2y) := by ac_rfl
    have c9 : (3 * s) * (3 * s) = 9 * (s * s) := by ac_rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]; omega
  rw [h1, h2, h3]
  omega
