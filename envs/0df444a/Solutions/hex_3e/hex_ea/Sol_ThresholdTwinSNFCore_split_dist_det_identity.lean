-- Prove2me | solution 1 for ThresholdTwinSNFCore.split_dist_det_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:42:07.092396+00:00
-- url     : https://prove2.me/submissions/a261a6b8-ee75-46ea-aad7-9821a075135f

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (a b : Int) :
    2 * (a - 1) * (b - 1) - a * b = (a - 2) * (b - 2) - 2 := by
  have h0 : 2 * (a - 1) = 2 * a - 2 := by omega
  have h1 : (2 * a - 2) * (b - 1) = 2 * (a * b) - 2 * a - 2 * b + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc]
    omega
  have h2 : (a - 2) * (b - 2) = a * b - 2 * a - 2 * b + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h0, h1, h2]
  omega
