-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:03:23.867783+00:00
-- url     : https://prove2.me/submissions/539bae71-3d21-44f0-a809-aa8f469786e0

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Int.mul_nonneg hneg hneg
