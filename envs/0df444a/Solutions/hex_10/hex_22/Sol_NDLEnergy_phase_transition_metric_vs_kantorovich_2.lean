-- Prove2me | solution 2 for NDLEnergy.phase_transition_metric_vs_kantorovich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:04:01.515722+00:00
-- url     : https://prove2.me/submissions/ac173856-7ca5-446b-b9f0-a1034227ed69

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (D : Int) :
    (D + 1) * (D + 1) - 8 * D = (D - 3) * (D - 3) - 8 ∧
      (6 ≤ D → 8 * D < (D + 1) * (D + 1)) := by
  have hid : (D + 1) * (D + 1) - 8 * D = (D - 3) * (D - 3) - 8 := by
    have e1 : (D + 1) * (D + 1) = D * D + 2 * D + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
    have e2 : (D - 3) * (D - 3) = D * D - 6 * D + 9 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    omega
  constructor
  · exact hid
  · intro h6
    have hge : 3 ≤ D - 3 := by omega
    have hsq : 9 ≤ (D - 3) * (D - 3) := by
      have h1 : 3 * 3 ≤ (D - 3) * 3 := Int.mul_le_mul_of_nonneg_right hge (by decide)
      have h2 : (D - 3) * 3 ≤ (D - 3) * (D - 3) := Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
    omega
