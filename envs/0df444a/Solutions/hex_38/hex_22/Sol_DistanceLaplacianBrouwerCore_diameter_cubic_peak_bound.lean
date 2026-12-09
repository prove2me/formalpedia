-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.diameter_cubic_peak_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:03:14.471556+00:00
-- url     : https://prove2.me/submissions/8fa0fafb-ab8f-46e8-ba31-bcdd3f42400d

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD
import Theorems.hex_36.hex_a5.Thm_DistanceLaplacianBrouwerCore_am_gm_three_nat

open DistanceLaplacianBrouwerCore

theorem solution (D r : Nat) (hD : 2 ≤ D) (hr : r ≤ 3 * D - 5) :
    2 * r * (r + 1) * (3 * D - 5 - r) ≤ (2 * D - 3) * (2 * D - 3) * (2 * D - 3) := by
  have hsum : r + (r + 1) + 2 * (3 * D - 5 - r) = 3 * (2 * D - 3) := by omega
  have ham := am_gm_three_nat r (r + 1) (2 * (3 * D - 5 - r))
  rw [hsum] at ham
  let t := 2 * D - 3
  have hl : 27 * r * (r + 1) * (2 * (3 * D - 5 - r)) = 27 * (2 * r * (r + 1) * (3 * D - 5 - r)) := by
    calc 27 * r * (r + 1) * (2 * (3 * D - 5 - r))
        = 27 * ((r * (r + 1)) * (2 * (3 * D - 5 - r))) := by simp only [Nat.mul_assoc]
      _ = 27 * (2 * ((r * (r + 1)) * (3 * D - 5 - r))) := by rw [Nat.mul_left_comm (r * (r + 1)) 2]
      _ = 27 * (2 * r * (r + 1) * (3 * D - 5 - r)) := by simp only [Nat.mul_assoc]
  have hrhs : (3 * t) * (3 * t) * (3 * t) = 27 * (t * t * t) := by
    calc (3 * t) * (3 * t) * (3 * t)
        = (3 * (t * (3 * t))) * (3 * t) := by rw [Nat.mul_assoc 3 t (3 * t)]
      _ = (3 * (3 * (t * t))) * (3 * t) := by rw [Nat.mul_left_comm t 3 t]
      _ = (9 * (t * t)) * (3 * t) := by rw [← Nat.mul_assoc 3 3]
      _ = 9 * ((t * t) * (3 * t)) := Nat.mul_assoc 9 _ _
      _ = 9 * (3 * ((t * t) * t)) := by rw [Nat.mul_left_comm (t * t) 3 t]
      _ = 27 * (t * t * t) := by rw [← Nat.mul_assoc 9 3]
  change 27 * r * (r + 1) * (2 * (3 * D - 5 - r)) ≤ (3 * t) * (3 * t) * (3 * t) at ham
  rw [hl, hrhs] at ham
  exact Nat.le_of_mul_le_mul_left ham (by decide : 0 < 27)
