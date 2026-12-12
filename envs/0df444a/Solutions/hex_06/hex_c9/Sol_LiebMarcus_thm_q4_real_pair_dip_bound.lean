-- Prove2me | solution 1 for LiebMarcus.thm_q4_real_pair_dip_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:45:37.105429+00:00
-- url     : https://prove2.me/submissions/13ce831f-5338-4bf6-afc5-d045afeaadf5

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (D t : Int) :
    6 * (D * D) ≤ 7 * ((D - t) * (D - t) + 6 * (t * t)) := by
  have hsq := int_sq_nonneg (7 * t - D)
  have s1 : (D - t) * (D - t) = D * D - 2 * (D * t) + t * t := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm t D]; omega
  have s2 : (7 * t - D) * (7 * t - D) = 49 * (t * t) - 14 * (D * t) + D * D := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have p1 : 7 * t * (7 * t) = 49 * (t * t) := by
      rw [Int.mul_assoc 7 t (7 * t), Int.mul_left_comm t 7 t, ← Int.mul_assoc 7 7]; rfl
    have p2 : 7 * t * D = 7 * (D * t) := by rw [Int.mul_assoc, Int.mul_comm t D]
    have p3 : D * (7 * t) = 7 * (D * t) := Int.mul_left_comm D 7 t
    omega
  omega
