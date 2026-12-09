-- Prove2me | solution 1 for Airr_9AJRYP.ym225_d4_z4_dispersion_ratio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:20:19.802097+00:00
-- url     : https://prove2.me/submissions/bd43bbe4-1287-4ca4-b614-5fde04050ea4

import Theorems.hex_26.hex_a2.Thm_Airr_9AJRYP_mul_le_mul_left_z

open Airr_9AJRYP

theorem solution (u v q : Nat) (huv : u ≤ v) :
    (567 * 1502 * 1502 < 1280 * 1000000) ∧
    (64 * 1000000 < 27 * 1540 * 1540) ∧
    (q * u ≤ q * v) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · exact mul_le_mul_left_z q huv
