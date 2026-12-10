-- Prove2me | solution 1 for YM228.le_of_add_le_add_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:21:53.729604+00:00
-- url     : https://prove2.me/submissions/e58ab59b-0e1b-40a2-9483-029753020250

import Theorems.hex_0d.hex_eb.Thm_YM228_succ_add_z
import Theorems.hex_13.hex_dc.Thm_YM228_zero_add_z

open YM228

theorem solution : ∀ {k a b : Nat}, k + a <= k + b -> a <= b
  | 0, _, _, h => by
    rw [zero_add_z, zero_add_z] at h
    exact h
  | k + 1, a, b, h => by
    rw [succ_add_z, succ_add_z] at h
    exact solution (Nat.le_of_succ_le_succ h)
