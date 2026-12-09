-- Prove2me | solution 2 for YM202.mul_le_mul_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:21:58.09776+00:00
-- url     : https://prove2.me/submissions/94064797-e173-48bf-b169-3979597a72aa

import Theorems.hex_8c.hex_57.Thm_YM202_le_add_right_z
import Theorems.hex_2a.hex_f0.Thm_YM202_le_trans_z

open YM202

theorem solution (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact le_trans_z ih (le_add_right_z _ c)
