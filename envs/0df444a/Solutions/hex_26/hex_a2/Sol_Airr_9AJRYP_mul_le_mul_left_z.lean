-- Prove2me | solution 1 for Airr_9AJRYP.mul_le_mul_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:36:37.33806+00:00
-- url     : https://prove2.me/submissions/efd07e89-0b54-4a49-8808-c203ccb48e71

import Theorems.hex_7a.hex_3f.Thm_Airr_9AJRYP_le_add_right_z
import Theorems.hex_ce.hex_8d.Thm_Airr_9AJRYP_le_trans_z

open Airr_9AJRYP

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih => exact le_trans_z ih (le_add_right_z (c * m) c)
