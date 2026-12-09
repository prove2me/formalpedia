-- Prove2me | solution 1 for Airr_9TJVTH.le_add_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:18:43.515701+00:00
-- url     : https://prove2.me/submissions/2f705b9c-c3d7-4371-9c8a-467ad29668d2

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_8e.hex_25.Thm_Airr_9TJVTH_add_comm_z
import Theorems.hex_4c.hex_13.Thm_Airr_9TJVTH_le_add_right_z

open Airr_9TJVTH

theorem solution (a b : Nat) : a ≤ b + a :=
  add_comm_z a b ▸ le_add_right_z a b
