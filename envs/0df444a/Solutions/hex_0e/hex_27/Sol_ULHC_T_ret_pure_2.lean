-- Prove2me | solution 2 for ULHC.T.ret_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:08.939151+00:00
-- url     : https://prove2.me/submissions/583c79c3-6c8c-4440-86dd-a530fc0f2525

import Mathlib
import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
set_option autoImplicit true
open ULHC ULHC.T
open Finset
variable {α β : Type}
theorem solution (a : α) : (pure a : TimeM α).ret = a := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold TimeM; try unfold ret; first | rfl | ring | abel | norm_num | simp_all | grind)
