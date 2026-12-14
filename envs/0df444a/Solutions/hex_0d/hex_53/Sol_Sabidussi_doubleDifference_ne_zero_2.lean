-- Prove2me | solution 2 for Sabidussi.doubleDifference_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:11.032657+00:00
-- url     : https://prove2.me/submissions/bca661a4-39b4-4a84-a21d-eb1f2d004930

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
set_option autoImplicit true
open Sabidussi
open scoped BigOperators
set_option maxHeartbeats 120000
theorem solution (t : Color) (ht : t ≠ 0) (i : Fin 2) :
    doubleDifference t i ≠ 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
