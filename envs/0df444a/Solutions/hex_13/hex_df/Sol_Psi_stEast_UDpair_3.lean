-- Prove2me | solution 3 for Psi.stEast_UDpair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:54:59.377491+00:00
-- url     : https://prove2.me/submissions/6b4172f8-1c10-4bb9-8ab7-c7304be48087

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution (x : Bool) : stEast [true, false] x = true := by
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
  | (try unfold stEast; try unfold true; try unfold false; first | rfl | ring | abel | norm_num | simp_all | grind)
