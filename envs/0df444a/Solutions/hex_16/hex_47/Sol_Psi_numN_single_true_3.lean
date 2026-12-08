-- Prove2me | solution 3 for Psi.numN_single_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:18.155295+00:00
-- url     : https://prove2.me/submissions/3e91ba3a-7d4c-4e07-8caa-f74491584b76

import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
set_option autoImplicit true
open Psi
theorem solution : numN [true] = 1 := by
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
  | (try unfold numN; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
