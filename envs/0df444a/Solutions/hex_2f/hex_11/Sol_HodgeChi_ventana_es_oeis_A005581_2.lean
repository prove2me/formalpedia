-- Prove2me | solution 2 for HodgeChi.ventana_es_oeis_A005581
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:29:18.265554+00:00
-- url     : https://prove2.me/submissions/21423099-6e91-4d50-8b5d-ab86ce91b267

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution (d : Int) :
    (d - 1) * (d - 2) * (d - 3) - 6 * (d - 3) = (d - 4) * (d - 3) * (d + 1) := by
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
