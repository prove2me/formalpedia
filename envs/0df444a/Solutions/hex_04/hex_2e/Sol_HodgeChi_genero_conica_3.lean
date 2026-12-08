-- Prove2me | solution 3 for HodgeChi.genero_conica
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:06.938055+00:00
-- url     : https://prove2.me/submissions/5b8a7d04-40eb-4309-9709-74c6c447c543

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution : pg 1 1 = 0 := by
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
