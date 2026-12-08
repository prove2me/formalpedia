-- Prove2me | solution 3 for TreeStack.F_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:07.981433+00:00
-- url     : https://prove2.me/submissions/f7f8eb43-48b8-4586-aa27-4d7de030c8a7

import Mathlib
import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
import Definitions.hex_de.hex_50.Def_TreeStack_Transfer
set_option autoImplicit false
open TreeStack
theorem solution : F 2 = 1 := by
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
