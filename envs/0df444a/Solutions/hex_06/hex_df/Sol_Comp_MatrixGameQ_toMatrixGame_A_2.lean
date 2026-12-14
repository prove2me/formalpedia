-- Prove2me | solution 2 for Comp.MatrixGameQ.toMatrixGame_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:02.271971+00:00
-- url     : https://prove2.me/submissions/7d90e7f5-9b05-4d87-9f91-9896f2e7f587

import Mathlib
import Definitions.hex_1e.hex_75.Def_Comp_Basic
import Definitions.hex_45.hex_bc.Def_Comp_MatrixGameQ
set_option autoImplicit true
open Comp
open Csg
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [DecidableEq I] [DecidableEq J]
open Comp.MatrixGameQ
theorem solution (G : MatrixGameQ I J) (i : I) (j : J) :
    G.toMatrixGame.A i j = ((G.A i j : ℚ) : ℝ) := by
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
