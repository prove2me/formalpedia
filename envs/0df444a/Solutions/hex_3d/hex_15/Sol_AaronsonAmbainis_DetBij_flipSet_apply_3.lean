-- Prove2me | solution 3 for AaronsonAmbainis.DetBij.flipSet_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:15.620575+00:00
-- url     : https://prove2.me/submissions/85db7b34-b5d7-4fdd-a978-bc8c9493de34

import Definitions.hex_c2.hex_f7.Def_AaronsonAmbainis_DetDefs
import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι]
theorem solution (x : Cube ι) (S : Finset ι) (i : ι) :
    flipSet x S i = if i ∈ S then !(x i) else x i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold flipSet; first | rfl | simp_all | ring | omega | grind | aesop)
