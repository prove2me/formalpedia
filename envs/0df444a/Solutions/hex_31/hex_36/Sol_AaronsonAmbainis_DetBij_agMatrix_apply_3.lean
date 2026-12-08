-- Prove2me | solution 3 for AaronsonAmbainis.DetBij.agMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:05.473938+00:00
-- url     : https://prove2.me/submissions/1dd14645-52a5-467f-aa27-a7802f91557a

import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
import Definitions.hex_dd.hex_3c.Def_AaronsonAmbainis_DetBij_Identity
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution (g : Cube ι → Bool) (x z : Ones g) :
    agMatrix g x z = agMon x.1 z.1 := by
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
  | (try unfold agMatrix; try unfold agMon; first | rfl | simp_all | ring | omega | grind | aesop)
