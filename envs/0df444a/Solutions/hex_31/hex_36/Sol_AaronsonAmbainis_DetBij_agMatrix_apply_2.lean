-- Prove2me | solution 2 for AaronsonAmbainis.DetBij.agMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:46.092402+00:00
-- url     : https://prove2.me/submissions/cda25e4f-c079-4ca4-ba85-abdfef10db89

import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
import Definitions.hex_dd.hex_3c.Def_AaronsonAmbainis_DetBij_Identity
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution (g : Cube ι → Bool) (x z : Ones g) :
    agMatrix g x z = agMon x.1 z.1 := by 
  rfl
