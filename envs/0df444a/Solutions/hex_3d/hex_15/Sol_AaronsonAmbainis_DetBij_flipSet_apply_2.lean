-- Prove2me | solution 2 for AaronsonAmbainis.DetBij.flipSet_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:07.709123+00:00
-- url     : https://prove2.me/submissions/0a2dc19a-d982-48fd-ae37-7b1318cd6c35

import Definitions.hex_c2.hex_f7.Def_AaronsonAmbainis_DetDefs
import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι]
theorem solution (x : Cube ι) (S : Finset ι) (i : ι) :
    flipSet x S i = if i ∈ S then !(x i) else x i := by 
  rfl
