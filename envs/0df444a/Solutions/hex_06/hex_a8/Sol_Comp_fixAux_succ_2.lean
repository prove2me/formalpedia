-- Prove2me | solution 2 for Comp.fixAux_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:54.401343+00:00
-- url     : https://prove2.me/submissions/2300e6ff-1db7-45c0-bfb1-7f0dbcaa166d

import Definitions.hex_33.hex_e1.Def_Comp_Lattice
import Mathlib.Data.Fintype.Card
import Definitions.hex_6b.hex_ef.Def_Comp_FixLoop
set_option autoImplicit true
open Comp
variable {S : Type*} [DecidableEq S]
theorem solution (f : Finset S → Finset S) (n : ℕ) (x : Finset S) :
    fixAux f (n + 1) x = if f x = x then x else fixAux f n (f x) := by 
  rfl
