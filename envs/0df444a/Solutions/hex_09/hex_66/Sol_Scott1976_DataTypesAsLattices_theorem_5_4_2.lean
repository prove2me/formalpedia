-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:41:15.879671+00:00
-- url     : https://prove2.me/submissions/a41c0492-2eb5-48f1-92b5-1ab8d2841788

import Mathlib.Algebra.Ring.Parity
import Definitions.hex_c1.hex_c3.Def_Scott1976_DataTypesAsLattices_Retracts
import Definitions.hex_a3.hex_89.Def_Scott1976_DataTypesAsLattices_Closures
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution {a b : Pomega} (_ha : IsClosure a) (_hb : IsClosure b) :
    boxTensor a b = graph (fun u =>
      squarePair (funOf a (squareFst u)) (funOf b (squareSnd u))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
