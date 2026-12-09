-- Prove2me | solution 1 for PolyMasterEqCore.applyPoly_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:02:17.872138+00:00
-- url     : https://prove2.me/submissions/c372d698-79ac-474d-bb60-3064996c9bfd

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem solution (c : Int) (p : List Int) (E : Nat → Int) (t : Nat) :
    applyPoly (polyScale c p) E t = c * applyPoly p E t := by
  induction p generalizing t with
  | nil => unfold polyScale applyPoly; exact (Int.mul_zero c).symm
  | cons a ps ih =>
    unfold polyScale applyPoly
    rw [ih (t + 1), Int.mul_add, Int.mul_assoc]
