-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_trim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:10:59.726142+00:00
-- url     : https://prove2.me/submissions/6a32f70a-9da6-445c-985d-6aae365fbfca

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (p : List Int) (x : Int) :
    evalPoly (polyTrim p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyTrim, evalPoly]
    cases h : polyTrim cs with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih
      rw [← ih, Int.mul_zero, Int.add_zero]
      cases c with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ k => simp [isZeroInt, evalPoly]
      | negSucc k => simp [isZeroInt, evalPoly]
    | cons r rs =>
      rw [h] at ih
      simp only [evalPoly] at ih ⊢
      rw [ih]
