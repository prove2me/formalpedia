-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_pos_of_strictPosBool
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:19:40.803125+00:00
-- url     : https://prove2.me/submissions/b79f32ba-2aa1-4e30-8a3e-be0508f26543

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_1f.hex_15.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_int_pos_of_intPosBool

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (p : List Int) (h : polyStrictPosBool p = true)
    (t : Nat) : 0 < evalPoly p (t : Int) := by
  induction p with
  | nil => simp [polyStrictPosBool] at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha : 0 < a := int_pos_of_intPosBool h
      simp only [evalPoly, Int.mul_zero, Int.add_zero]
      exact ha
    | cons b tail =>
      simp only [polyStrictPosBool, Bool.and_eq_true] at h
      have ha : 0 < a := int_pos_of_intPosBool h.1
      have hrest : 0 < evalPoly (b :: tail) (t : Int) := ih h.2
      have hmul : 0 ≤ (t : Int) * evalPoly (b :: tail) (t : Int) :=
        Int.mul_nonneg (by omega) (by omega)
      change 0 < a + (t : Int) * evalPoly (b :: tail) (t : Int)
      omega
