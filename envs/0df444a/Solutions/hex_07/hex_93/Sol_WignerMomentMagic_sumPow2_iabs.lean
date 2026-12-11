-- Prove2me | solution 1 for WignerMomentMagic.sumPow2_iabs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:55:09.447625+00:00
-- url     : https://prove2.me/submissions/661fa6b6-14ac-417b-87dc-e143463fbfd2

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (xs : List Int) : sumPow 2 (xs.map iabs) = sumPow 2 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumPow, ipowInt, Int.mul_one, iabs]; rw [ih]
    cases Int.decLt x 0 with
    | isTrue hx => simp only [hx, ↓reduceIte, Int.neg_mul_neg]
    | isFalse hx => simp only [hx, ↓reduceIte]
