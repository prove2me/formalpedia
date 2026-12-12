-- Prove2me | solution 1 for RleRelaxationV3.rayleigh_int_bound_and_unique
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:59:55.839917+00:00
-- url     : https://prove2.me/submissions/53ea8e2d-4e2b-4199-becc-9a869a02b053

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (x1 x2 x3 D num den : Int)
    (hsum : 34 * (x1 + x2 + x3) = 25 * D)
    (hnum : num = 25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1))
    (hden : den = 25 * (D * D)) :
    225 * den ≤ 1156 * num ∧
    (225 * den = 1156 * num → 102 * x1 = 25 * D ∧ 102 * x2 = 25 * D ∧ 102 * x3 = 25 * D) := by
  have h2 : (25 * D) * (25 * D) = (34 * (x1 + x2 + x3)) * (34 * (x1 + x2 + x3)) := by rw [hsum]
  have key : 3 * (1156 * num - 225 * den) =
      27744 * ((x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1)) := by
    subst hnum hden; grind
  have sq : ∀ t : Int, 0 ≤ t * t := fun t => by
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have a := sq (x1 - x2)
  have b := sq (x2 - x3)
  have c := sq (x3 - x1)
  refine ⟨by omega, fun h => ?_⟩
  have a0 : (x1 - x2) * (x1 - x2) = 0 := by omega
  have b0 : (x2 - x3) * (x2 - x3) = 0 := by omega
  have a1 := Int.mul_eq_zero.mp a0
  have b1 := Int.mul_eq_zero.mp b0
  have e1 : x1 = x2 := by omega
  have e2 : x2 = x3 := by omega
  subst e1; subst e2
  omega
