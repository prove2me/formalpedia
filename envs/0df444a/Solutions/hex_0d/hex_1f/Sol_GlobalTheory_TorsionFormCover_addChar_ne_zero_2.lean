-- Prove2me | solution 2 for GlobalTheory.TorsionFormCover.addChar_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T13:47:43.741157+00:00
-- url     : https://prove2.me/submissions/2465174e-d6cd-4367-9309-404578ff7fe4

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.AddChar

open Set

set_option autoImplicit false

theorem solution {A : Type} [AddCommGroup A] (χ : AddChar A ℂ) (a : A) : χ a ≠ 0 := by
  intro ha
  have hz : χ (0 : A) = 1 := by
    first | exact χ.map_zero_eq_one | exact?
  have hadd : χ (a + -a) = χ a * χ (-a) := by
    first | exact χ.map_add_eq_mul a (-a) | exact?
  rw [add_neg_cancel, hz, ha, zero_mul] at hadd
  exact one_ne_zero hadd
