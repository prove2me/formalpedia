-- Prove2me | solution 1 for Kyprianou.Ch05.densityInfinityNormaliserLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:40:02.433052+00:00
-- url     : https://prove2.me/submissions/27ba7f21-dfe1-4669-8692-25d6d82e86c0

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Filter Set
set_option autoImplicit false

/-- Convert a fixed-threshold dyadic lower bound into polynomial growth of the density normaliser. -/
theorem solution (u : Real → Real) (A q x : Real)
    (hA : 0 < A) (hq : 0 ≤ q) (hx : A ≤ x) (hu : 0 < u A)
    (hb : u A ≤ (2/(A/x))^q*u x) :
    u A/(2/A)^q*x^(1-q) ≤ x*u x := by
  have hx0 := hA.trans_le hx
  have hc : 0 < (2/A)^q := Real.rpow_pos_of_pos (by positivity) _
  have hxp : 0 < x^q := Real.rpow_pos_of_pos hx0 _
  rw [show 2/(A/x) = (2/A)*x by field_simp [hA.ne',hx0.ne'],
      Real.mul_rpow (by positivity : 0 ≤ 2/A) hx0.le] at hb
  rw [Real.rpow_sub hx0,Real.rpow_one]
  rw [show u A/(2/A)^q*(x/x^q) = u A*x/((2/A)^q*x^q) by
    field_simp [hc.ne',hxp.ne']]
  apply (div_le_iff₀ (mul_pos hc hxp)).2
  calc
    u A*x ≤ ((2/A)^q*x^q*u x)*x := mul_le_mul_of_nonneg_right hb hx0.le
    _ = x*u x*((2/A)^q*x^q) := by ring
