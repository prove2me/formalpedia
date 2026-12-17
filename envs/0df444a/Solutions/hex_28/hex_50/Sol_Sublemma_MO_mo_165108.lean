-- Prove2me | solution 1 for Sublemma.MO.mo_165108
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:40:17.024587+00:00
-- url     : https://prove2.me/submissions/826d8ca2-75e5-48fb-aabd-d7b1a458afcb

import Mathlib
import Definitions.hex_17.hex_1b.Def_Sublemma_Rem_mo_165108

set_option autoImplicit false

open Problem

namespace OMA.P165108

open Problem

lemma omega_rel :
    (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 2 + Complex.exp (2 * Real.pi * Complex.I / 3) + 1
      = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at h
  push_cast at h
  linear_combination h

lemma ident (w : ℂ) (hw : w ^ 2 + w + 1 = 0) (x y z : ℂ) :
    F (x ^ 3) (y ^ 3) (z ^ 3) =
      ∏ i : Fin 3, ∏ j : Fin 3, (x + w ^ (i : ℕ) * y + w ^ (j : ℕ) * z) := by
  simp only [Fin.prod_univ_three, F]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  linear_combination (- 3*x^8*y - 3*x^8*z - 3*x^7*y^2*w^2 - 8*x^7*y*z*w^2 - 8*x^7*y*z*w - 6*x^7*z^2*w - x^6*y^3*w^4 - 7*x^6*y^2*z*w^4 - 21*x^6*y^2*z*w^3 - 21*x^6*y*z^2*w^3 - 8*x^7*y*z - 3*x^7*z^2 - 28*x^6*y^2*z*w^2 - 28*x^6*y*z^2*w^2 - 21*x^6*y*z^2*w - 11*x^6*z^3*w - 6*x^7*y^2*w - 8*x^6*y^3*w^3 - 3*x^5*y^4*w^5 - 18*x^5*y^3*z*w^5 - 36*x^5*y^3*z*w^4 - 57*x^5*y^2*z^2*w^4 - 21*x^6*y^2*z*w - 56*x^5*y^3*z*w^3 - 74*x^5*y^2*z^2*w^3 - 7*x^6*y*z^2 - 57*x^5*y^2*z^2*w^2 - 36*x^5*y*z^3*w^2 - 3*x^7*z^2*w^2 - 7*x^6*y*z^2*w^4 - 8*x^6*z^3*w^3 - 2*x^5*y^3*z*w^6 - 5*x^5*y^2*z^2*w^6 - 27*x^5*y^2*z^2*w^5 - 18*x^5*y*z^3*w^5 - 9*x^6*z^3*w^2 - 36*x^5*y*z^3*w^4 - 56*x^5*y*z^3*w^3 - 18*x^5*z^4*w^3 - 3*x^7*y^2 - 9*x^6*y^3*w^2 - 9*x^5*y^4*w^4 - 3*x^4*y^5*w^6 - 20*x^4*y^4*z*w^6 - 50*x^4*y^4*z*w^5 - 94*x^4*y^3*z^2*w^5 - 7*x^6*y^2*z - 36*x^5*y^3*z*w^2 - 60*x^4*y^4*z*w^4 - 110*x^4*y^3*z^2*w^4 - 27*x^5*y^2*z^2*w - 94*x^4*y^3*z^2*w^3 - 94*x^4*y^2*z^3*w^3 - 5*x^4*y^4*z*w^7 - 14*x^4*y^3*z^2*w^7 - 46*x^4*y^3*z^2*w^6 - 46*x^4*y^2*z^3*w^6 - 94*x^4*y^2*z^3*w^5 - 110*x^4*y^2*z^3*w^4 - 60*x^4*y*z^4*w^4 + 2*x^6*z^3 - 9*x^5*z^4*w^2 - 18*x^5*y*z^3*w - 50*x^4*y*z^4*w^3 - 9*x^5*z^4*w^4 - 14*x^4*y^2*z^3*w^7 - 20*x^4*y*z^4*w^6 - 50*x^4*y*z^4*w^5 - 18*x^4*z^5*w^4 - 11*x^6*y^3*w - 18*x^5*y^4*w^3 - 9*x^4*y^5*w^5 - x^3*y^6*w^7 - 16*x^3*y^5*z*w^7 - 40*x^3*y^5*z*w^6 - 88*x^3*y^4*z^2*w^6 - 18*x^5*y^3*z*w - 50*x^4*y^4*z*w^3 - 48*x^3*y^5*z*w^5 - 110*x^3*y^4*z^2*w^5 - 46*x^4*y^3*z^2*w^2 - 88*x^3*y^4*z^2*w^4 - 99*x^3*y^3*z^3*w^4 - 4*x^3*y^5*z*w^8 - 15*x^3*y^4*z^2*w^8 - 50*x^3*y^4*z^2*w^7 - 65*x^3*y^3*z^3*w^7 - 120*x^3*y^3*z^3*w^6 - 143*x^3*y^3*z^3*w^5 - 110*x^3*y^2*z^4*w^5 - 46*x^4*y^2*z^3*w^2 - 88*x^3*y^2*z^4*w^4 - 23*x^3*y^3*z^3*w^8 - 50*x^3*y^2*z^4*w^7 - 88*x^3*y^2*z^4*w^6 - 48*x^3*y*z^5*w^5 - 9*x^4*z^5*w^3 - 86*x^3*y^3*z^3*w^3 - 40*x^3*y*z^5*w^4 - 40*x^3*y*z^5*w^6 - 11*x^3*z^6*w^4 + 2*x^6*y^3 - 9*x^5*y^4*w^2 - 18*x^4*y^5*w^4 - 8*x^3*y^6*w^6 - 20*x^4*y^4*z*w^2 - 40*x^3*y^5*z*w^4 - 50*x^3*y^4*z^2*w^3 - 3*x^5*y^4*w - 9*x^4*y^5*w^3 - 9*x^3*y^6*w^5 - 3*x^2*y^7*w^7 - 18*x^2*y^6*z*w^7 - 28*x^2*y^6*z*w^6 - 66*x^2*y^5*z^2*w^6 - 16*x^3*y^5*z*w^3 - 18*x^2*y^6*z*w^5 - 52*x^2*y^5*z^2*w^5 - 52*x^2*y^4*z^3*w^4 - 9*x^2*y^6*z*w^8 - 31*x^2*y^5*z^2*w^8 - 52*x^2*y^5*z^2*w^7 - 91*x^2*y^4*z^3*w^7 - 90*x^2*y^4*z^3*w^6 - 91*x^2*y^4*z^3*w^5 - 91*x^2*y^3*z^4*w^5 - 52*x^2*y^3*z^4*w^4 - 52*x^2*y^4*z^3*w^8 - 91*x^2*y^3*z^4*w^7 - 90*x^2*y^3*z^4*w^6 - 52*x^2*y^2*z^5*w^5 - 15*x^3*y^2*z^4*w^2 - x^4*y^3*z^2 + 17*x^3*y^3*z^3*w - 31*x^2*y^2*z^5*w^4 - 4*x^3*y*z^5*w^2 - 9*x^2*y^2*z^5*w^3 - 66*x^2*y^2*z^5*w^6 - 9*x^2*y*z^6*w^4 - x^6*z^3*w^4 - 2*x^5*y*z^3*w^6 - 3*x^5*z^4*w^5 - x^4*y^3*z^2*w^8 - x^4*y^2*z^3*w^8 - 5*x^4*y*z^4*w^7 - 9*x^4*z^5*w^5 - 2*x^3*y^4*z^2*w^9 - 4*x^3*y^3*z^3*w^9 - 15*x^3*y^2*z^4*w^8 - 3*x^4*z^5*w^6 - 2*x^3*y^2*z^4*w^9 - 4*x^3*y*z^5*w^8 - 16*x^3*y*z^5*w^7 - 8*x^3*z^6*w^6 - x^2*y^6*z*w^9 - 9*x^2*y^5*z^2*w^9 - x^2*y^5*z^2*w^10 - 4*x^2*y^4*z^3*w^10 - 18*x^2*y^4*z^3*w^9 - 18*x^2*y^3*z^4*w^9 - 52*x^2*y^3*z^4*w^8 - 52*x^2*y^2*z^5*w^7 - 4*x^2*y^3*z^4*w^10 - 9*x^2*y^2*z^5*w^9 - 31*x^2*y^2*z^5*w^8 - 18*x^2*y*z^6*w^7 - 9*x^3*z^6*w^5 - 28*x^2*y*z^6*w^6 - 18*x^2*y*z^6*w^5 - 9*x^2*y*z^6*w^8 - 6*x^2*z^7*w^6 - 3*x^4*y^5*w^2 - 11*x^3*y^6*w^4 - 6*x^2*y^7*w^6 - 9*x^2*y^6*z*w^4 - 2*x^3*y^4*z^2*w - 9*x^2*y^5*z^2*w^3 + 2*x^3*y^6*w^3 - 3*x^2*y^7*w^5 - 3*x*y^8*w^7 - 8*x*y^7*z*w^7 - 6*x*y^7*z*w^6 - 21*x*y^6*z^2*w^6 - 9*x*y^6*z^2*w^5 - 8*x*y^5*z^3*w^4 - 6*x*y^7*z*w^8 - 21*x*y^6*z^2*w^8 - 18*x*y^6*z^2*w^7 - 38*x*y^5*z^3*w^7 - 34*x*y^5*z^3*w^6 - 30*x*y^4*z^4*w^5 - 4*x^2*y^4*z^3*w^2 - 34*x*y^5*z^3*w^8 - 50*x*y^4*z^4*w^7 - 38*x*y^4*z^4*w^6 - 22*x*y^3*z^5*w^5 - 21*x^3*y^3*z^3 - 4*x^2*y^3*z^4*w^2 - x*y^5*z^3*w^3 - 34*x*y^3*z^5*w^6 - 3*x*y^2*z^6*w^4 - 2*x*y^7*z*w^9 - 9*x*y^6*z^2*w^9 - 3*x*y^6*z^2*w^10 - 8*x*y^5*z^3*w^10 - 22*x*y^5*z^3*w^9 - 30*x*y^4*z^4*w^9 - 38*x*y^4*z^4*w^8 - 38*x*y^3*z^5*w^7 - 10*x*y^4*z^4*w^10 - 22*x*y^3*z^5*w^9 - 34*x*y^3*z^5*w^8 - 18*x*y^2*z^6*w^7 - 21*x*y^2*z^6*w^6 - 21*x*y^2*z^6*w^8 - 6*x*y*z^7*w^6 + 2*x^3*z^6*w^3 - 3*x^2*z^7*w^5 - 2*x*y*z^7*w^5 - x^3*z^6*w^7 - x^2*y^2*z^5*w^10 - x^2*y*z^6*w^9 - 3*x^2*z^7*w^7 - x*y^5*z^3*w^11 - 2*x*y^4*z^4*w^11 - 8*x*y^3*z^5*w^10 - x*y^3*z^5*w^11 - 3*x*y^2*z^6*w^10 - 9*x*y^2*z^6*w^9 - 6*x*y*z^7*w^8 - 8*x*y*z^7*w^7 - 2*x*y*z^7*w^9 - 3*x*z^8*w^7 - 3*x^3*y^6*w - y^9*w^7 - 3*y^6*z^3*w^4 - y^8*z*w^8 - 4*y^7*z^2*w^8 - 7*y^6*z^3*w^7 - 2*y^6*z^3*w^6 - 7*y^6*z^3*w^8 - 9*y^5*z^4*w^7 - 5*y^5*z^4*w^6 - 3*y^4*z^5*w^5 + 3*y^6*z^3*w^3 - 5*y^4*z^5*w^6 - 3*y^3*z^6*w^4 - y^8*z*w^9 - 2*y^7*z^2*w^9 - 2*y^7*z^2*w^10 - 5*y^6*z^3*w^10 - 4*y^6*z^3*w^9 - 9*y^5*z^4*w^9 - 8*y^5*z^4*w^8 - 9*y^4*z^5*w^7 - 5*y^5*z^4*w^10 - 9*y^4*z^5*w^9 - 8*y^4*z^5*w^8 - 7*y^3*z^6*w^7 - 2*y^3*z^6*w^6 - 7*y^3*z^6*w^8 - y^6*z^3*w^11 - 3*y^5*z^4*w^11 - 5*y^4*z^5*w^10 - 3*y^4*z^5*w^11 - 5*y^3*z^6*w^10 - 4*y^3*z^6*w^9 - 4*y^2*z^7*w^8 - 2*y^2*z^7*w^9 + 3*y^3*z^6*w^3 - 3*x^3*z^6*w - y^3*z^6*w^11 - 2*y^2*z^7*w^10 - y*z^8*w^8 - y*z^8*w^9 - z^9*w^7 - 3*x^5*z^4*w - 20*x^4*y*z^4*w^2 - 50*x^3*y^2*z^4*w^3 - 3*x^4*z^5*w^2 - 16*x^3*y*z^5*w^3 - 31*x^2*y^5*z^2*w^4 - 2*x*y^7*z*w^5 - 22*x*y^5*z^3*w^5 - 9*x*y^2*z^6*w^5 + 3*x^3*y^6 + y^9*w^6 - 3*y^6*z^3*w - 2*y^7*z^2*w^7 - 2*y^2*z^7*w^7 - 3*y^3*z^6*w + 3*x^3*z^6 + z^9*w^6 - y^9*w^4 + 3*y^6*z^3 + 3*y^3*z^6 - y^8*z*w^7 - 2*y^7*z^2*w^6 - 2*y^2*z^7*w^6 - y*z^8*w^7 - z^9*w^4 - 5*x^5*y^2*z^2 - 14*x^4*y^3*z^2*w - 14*x^4*y^2*z^3*w - 15*x^3*y^4*z^2*w^2 - 23*x^3*y^3*z^3*w^2 - x^2*y^6*z*w^3 - 18*x^2*y^4*z^3*w^3 - 18*x^2*y^3*z^4*w^3 - x^2*y*z^6*w^3 - 3*x*y^6*z^2*w^4 - 10*x*y^4*z^4*w^4 - 8*x*y^3*z^5*w^4 + y^9*w^3 - 3*y^5*z^4*w^5 + z^9*w^3 - 2*x^5*y^3*z - 5*x^4*y^4*z*w - 4*x^3*y^5*z*w^2 - 2*x^5*y*z^3 - 5*x^4*y*z^4*w - y^9*w - y^6*z^3*w^5 - y^3*z^6*w^5 - z^9*w + y^9 + z^9 - x^4*y^2*z^3 - 2*x^3*y^2*z^4*w - x^2*y^5*z^2*w^2 - x^2*y^2*z^5*w^2 - 2*x*y^4*z^4*w^3 - x*y^3*z^5*w^3) * hw

end OMA.P165108

theorem solution : ∀ x y z : ℂ,
    F (x ^ 3) (y ^ 3) (z ^ 3) =
      ∏ i : Fin 3, ∏ j : Fin 3,
        (x + Complex.exp (2 * Real.pi * Complex.I / 3) ^ (i : ℕ) * y +
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ (j : ℕ) * z) := by
  intro x y z
  exact OMA.P165108.ident _ OMA.P165108.omega_rel x y z
