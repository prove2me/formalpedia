-- Prove2me | solution 1 for MarkovScattering.ChebyshevChamber.normalizedAngleDensity_eq_sine_quotient
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:36:49.333891+00:00
-- url     : https://prove2.me/submissions/431a8aa7-d3c8-420b-b866-c992348f740a

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Definitions.hex_cb.hex_c5.Def_MarkovScattering_ChebyshevChamberResidue

open Filter Topology Polynomial Polynomial.Chebyshev Real MarkovScattering.ChebyshevChamber

theorem solution (d : ℤ) (hd : d ≠ 1)
    (P : ℝ → ℝ → ℝ) (θ : ℝ) (hsin : sin ((d : ℝ) * θ) ≠ 0) :
    normalizedAngleDensity d P θ =
      (P (cos (((d - 1 : ℤ) : ℝ) * θ)) (cos ((d : ℝ) * θ)) *
        sin (((d - 1 : ℤ) : ℝ) * θ) * sin ((d : ℝ) * θ)) /
      sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ) := by
  let m : ℝ := ((d - 1 : ℤ) : ℝ)
  let y : ℝ := (d : ℝ) * θ
  let D : ℝ := ((T ℝ (d - 1)).derivative).eval (cos y)
  have hm : m ≠ 0 := by
    dsimp [m]
    exact_mod_cast (sub_ne_zero.mpr hd)
  have hD : D * sin y = m * sin ((m * (d : ℝ)) * θ) := by
    dsimp [D]
    rw [T_derivative_eq_U, eval_mul, eval_intCast, mul_assoc, U_real_cos]
    have harg : (((d - 1 - 1 : ℤ) : ℝ) + 1) * y = (m * (d : ℝ)) * θ := by
      dsimp [m, y]
      push_cast
      ring
    rw [harg]
  by_cases hz : sin ((m * (d : ℝ)) * θ) = 0
  · have hDz : D = 0 := by
      rw [hz, mul_zero] at hD
      exact (mul_eq_zero.mp hD).resolve_right hsin
    unfold normalizedAngleDensity
    change _ * (-m * sin (m * θ) / -D) = _ / sin ((m * (d : ℝ)) * θ)
    rw [hz, hDz]
    simp
  · have hDz : D ≠ 0 := by
      intro h
      rw [h, zero_mul] at hD
      exact (mul_ne_zero hm hz) hD.symm
    have ratio :
        (-m * sin (m * θ)) / -D = (sin (m * θ) * sin y) / sin ((m * (d : ℝ)) * θ) := by
      apply (div_eq_div_iff (neg_ne_zero.mpr hDz) hz).2
      calc
        _ = -(sin (m * θ) * (m * sin ((m * (d : ℝ)) * θ))) := by ring
        _ = _ := by rw [← hD]; ring
    unfold normalizedAngleDensity
    change _ * ((-m * sin (m * θ)) / -D) = _ / sin ((m * (d : ℝ)) * θ)
    rw [ratio, ← mul_div_assoc, ← mul_assoc]
