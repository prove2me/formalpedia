-- Prove2me | solution 1 for FourCubes.Minimum.reduced_pair_residue_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:35:44.221898+00:00
-- url     : https://prove2.me/submissions/8499004a-ff75-4731-bf51-822849c93f6e

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic

set_option autoImplicit false


section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum
















/-- At a prime where the three coefficients remain distinct, a selected
factor and the product of the two complementary factors cannot both
vanish unless both coordinates vanish in the residue domain. -/
private theorem pair_zero_of_distinct_factor_roots {R : Type*} [CommRing R] [IsDomain R]
    {x y η η' η'' : R} (hne' : η ≠ η') (hne'' : η ≠ η'')
    (hselected : x + η*y = 0) (hother : (x + η'*y)*(x + η''*y) = 0) :
    x = 0 ∧ y = 0 := by
  have recover (θ : R) (hθ : η ≠ θ) (hz : x + θ*y = 0) : x = 0 ∧ y = 0 := by
    have hm : (η-θ)*y = 0 := by linear_combination hselected - hz
    have hy := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hθ)
    exact ⟨by simpa [hy] using hselected, hy⟩
  rcases mul_eq_zero.mp hother with h | h
  · exact recover η' hne' h
  · exact recover η'' hne'' h







/-- If a common divisor of the reduced pair values maps to zero in a
residue domain where the linear roots remain distinct, every coordinate
of the original quadruple maps to zero. -/
theorem _root_.solution {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain S] (reduce : R →+* S)
    {p g a c x y z w η η₁ η₂ θ θ₁ θ₂ : R}
    (hp : reduce p = 0) (ha : p ∣ a) (hc : p ∣ c)
    (hleft : x + η*y = g*a) (hright : z + θ*w = g*c)
    (hleftRest : c ∣ (x+η₁*y)*(x+η₂*y))
    (hrightRest : a ∣ (z+θ₁*w)*(z+θ₂*w))
    (hη₁ : reduce η ≠ reduce η₁) (hη₂ : reduce η ≠ reduce η₂)
    (hθ₁ : reduce θ ≠ reduce θ₁) (hθ₂ : reduce θ ≠ reduce θ₂) :
    reduce x = 0 ∧ reduce y = 0 ∧ reduce z = 0 ∧ reduce w = 0 := by
  have zero_of_dvd {r v : R} (hr : reduce r = 0) (h : r ∣ v) : reduce v = 0 := by
    obtain ⟨q, rfl⟩ := h
    rw [map_mul, hr, zero_mul]
  have hA := zero_of_dvd hp ha
  have hC := zero_of_dvd hp hc
  have leftSelected := congrArg reduce hleft
  have rightSelected := congrArg reduce hright
  simp only [map_add, map_mul, hA, hC, mul_zero] at leftSelected rightSelected
  have leftRest := zero_of_dvd hC hleftRest
  have rightRest := zero_of_dvd hA hrightRest
  simp only [map_add, map_mul] at leftRest rightRest
  obtain ⟨hx, hy⟩ := pair_zero_of_distinct_factor_roots hη₁ hη₂ leftSelected leftRest
  obtain ⟨hz, hw⟩ := pair_zero_of_distinct_factor_roots hθ₁ hθ₂ rightSelected rightRest
  exact ⟨hx, hy, hz, hw⟩







































































end FourCubes.Minimum

end
