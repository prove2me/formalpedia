-- Prove2me | solution 1 for FourCubes.Minimum.minimum_linear_form_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:17:39.437338+00:00
-- url     : https://prove2.me/submissions/3ff09382-2fb9-4cf8-a481-462de9f4d0a0

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection

set_option autoImplicit false


section

namespace FourCubes.Minimum

variable {K A V : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]










/-- Check all the triples needed by the line-coordinate argument. -/
private theorem minimumBaseDet_nonzero :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (minimumBaseDet i j k).re ≠ 0 ∨ (minimumBaseDet i j k).im ≠ 0 := by
  decide








end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial














/-- Over the coefficient field the three vanishing values give a homogeneous
three-by-three system. The nonzero determinant forces the form to be zero. -/
private theorem linear_form_zero_of_three_values {K : Type*} [Field K]
    (a b c d e f g h l x y z : K)
    (hdet : a * (e*l-f*h) - b * (d*l-f*g) + c * (d*h-e*g) ≠ 0)
    (h₁ : a*x+b*y+c*z = 0)
    (h₂ : d*x+e*y+f*z = 0)
    (h₃ : g*x+h*y+l*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet⟩
  · linear_combination (e*l-f*h)*h₁ + (c*h-b*l)*h₂ + (b*f-c*e)*h₃
  · linear_combination (f*g-d*l)*h₁ + (a*l-c*g)*h₂ + (c*d-a*f)*h₃
  · linear_combination (d*h-e*g)*h₁ + (b*g-a*h)*h₂ + (a*e-b*d)*h₃




private theorem eisensteinValue_mul {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (a b : Eisenstein ℤ) :
    eisensteinValue ω (a*b) = eisensteinValue ω a * eisensteinValue ω b := by
  simp only [eisensteinValue, Eisenstein.mul_re, Eisenstein.mul_im, Int.cast_sub,
    Int.cast_add, Int.cast_mul]
  linear_combination -(a.im : K) * (b.im : K) * hω

private theorem eisensteinValue_sub {K : Type*} [Field K] (ω : K) (a b : Eisenstein ℤ) :
    eisensteinValue ω (a-b) = eisensteinValue ω a - eisensteinValue ω b := by
  simp only [eisensteinValue, Eisenstein.sub_re, Eisenstein.sub_im, Int.cast_sub]
  ring

private theorem eisensteinValue_add {K : Type*} [Field K] (ω : K) (a b : Eisenstein ℤ) :
    eisensteinValue ω (a+b) = eisensteinValue ω a + eisensteinValue ω b := by
  simp only [eisensteinValue, Eisenstein.add_re, Eisenstein.add_im, Int.cast_add]
  ring





/-- The computed Eisenstein determinant remains nonzero in a coefficient
field equipped with the independent basis 1, ω. -/
theorem _root_.solution {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (zCoeff : Fin 3 → K) (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : minimumBaseLinearValue ω zCoeff i = 0) (hj : minimumBaseLinearValue ω zCoeff j = 0)
    (hk : minimumBaseLinearValue ω zCoeff k = 0) : zCoeff = 0 := by
  let u := minimumBasePointValue ω i
  let v := minimumBasePointValue ω j
  let w := minimumBasePointValue ω k
  have hdet : eisensteinValue ω (minimumBaseDet i j k) ≠ 0 := by
    intro hz
    have hE : minimumBaseDet i j k = (⟨0, 0⟩ : Eisenstein ℤ) :=
      hbasis (hz.trans (by simp [eisensteinValue]))
    simpa [hE] using minimumBaseDet_nonzero i j k hij hik hjk
  have heq : eisensteinValue ω (minimumBaseDet i j k) =
      u.a * (v.b*w.c-v.c*w.b) - u.b * (v.a*w.c-v.c*w.a) + u.c * (v.a*w.b-v.b*w.a) := by
    dsimp [u, v, w, minimumBaseDet, minimumBasePointValue]
    cases minimumBasePoint i
    cases minimumBasePoint j
    cases minimumBasePoint k
    simp only [eisensteinValue_mul ω hω, eisensteinValue_sub, eisensteinValue_add]
  rw [heq] at hdet
  obtain ⟨h₀, h₁, h₂⟩ := linear_form_zero_of_three_values
    u.a u.b u.c v.a v.b v.c w.a w.b w.c (zCoeff 0) (zCoeff 1) (zCoeff 2) hdet hi hj hk
  funext l
  fin_cases l <;> assumption

































end FourCubes.Minimum

end
