-- Prove2me | solution 1 for FourCubes.Minimum.minimum_line_value_at_third_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:17:18.779319+00:00
-- url     : https://prove2.me/submissions/94fca561-ad3e-46fb-a8e9-d01f03e984e6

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



































theorem _root_.solution {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l : Fin 3, minimumLineCoefficients ω i j l * basePointCoordinate ω k l) ≠ 0 := by
  have hdet : (∑ l : Fin 3, minimumLineCoefficients ω i j l * basePointCoordinate ω k l) =
      eisensteinValue ω (minimumBaseDet i j k) := by
    simp only [Fin.sum_univ_succ, minimumLineCoefficients, basePointCoordinate,
      minimumBasePointValue, minimumBaseDet]
    cases minimumBasePoint i
    cases minimumBasePoint j
    cases minimumBasePoint k
    simp [eisensteinValue_mul ω hω, eisensteinValue_sub, eisensteinValue_add]
    ring
  intro hz
  rw [hdet] at hz
  have hE : minimumBaseDet i j k = (⟨0, 0⟩ : Eisenstein ℤ) :=
    hbasis (hz.trans (by simp [eisensteinValue]))
  simpa [hE] using minimumBaseDet_nonzero i j k hij hik hjk



end FourCubes.Minimum

end
