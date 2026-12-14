-- Prove2me | solution 1 for FourCubes.Minimum.eisenstein_roots_distinct
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:32:10.68901+00:00
-- url     : https://prove2.me/submissions/a5f9ab75-da9d-4f4c-8867-4d253e75a698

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































/-- Outside characteristic three the three Eisenstein linear coefficients
remain pairwise distinct. -/
theorem _root_.solution {S : Type*} [CommRing S] [IsDomain S] {ω : S}
    (hω : ω^2 + ω + 1 = 0) (hthree : (3 : S) ≠ 0) :
    (1 : S) ≠ ω ∧ (1 : S) ≠ ω^2 ∧ ω ≠ ω^2 := by
  have hone : (1 : S) ≠ ω := by
    intro h
    apply hthree
    rw [← h] at hω
    linear_combination hω
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  refine ⟨hone, ?_, ?_⟩
  · intro h
    apply hone
    linear_combination -hc - ω*h
  · intro h
    apply hone
    apply mul_left_cancel₀ hω0
    linear_combination h
































































end FourCubes.Minimum

end
