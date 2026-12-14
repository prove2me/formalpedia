-- Prove2me | Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
-- name    : FourCubesMinimum_FourCubes_MinimumArithmetic
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:16:44.071912+00:00
-- url     : https://prove2.me/theorems/034ff220-069f-5e49-bf1c-0f442240824f
-- title:
--   Eisenstein correction factors and pairwise gcds
-- statement:
--   For a monoid element ω, define the indexed powers ω^i for i=0,1,2. Define the finite set of integral Eisenstein correction factors and the gcd of a pair of Eisenstein integers, together with the polynomial-ring version of that gcd. These are the arithmetic comparison quantities in the minimum-parameter argument.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean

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

set_option autoImplicit false


/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum





















































/-- The two unselected roots, in cyclic order relative to the selected one. -/
def pairRoot {R : Type*} [Monoid R] (ω : R) (i : Fin 3) : R := ω^i.val















/-- The concrete list of possible correction factors for Section 5.1. -/
noncomputable def integralEisensteinCorrections : Finset Eisenstein.IntegerRing := by
  classical
  let unitCoeffs : Finset (ℤ × ℤ) :=
    ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] : List (ℤ × ℤ)).toFinset
  exact (Finset.univ ×ˢ unitCoeffs).image fun p : Fin 3 × (ℤ × ℤ) =>
    (1-QuadraticAlgebra.omega)^p.1.val * ⟨p.2.1, p.2.2⟩




/-- The numerical gcd used for comparison at an integer point. -/
noncomputable def integralPairGcd (a c : Eisenstein.IntegerRing) : Eisenstein.IntegerRing :=
  EuclideanDomain.gcd a c










noncomputable def polynomialPairGcd {σ : Type*}
    (a c : MvPolynomial σ Eisenstein.IntegerRing) : MvPolynomial σ Eisenstein.IntegerRing := by
  letI : GCDMonoid (MvPolynomial σ Eisenstein.IntegerRing) :=
    UniqueFactorizationMonoid.toGCDMonoid _
  exact gcd a c










end FourCubes.Minimum


