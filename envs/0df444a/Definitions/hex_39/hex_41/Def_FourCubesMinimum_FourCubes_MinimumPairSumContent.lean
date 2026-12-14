-- Prove2me | Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
-- name    : FourCubesMinimum_FourCubes_MinimumPairSumContent
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:31:17.57461+00:00
-- url     : https://prove2.me/theorems/39418867-9371-5221-a0f9-471e5d7c5f60
-- title:
--   Gcd of rational polynomials for pair-sum content
-- statement:
--   For multivariate polynomials a and s over Q, defines rationalPairSumGcd(a,s) using the gcd structure supplied by unique factorization in the polynomial ring. Its associate class is the relevant invariant.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPairSumContent.lean

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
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
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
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


namespace FourCubes.Minimum

variable {R : Type*} [CommRing R] [GCDMonoid R]





variable [IsDomain R]





noncomputable def rationalPairSumGcd {σ : Type*} (a s : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  letI : GCDMonoid (MvPolynomial σ ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  gcd a s







end FourCubes.Minimum


