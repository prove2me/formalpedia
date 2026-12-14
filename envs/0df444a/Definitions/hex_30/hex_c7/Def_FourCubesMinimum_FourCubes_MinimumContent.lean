-- Prove2me | Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
-- name    : FourCubesMinimum_FourCubes_MinimumContent
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:52:29.489782+00:00
-- url     : https://prove2.me/theorems/30c78a62-33b3-5225-b986-d39c00f7fe25
-- title:
--   Pair sums and inert-prime certificates
-- statement:
--   For a quadruple v, define its three pair sums involving its first coordinate, their complementary pair sums, and the total sum. The certificate records integral polynomial factors and nonzero scalar multipliers expressing the three normalized pair factors as scalar multiples of Eisenstein norms and the product of the gcd factors as a scalar multiple of the total sum.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumContent.lean

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm

set_option autoImplicit false



namespace FourCubes.Minimum

open MvPolynomial





/-- The three pair sums that use the first coordinate. -/
def minimumLeftPairSum {R : Type*} [Add R] (v : Quadruple R) (j : Fin 3) : R :=
  v.x + (![v.y,v.z,v.w] : Fin 3 → R) j

/-- Their complementary pair sums, in the same order. -/
def minimumRightPairSum {R : Type*} [Add R] (v : Quadruple R) (j : Fin 3) : R :=
  (![v.z+v.w,v.y+v.w,v.y+v.z] : Fin 3 → R) j

def minimumTotalSum {R : Type*} [Add R] (v : Quadruple R) : R := v.x+v.y+v.z+v.w





 structure MinimumInertCertificate {σ : Type*} (v : Quadruple (MvPolynomial σ ℤ)) where
  (g u a b : Fin 3 → MvPolynomial σ ℤ)
  (pairScale normDen normNum : Fin 3 → ℤ)
  (prodDen prodNum : ℤ)
  pairScale_ne : ∀ j, pairScale j ≠ 0
  normDen_ne : ∀ j, normDen j ≠ 0
  normNum_ne : ∀ j, normNum j ≠ 0
  prodNum_ne : prodNum ≠ 0
  pair_eq : ∀ j, g j*u j = C (pairScale j)*minimumLeftPairSum v j
  norm_eq : ∀ j, C (normDen j)*u j = C (normNum j)*((a j)^2-a j*b j+(b j)^2)
  prod_eq : C prodDen*(∏ j, g j) = C prodNum*minimumTotalSum v























end FourCubes.Minimum


