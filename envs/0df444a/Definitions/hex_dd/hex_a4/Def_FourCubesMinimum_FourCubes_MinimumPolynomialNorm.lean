-- Prove2me | Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
-- name    : FourCubesMinimum_FourCubes_MinimumPolynomialNorm
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:33:06.090598+00:00
-- url     : https://prove2.me/theorems/dda497e2-82d2-517d-90a1-1011445b5380
-- title:
--   Eisenstein conjugation and linear forms over rational polynomials
-- statement:
--   Defines coefficient extension from rational multivariate polynomials to the rational Eisenstein algebra, the coefficientwise conjugation ring automorphism, and the Eisenstein linear form x+ωy for rational polynomials x and y.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPolynomialNorm.lean

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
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

set_option autoImplicit false



namespace FourCubes.Minimum




open MvPolynomial

 abbrev p2m_FourCubes_MinimumPolynomialNorm_K := MinimumRationalEisenstein

 noncomputable def eisensteinConjugation (σ : Type*) :
    MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K ≃+* MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K :=
  mapEquiv σ (starRingAut (R := p2m_FourCubes_MinimumPolynomialNorm_K))



 noncomputable abbrev extendRationalCoefficients {σ : Type*} :
    MvPolynomial σ ℚ →+* MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K :=
  map (algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K)













 noncomputable def eisensteinLinearForm {σ : Type*} (x y : MvPolynomial σ ℚ) :
    MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K :=
  extendRationalCoefficients x + C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumPolynomialNorm_K)*extendRationalCoefficients y










end FourCubes.Minimum


