-- Prove2me | solution 1 for FourCubes.Minimum.reduced_pair_sum_rational_norm
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:01:42.029385+00:00
-- url     : https://prove2.me/submissions/1f95576a-f6c9-42e8-b78b-0d24668f4bde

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
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Theorems.hex_9b.hex_ff.Thm_FourCubes_Minimum_reduced_pair_sum_polynomial_norm

set_option autoImplicit false


section


namespace FourCubes.Minimum




open MvPolynomial









private theorem extend_rational_coefficients_injective {σ : Type*} :
    Function.Injective (extendRationalCoefficients (σ := σ)) :=
  map_injective _ (algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K).injective

private theorem eisenstein_conjugation_extends_rational {σ : Type*} (p : MvPolynomial σ ℚ) :
    eisensteinConjugation σ (extendRationalCoefficients p) = extendRationalCoefficients p := by
  apply MvPolynomial.ext
  intro m
  simp only [eisensteinConjugation,mapEquiv_apply,extendRationalCoefficients,coeff_map]
  change star (algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K _) = algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K _
  apply QuadraticAlgebra.ext <;> simp













private theorem eisenstein_linear_form_norm {σ : Type*} (x y : MvPolynomial σ ℚ) :
    eisensteinLinearForm x y * eisensteinConjugation σ (eisensteinLinearForm x y) =
      extendRationalCoefficients (x^2-x*y+y^2) := by
  let ω : p2m_FourCubes_MinimumPolynomialNorm_K := QuadraticAlgebra.omega
  have hsum : C ω + C (star ω) = (-1 : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K) := by
    rw [← C_add]
    have hw : ω + star ω = -1 := by
      apply QuadraticAlgebra.ext <;> norm_num [ω,QuadraticAlgebra.omega,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [hw,map_neg,map_one]
  have hmul : C ω * C (star ω) = (1 : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K) := by
    rw [← C_mul]
    have hw : ω * star ω = 1 := by
      apply QuadraticAlgebra.ext <;> norm_num [ω,QuadraticAlgebra.omega,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [hw,map_one]
  have hC : eisensteinConjugation σ (C ω) = C (star ω) := by simp [eisensteinConjugation]
  change (extendRationalCoefficients x + C ω*extendRationalCoefficients y) *
      eisensteinConjugation σ (extendRationalCoefficients x + C ω*extendRationalCoefficients y) = _
  rw [map_add,map_mul,hC,eisenstein_conjugation_extends_rational,eisenstein_conjugation_extends_rational,
    map_add,map_sub,map_pow,map_mul,map_pow]
  linear_combination (extendRationalCoefficients x * extendRationalCoefficients y)*hsum +
    (extendRationalCoefficients y)^2*hmul




/-- The norm identity in rational coefficient coordinates, ready for
clearing denominators and reducing at an inert prime. -/
theorem _root_.solution {σ : Type*} {x y z w g a c : MvPolynomial σ ℚ}
    (hg : g ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hac : IsRelPrime a c)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c)) :
    ∃ k : ℚ, k ≠ 0 ∧ ∃ A B : MvPolynomial σ ℚ, a = C k * (A^2-A*B+B^2) := by
  obtain ⟨k,hk,R,hR⟩ := reduced_pair_sum_polynomial_norm hg ha hc hac hcube hleft hright
  let A := coordinatePolynomial false R
  let B := coordinatePolynomial true R
  have hcoord : eisensteinLinearForm A B = R := by
    classical
    simp only [A,B,eisensteinLinearForm,extendRationalCoefficients,coordinatePolynomial,map_sum,
      map_monomial,Finset.mul_sum,C_mul_monomial,← Finset.sum_add_distrib,← map_add]
    conv_rhs => rw [R.as_sum]
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    have h := QuadraticAlgebra.mk_eq_add_smul_omega (a := (-1 : ℚ)) (b := (-1 : ℚ))
      (R.coeff m).re (R.coeff m).im
    change algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K (R.coeff m).re +
      QuadraticAlgebra.omega * algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K (R.coeff m).im = R.coeff m
    rw [mul_comm QuadraticAlgebra.omega]
    simpa only [Algebra.smul_def] using h.symm
  refine ⟨k,hk,A,B,extend_rational_coefficients_injective ?_⟩
  rw [map_mul,map_C,← eisenstein_linear_form_norm,hcoord]
  exact hR

end FourCubes.Minimum

end
