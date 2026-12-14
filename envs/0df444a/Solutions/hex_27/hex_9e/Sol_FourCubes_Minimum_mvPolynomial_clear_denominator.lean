-- Prove2me | solution 1 for FourCubes.Minimum.mvPolynomial_clear_denominator
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:54:25.126471+00:00
-- url     : https://prove2.me/submissions/42bd39b2-d2ab-4a71-8445-734f02f67d06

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
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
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
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial



section FractionCoefficients

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero scalar clears all the coefficient denominators of a
multivariate polynomial. -/
theorem _root_.solution (p : MvPolynomial σ K) :
    ∃ c : R, c ≠ 0 ∧ ∃ q : MvPolynomial σ R,
      map (algebraMap R K) q = C (algebraMap R K c)*p := by
  classical
  let s := p.support
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s p.coeff
  choose a ha using hc
  refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp c.property,
    ∑ n ∈ s.attach, monomial n.val (a n.val n.property), ?_⟩
  have he (n : s) : algebraMap R K (a n.val n.property) =
      algebraMap R K (c : R) * p.coeff n.val := by
    simpa only [Algebra.smul_def] using ha n.val n.property
  simp only [map_sum, map_monomial, he, ← C_mul_monomial]
  rw [← Finset.mul_sum, Finset.sum_attach s (fun n => monomial n (p.coeff n)), ← p.as_sum]



end FractionCoefficients















end FourCubes.Minimum

end
