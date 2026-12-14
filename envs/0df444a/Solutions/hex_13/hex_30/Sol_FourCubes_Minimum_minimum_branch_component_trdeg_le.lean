-- Prove2me | solution 1 for FourCubes.Minimum.minimum_branch_component_trdeg_le
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:57:00.039621+00:00
-- url     : https://prove2.me/submissions/cfe4934b-fd7e-47bd-a28b-668d17d47ec2

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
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
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Theorems.hex_c5.hex_58.Thm_FourCubes_Minimum_target_fraction_ring_trdeg_lt

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Algebra Cardinal MvPolynomial

private theorem trdeg_fraction_ring {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] :
    trdeg K (FractionRing R) = trdeg K R := by
  letI : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have h := trdeg_add_eq K R (A := FractionRing R)
  rw [trdeg_eq_zero (R := R) (A := FractionRing R),add_zero] at h
  exact h.symm



/-- A domain parametrized by n polynomial generators has function field
of transcendence degree at most n. -/
private theorem target_fraction_ring_trdeg_le {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    {n : ℕ} (a : MvPolynomial (Fin n) K →ₐ[K] R) (ha : Function.Surjective a) :
    trdeg K (FractionRing R) ≤ n := by
  rw [trdeg_fraction_ring]
  have h := trdeg_le_of_surjective a ha
  simpa [MvPolynomial.trdeg_of_isDomain] using h





end FourCubes.Minimum
end

section

namespace FourCubes.Minimum

open MvPolynomial















/-- The function field of an n-parameter component has transcendence
degree at most nine if n is at most nine, or if n is at most ten
and the component satisfies a nonzero source equation. -/
theorem _root_.solution {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0)) :
    Algebra.trdeg ℚ (FractionRing (MinimumBranchCoordinateRing P)) ≤ 9 := by
  let a := Ideal.Quotient.mkₐ ℚ P
  have ha : Function.Surjective a := Ideal.Quotient.mk_surjective
  rcases hsize with hn | ⟨hn,Q,hQ,hQ₀⟩
  · exact (target_fraction_ring_trdeg_le a ha).trans (by exact_mod_cast hn)
  · have h : Algebra.trdeg ℚ (FractionRing (MinimumBranchCoordinateRing P)) < (10 : Cardinal) :=
      (target_fraction_ring_trdeg_lt a ha Q hQ₀ (Ideal.Quotient.eq_zero_iff_mem.mpr hQ)).trans_le
        (by exact_mod_cast hn)
    have hs : Order.succ (9 : Cardinal) = 10 := by
      calc
        _ = (9 : Cardinal) + 1 := Cardinal.succ_natCast 9
        _ = _ := by norm_num
    exact (Order.lt_succ_iff).mp (hs.symm ▸ h)













end FourCubes.Minimum

end
