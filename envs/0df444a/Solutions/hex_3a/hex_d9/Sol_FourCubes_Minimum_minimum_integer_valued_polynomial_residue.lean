-- Prove2me | solution 1 for FourCubes.Minimum.minimum_integer_valued_polynomial_residue
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:58:14.318038+00:00
-- url     : https://prove2.me/submissions/691edb67-957a-4686-a5bd-4540e24294d1

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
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
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_d6.hex_28.Def_FourCubesMinimum_FourCubes_MinimumHilbertNormalization
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Definitions.hex_86.hex_48.Def_FourCubesMinimum_FourCubes_MinimumRootAvoidance
import Definitions.hex_f8.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumPrimitiveCover
import Definitions.hex_e4.hex_7b.Def_FourCubesMinimum_FourCubes_MinimumIntegerCover
import Definitions.hex_f7.hex_d8.Def_FourCubesMinimum_FourCubes_MinimumCoverVariants

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial











private theorem affinePolynomialSubstitution_map {σ R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (r : σ → R) (M : R) (P : MvPolynomial σ R) :
    map f (affinePolynomialSubstitution r M P) = affinePolynomialSubstitution (f ∘ r) (f M) (map f P) := by
  have h : (map f).comp (affinePolynomialSubstitution r M) =
      (affinePolynomialSubstitution (f ∘ r) (f M)).comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affinePolynomialSubstitution]
    · intro i
      simp [affinePolynomialSubstitution]
  exact DFunLike.congr_fun h P







end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial

private theorem minimum_affine_substitution_sub_constant {σ : Type*} (P : MvPolynomial σ ℤ)
    (r : σ → ℤ) (M : ℕ) :
    ∃ U : MvPolynomial σ ℤ,
      C (M : ℤ)*U = affinePolynomialSubstitution r (M : ℤ) P - C (P.eval r) := by
  classical
  let f := Int.castRingHom (ZMod M)
  let H := affinePolynomialSubstitution r (M : ℤ) P - C (P.eval r)
  have hmap : (map (σ := σ) f).comp (affinePolynomialSubstitution r (M : ℤ)) =
      (C.comp f).comp (eval r) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [affinePolynomialSubstitution]
    · intro i
      simp [affinePolynomialSubstitution,f]
  have hzero : map f H = 0 := by
    have h := DFunLike.congr_fun hmap P
    change map f (affinePolynomialSubstitution r (M : ℤ) P) = C (f (P.eval r)) at h
    rw [show H = _ from rfl,map_sub,map_C,h,sub_self]
  have hdiv (m : σ →₀ ℕ) : (M : ℤ) ∣ H.coeff m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change f (H.coeff m) = 0
    rw [← coeff_map, hzero, MvPolynomial.coeff_zero]
  choose u hu using hdiv
  refine ⟨∑ m ∈ H.support, monomial m (u m),?_⟩
  change _ = H
  rw [Finset.mul_sum]
  conv_rhs => rw [H.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [C_mul_monomial,← hu m]

/-- A rational polynomial with integral values becomes an integral
polynomial after restricting to any residue class modulo a common
denominator. -/
theorem _root_.solution {σ : Type*} (P : MvPolynomial σ ℚ)
    (M : ℕ) (hM : M ≠ 0) (G : MvPolynomial σ ℤ)
    (hG : map (Int.castRingHom ℚ) G = C (M : ℚ)*P)
    (r : σ → ℤ) (a : ℤ) (ha : P.eval (fun i => (r i : ℚ)) = (a : ℚ)) :
    ∃ Q : MvPolynomial σ ℤ,
      map (Int.castRingHom ℚ) Q = affinePolynomialSubstitution (fun i => (r i : ℚ)) (M : ℚ) P := by
  let f := Int.castRingHom ℚ
  let α := affinePolynomialSubstitution (fun i => (r i : ℚ)) (M : ℚ)
  obtain ⟨U,hU⟩ := minimum_affine_substitution_sub_constant G r M
  have hr : (G.eval r : ℚ) = (M : ℚ)*(a : ℚ) := by
    have he := congrArg (eval (fun i => (r i : ℚ))) hG
    rw [map_mul,eval_C,ha,eval_map] at he
    exact (eval₂_comp f r G).trans he
  have hα (c : ℚ) : α (C c) = C c := eval₂Hom_C _ _ _
  have hs : C (M : ℚ)*map f U = C (M : ℚ)*α P - C ((M : ℚ)*(a : ℚ)) := by
    have h := congrArg (map f) hU
    rw [map_mul,map_sub,map_C,map_C,affinePolynomialSubstitution_map,hG] at h
    change C (M : ℚ)*map f U = α (C (M : ℚ)*P) - C (G.eval r : ℚ) at h
    rwa [map_mul,hα,hr] at h
  have hc : (C (M : ℚ) : MvPolynomial σ ℚ) ≠ 0 :=
    fun h => hM (Nat.cast_eq_zero.mp ((C_injective σ ℚ) (h.trans (map_zero C).symm)))
  refine ⟨C a+U,mul_left_cancel₀ hc ?_⟩
  rw [map_add,map_C]
  change C (M : ℚ)*(C (a : ℚ)+map f U) = C (M : ℚ)*α P
  rw [mul_add,hs,← C_mul]
  ring















end FourCubes.Minimum

end
