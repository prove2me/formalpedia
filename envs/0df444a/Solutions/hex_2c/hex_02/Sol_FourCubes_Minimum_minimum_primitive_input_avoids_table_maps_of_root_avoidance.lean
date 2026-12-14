-- Prove2me | solution 1 for FourCubes.Minimum.minimum_primitive_input_avoids_table_maps_of_root_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:12:37.380358+00:00
-- url     : https://prove2.me/submissions/4a80358e-3a93-4f7f-b1a5-7afcfdf8fbbe

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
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
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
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
import Theorems.hex_f2.hex_e0.Thm_FourCubes_Minimum_mem_minimum_table_ideal_iff
import Theorems.hex_59.hex_1c.Thm_FourCubes_Minimum_minimum_primitive_input_avoids_components_of_root_avoidance

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial



/-- The prime components of the source of a table map form a finite set. -/
private theorem minimum_branch_components_finite {σ : Type*} [Finite σ]
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (J : Ideal (MvPolynomial σ ℚ)) :
    (minimumBranchIdeal a J).minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing _ _

private theorem eval_table_map {σ : Type*} (a : Fin 11 × Bool → MvPolynomial σ ℚ)
    (t : σ → ℚ) (P : MinimumTableAmbientRing) :
    (aeval a P).eval t = P.eval (fun i => (a i).eval t) := by
  have h : (eval t).comp (aeval a).toRingHom = eval (fun i => (a i).eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h P

/-- Each actual integer hit of a table value lies on a prime component
of the source ideal. -/
private theorem minimum_table_hit_lies_on_component {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (J : Ideal (MvPolynomial σ ℚ))
    (t : σ → ℚ) (s : TestVariable → ℤ)
    (hJ : J ≤ RingHom.ker (eval t))
    (hhit : ∀ i : Fin 11 × Bool, (a i).eval t =
      (minimumTestRationalTable i.1 i.2).eval (fun k => (s k : ℚ))) :
    ∃ P ∈ (minimumBranchIdeal a J).minimalPrimes, P ≤ RingHom.ker (eval t) := by
  let I := RingHom.ker (eval t)
  letI : I.IsPrime := RingHom.ker_isPrime (eval t)
  have hA : Ideal.map (aeval a).toRingHom minimumTableIdeal ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro P hP
    change (aeval a P).eval t = 0
    rw [eval_table_map, show (fun i => (a i).eval t) = _ from funext hhit]
    exact (mem_minimum_table_ideal_iff P).mp hP s
  exact Ideal.exists_minimalPrimes_le (sup_le hA hJ)





















end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial









/-- Avoid a finite family of table maps on their prescribed source equations.
The dimension hypothesis may be witnessed by any nonzero source polynomial. -/
theorem _root_.solution
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (a : (b : ι) → Fin 11 × Bool → MvPolynomial (Fin (n b)) ℚ)
    (J : (b : ι) → Ideal (MvPolynomial (Fin (n b)) ℚ))
    (hsize : ∀ b, n b ≤ 9 ∨ (n b ≤ 10 ∧ ∃ Q ∈ J b, Q ≠ 0))
    (N : ℕ) (hN : N ≠ 0) (D : MinimumOrdinaryPolynomial) (hD : D ≠ 0) :
    ∃ s : TestVariable → ℤ,
      (∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
      D.eval (fun j => (s j : ℚ)) ≠ 0 ∧
      ∀ (b : ι) (t : Fin (n b) → ℤ), J b ≤ RingHom.ker (eval (fun i => (t i : ℚ))) →
        ¬ (∀ i : Fin 11 × Bool, (a b i).eval (fun j => (t j : ℚ)) =
          (minimumTestRationalTable i.1 i.2).eval (fun j => (s j : ℚ))) := by
  classical
  letI := Fintype.ofFinite ι
  let K (b : ι) := (minimumBranchIdeal (a b) (J b)).minimalPrimes
  letI (b : ι) : Fintype (K b) := (minimum_branch_components_finite (a b) (J b)).fintype
  let I := Σ b : ι, K b
  let P (b : I) := b.2.val
  have hq (b : I) : minimumBranchIdeal (a b.1) (J b.1) ≤ P b := b.2.property.1.2
  have hprime (b : I) : (P b).IsPrime := b.2.property.1.1
  have hbase (b : I) : minimumTableIdeal ≤ Ideal.comap (aeval (a b.1)).toRingHom (P b) :=
    Ideal.map_le_iff_le_comap.mp (le_sup_left.trans (hq b))
  have hsmall (b : I) : n b.1 ≤ 9 ∨ (n b.1 ≤ 10 ∧ ∃ Q ∈ P b, Q ≠ 0) := by
    rcases hsize b.1 with h | ⟨hn,Q,hQ,hne⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn,Q,(le_sup_right.trans (hq b)) hQ,hne⟩
  obtain ⟨s,hrs,hs,hd,hno⟩ := minimum_primitive_input_avoids_components_of_root_avoidance hRoots
    (Finset.univ : Finset I) (fun b => n b.1) (fun b => a b.1) P
    (fun b _ => hprime b) (fun b _ => hbase b) (fun b _ => hsmall b) N hN D hD
  refine ⟨s,hrs,hs,hd,fun b t ht hh => ?_⟩
  obtain ⟨p,hp,hpt⟩ := minimum_table_hit_lies_on_component (a b) (J b) _ s ht hh
  exact hno ⟨b,⟨p,hp⟩⟩ (Finset.mem_univ _) ⟨t,hpt,hh⟩



end FourCubes.Minimum

end
