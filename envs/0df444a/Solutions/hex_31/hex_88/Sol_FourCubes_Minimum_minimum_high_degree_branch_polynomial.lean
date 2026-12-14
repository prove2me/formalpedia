-- Prove2me | solution 1 for FourCubes.Minimum.minimum_high_degree_branch_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:00:56.305902+00:00
-- url     : https://prove2.me/submissions/acc16681-0653-4177-8629-17d51351e861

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
import Theorems.hex_3a.hex_75.Thm_FourCubes_Minimum_fractionRing_finite_of_trdeg_le
import Theorems.hex_13.hex_30.Thm_FourCubes_Minimum_minimum_branch_component_trdeg_le
import Theorems.hex_c0.hex_cf.Thm_FourCubes_Minimum_monic_irreducible_map_rational_function_field

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Polynomial



/-- The same preservation applies to any field presented as the rational
function field by an algebra isomorphism. -/
private theorem monic_irreducible_map_of_pure_extension {K F σ : Type*} [Field K] [Field F]
    [Algebra K F] (e : FractionRing (MvPolynomial σ K) ≃ₐ[K] F)
    (P : K[X]) (hm : P.Monic) (hi : Irreducible P) :
    Irreducible (P.map (algebraMap K F)) ∧ (P.map (algebraMap K F)).natDegree = P.natDegree := by
  let E := FractionRing (MvPolynomial σ K)
  obtain ⟨hir,_⟩ := monic_irreducible_map_rational_function_field (σ := σ) P hm hi
  have he : e.toRingHom.comp (algebraMap K E) = algebraMap K F := RingHom.ext e.commutes
  constructor
  · have h := hir.map (Polynomial.mapEquiv e.toRingEquiv)
    change Irreducible ((P.map (algebraMap K E)).map e.toRingHom) at h
    rwa [Polynomial.map_map, he] at h
  · exact natDegree_map_eq_of_injective (algebraMap K F).injective P



end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial



























































































/-- Pulling a monic branch polynomial back from the table to the
ordinary test family preserves irreducibility and degree. -/
private theorem monic_irreducible_map_minimum_rational_table
    (P : Polynomial minimumRationalTableField) (hm : P.Monic) (hi : Irreducible P) :
    Irreducible (P.map (algebraMap minimumRationalTableField F)) ∧
      (P.map (algebraMap minimumRationalTableField F)).natDegree = P.natDegree :=
  monic_irreducible_map_of_pure_extension minimum_rational_table_pure_extension P hm hi









end FourCubes.Minimum

end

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

private theorem minimum_rational_table_trdeg : trdeg ℚ minimumRationalTableField = 9 := by
  rw [← minimum_rational_table_nine_variables.trdeg_eq, trdeg_fraction_ring,
    MvPolynomial.trdeg_of_isDomain]
  simp







end FourCubes.Minimum
end

section

namespace FourCubes.Minimum

open MvPolynomial

















/-- For the source dimensions used in the lower bound, a dominant
component gives a finite extension of the actual table field. -/
private theorem minimum_dominant_branch_embedding_finite {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0)) :
    letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
    FiniteDimensional minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) := by
  let i := minimumDominantBranchEmbedding a P hdom
  exact @fractionRing_finite_of_trdeg_le ℚ minimumRationalTableField (MinimumBranchCoordinateRing P)
    _ _ _ _ _ _ _ i.toRingHom.toAlgebra (IsScalarTower.of_algHom i)
    9 minimum_rational_table_trdeg (minimum_branch_component_trdeg_le P hsize)







/-- A higher-degree dominant component has a primitive element whose
monic minimal polynomial remains irreducible of the same degree over
the ordinary test function field. -/
theorem _root_.solution {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0))
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      1 < Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P))) :
    ∃ (α : FractionRing (MinimumBranchCoordinateRing P)) (g : Polynomial minimumRationalTableField),
      g.Monic ∧ 1 < g.natDegree ∧
      g.eval₂ (minimumDominantBranchEmbedding a P hdom).toRingHom α = 0 ∧
      Irreducible (g.map (algebraMap minimumRationalTableField MinimumOrdinaryFunctionField)) ∧
      (g.map (algebraMap minimumRationalTableField MinimumOrdinaryFunctionField)).natDegree = g.natDegree := by
  let S := ↥minimumRationalTableField
  let F := FractionRing (MinimumBranchCoordinateRing P)
  let emb := minimumDominantBranchEmbedding a P hdom
  letI := emb.toRingHom.toAlgebra
  letI : FiniteDimensional S F := minimum_dominant_branch_embedding_finite a P hdom hsize
  obtain ⟨α,hα⟩ := Field.exists_primitive_element S F
  have hαint : IsIntegral S α := IsIntegral.of_finite S α
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq S α).mp hα
  have hm := minpoly.monic hαint
  have hi := minpoly.irreducible hαint
  refine ⟨α,minpoly S α,hm,?_,?_,monic_irreducible_map_minimum_rational_table _ hm hi⟩
  · exact hdeg.symm ▸ hdegree
  · exact minpoly.aeval S α



end FourCubes.Minimum

end
