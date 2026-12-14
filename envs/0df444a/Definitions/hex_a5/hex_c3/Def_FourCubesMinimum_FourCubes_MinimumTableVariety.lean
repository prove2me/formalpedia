-- Prove2me | Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
-- name    : FourCubesMinimum_FourCubes_MinimumTableVariety
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:53:06.261943+00:00
-- url     : https://prove2.me/theorems/a5c31d4c-112b-547d-a490-4be227cc5271
-- title:
--   Affine variety of the rational gcd table
-- statement:
--   Define the rational polynomial ring in the 22 table coordinates, the homomorphism substituting the actual table polynomials, and its composite with inclusion into the rational function field. The kernel is the ideal of the closure of the table image. The quotient coordinate ring is a domain and its fraction field is identified with the rational table field.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumTableVariety.lean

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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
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

set_option autoImplicit false


namespace FourCubes.Minimum

open MvPolynomial

abbrev MinimumTableAmbientRing := MvPolynomial (Fin 11 × Bool) ℚ

/-- Substitute the actual rational table polynomials for the affine
target coordinates. -/
noncomputable def minimumTablePolynomialMap : MinimumTableAmbientRing →ₐ[ℚ] MinimumOrdinaryPolynomial :=
  aeval (fun i : Fin 11 × Bool => minimumTestRationalTable i.1 i.2)

 noncomputable def minimumTableFieldMap : MinimumTableAmbientRing →ₐ[ℚ] MinimumOrdinaryFunctionField :=
  (IsScalarTower.toAlgHom ℚ MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField).comp
    minimumTablePolynomialMap

/-- The ideal of the Zariski closure of the table image. -/
noncomputable def minimumTableIdeal : Ideal MinimumTableAmbientRing :=
  RingHom.ker minimumTableFieldMap.toRingHom

instance minimumTableIdeal_isPrime : minimumTableIdeal.IsPrime :=
  RingHom.ker_isPrime minimumTableFieldMap.toRingHom

abbrev MinimumTableCoordinateRing := MinimumTableAmbientRing ⧸ minimumTableIdeal





 theorem minimum_table_field_map_aeval :
    minimumTableFieldMap = aeval (fun i : Fin 11 × Bool =>
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTestRationalTable i.1 i.2)) := by
  ext i
  simp [minimumTableFieldMap,minimumTablePolynomialMap]

open scoped IntermediateField.algebraAdjoinAdjoin in
 noncomputable def minimumTableCoordinateFunctionFieldData :
    { f : FractionRing MinimumTableCoordinateRing ≃ₐ[ℚ] minimumRationalTableField //
      ∀ P : MinimumTableAmbientRing,
        ((f (algebraMap MinimumTableCoordinateRing _
          (Ideal.Quotient.mk minimumTableIdeal P))) : MinimumOrdinaryFunctionField) =
          algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap P) } := by
  let T : Set MinimumOrdinaryFunctionField := Set.range (fun i : Fin 11 × Bool =>
    algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTestRationalTable i.1 i.2))
  let A := Algebra.adjoin ℚ T
  let S := IntermediateField.adjoin ℚ T
  have hr : minimumTableFieldMap.range = A := by
    rw [minimum_table_field_map_aeval]
    exact (Algebra.adjoin_range_eq_range_aeval _ _).symm
  let e : MinimumTableCoordinateRing ≃ₐ[ℚ] A :=
    (Ideal.quotientKerEquivRange minimumTableFieldMap).trans (Subalgebra.equivOfEq _ _ hr)
  let i : A →ₐ[ℚ] S := IsScalarTower.toAlgHom ℚ A S
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun s : S => (s : MinimumOrdinaryFunctionField)) h
  let g := i.comp e.toAlgHom
  have hg : Function.Injective g := hi.comp e.injective
  let Q := FractionRing MinimumTableCoordinateRing
  let lift : Q →ₐ[ℚ] S := IsFractionRing.liftAlgHom (K := Q) hg
  have hs : Function.Surjective lift := by
    intro s
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A s
    obtain ⟨u,hu⟩ := e.surjective a
    obtain ⟨v,hv⟩ := e.surjective b
    refine ⟨algebraMap MinimumTableCoordinateRing Q u / algebraMap MinimumTableCoordinateRing Q v,?_⟩
    simp only [map_div₀, show ∀ z, lift (algebraMap MinimumTableCoordinateRing Q z) = g z
      from IsFractionRing.lift_algebraMap hg, g, AlgHom.comp_apply, AlgEquiv.coe_algHom, hu,hv]
    rfl
  refine ⟨AlgEquiv.ofBijective lift ⟨lift.injective,hs⟩, fun P => ?_⟩
  have h := IsFractionRing.lift_algebraMap (K := Q) hg (Ideal.Quotient.mk minimumTableIdeal P)
  change lift (algebraMap _ Q (Ideal.Quotient.mk minimumTableIdeal P)) =
    g (Ideal.Quotient.mk minimumTableIdeal P) at h
  change ((lift (algebraMap _ Q (Ideal.Quotient.mk minimumTableIdeal P)) : S) :
    MinimumOrdinaryFunctionField) = _
  rw [h]
  rfl

/-- The fraction field of the target coordinate ring is the field
generated by the rational table components in the test function field. -/
noncomputable def minimumTableCoordinateFunctionField :
    FractionRing MinimumTableCoordinateRing ≃ₐ[ℚ] minimumRationalTableField :=
  minimumTableCoordinateFunctionFieldData.val



end FourCubes.Minimum


