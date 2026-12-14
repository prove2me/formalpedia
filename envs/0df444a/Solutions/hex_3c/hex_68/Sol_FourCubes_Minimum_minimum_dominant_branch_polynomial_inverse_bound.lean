-- Prove2me | solution 1 for FourCubes.Minimum.minimum_dominant_branch_polynomial_inverse_bound
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:08:45.334234+00:00
-- url     : https://prove2.me/submissions/39eea447-2e92-446f-a700-98945d34c10c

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
import Theorems.hex_e8.hex_3c.Thm_FourCubes_Minimum_minimum_rational_table_inverse_requires_eleven_coordinates

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial























private theorem minimum_table_coordinate_function_field_mk (P : MinimumTableAmbientRing) :
    ((minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
      (Ideal.Quotient.mk minimumTableIdeal P))) : MinimumOrdinaryFunctionField) =
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap P) :=
  minimumTableCoordinateFunctionFieldData.property P

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial



















private theorem minimum_dominant_branch_embedding_mk {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) (Q : MinimumTableAmbientRing) :
    minimumDominantBranchEmbedding a P hdom
      (minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
        (Ideal.Quotient.mk minimumTableIdeal Q))) =
      algebraMap (MinimumBranchCoordinateRing P) (FractionRing (MinimumBranchCoordinateRing P))
        (Ideal.Quotient.mk P (aeval a Q)) := by
  unfold minimumDominantBranchEmbedding
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl







/-- If the pulled-back parameter coordinates of a dominant branch are
polynomials, then the branch has at least eleven parameter coordinates.
The equalities with the branch coordinates express the inverse chosen
in its function field. -/
theorem _root_.solution {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (inverse : Fin n → MinimumOrdinaryPolynomial)
    (hInv : ∀ i, ∃ w : minimumRationalTableField,
      (w : MinimumOrdinaryFunctionField) =
        algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (inverse i) ∧
      minimumDominantBranchEmbedding a P hdom w =
        algebraMap (MinimumBranchCoordinateRing P) (FractionRing (MinimumBranchCoordinateRing P))
          (Ideal.Quotient.mk P (X i))) :
    11 ≤ n := by
  choose w hw hwi using hInv
  let emb := minimumDominantBranchEmbedding a P hdom
  let R := MinimumBranchCoordinateRing P
  let F := FractionRing R
  let q := Ideal.Quotient.mkₐ ℚ P
  let i := IsScalarTower.toAlgHom ℚ R F
  have he : emb.comp (aeval w) = i.comp q := by
    ext j
    simp only [AlgHom.comp_apply, aeval_X, i, q, IsScalarTower.toAlgHom_apply]
    erw [Ideal.Quotient.mkₐ_eq_mk]
    exact hwi j
  have hpol (Q : MvPolynomial (Fin n) ℚ) :
      (((aeval w) Q : minimumRationalTableField) : MinimumOrdinaryFunctionField) =
        algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (aeval inverse Q) := by
    let inc := IsScalarTower.toAlgHom ℚ MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
    have h : minimumRationalTableField.val.comp (aeval w) = inc.comp (aeval inverse) := by
      ext j
      simpa only [AlgHom.comp_apply, aeval_X, inc, IsScalarTower.toAlgHom_apply, IntermediateField.coe_val] using hw j
    exact DFunLike.congr_fun h Q
  apply minimum_rational_table_inverse_requires_eleven_coordinates inverse
    (fun j => hw j ▸ (w j).property) (fun r k => a (r,k))
  intro r k
  let Z : MinimumTableAmbientRing := X (r,k)
  have hW : aeval w (a (r,k)) = minimumTableCoordinateFunctionField
      (algebraMap MinimumTableCoordinateRing _ (Ideal.Quotient.mk minimumTableIdeal Z)) := by
    apply emb.injective
    change emb (aeval w (a (r,k))) = emb (minimumTableCoordinateFunctionField
      (algebraMap MinimumTableCoordinateRing _ (Ideal.Quotient.mk minimumTableIdeal Z)))
    calc
      _ = i (q (a (r,k))) := DFunLike.congr_fun he (a (r,k))
      _ = _ := by
        simpa only [Z, aeval_X, emb, i, q, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk] using
          (minimum_dominant_branch_embedding_mk a P hdom Z).symm
  have h := (hpol (a (r,k))).symm.trans
    ((congrArg (fun z : minimumRationalTableField => (z : MinimumOrdinaryFunctionField)) hW).trans
      (minimum_table_coordinate_function_field_mk Z))
  apply (IsFractionRing.injective MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)
  simpa only [Z,minimumTablePolynomialMap,aeval_X] using h

end FourCubes.Minimum

end
