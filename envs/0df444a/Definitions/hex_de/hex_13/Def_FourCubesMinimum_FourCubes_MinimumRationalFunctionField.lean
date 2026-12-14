-- Prove2me | Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
-- name    : FourCubesMinimum_FourCubes_MinimumRationalFunctionField
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:33:09.607532+00:00
-- url     : https://prove2.me/theorems/de1373c5-5b83-5f2c-ba7a-363a684a0e2b
-- title:
--   Ordinary rational function field and shifted-coordinate embeddings
-- statement:
--   Defines the rational polynomial and fraction fields in the fifteen ordinary variables and their three shifted rational coordinates. Constructs coefficient-extension embeddings into a characteristic-zero field's rational function field and the inclusion after ordinary substitution. The structural lemmas identify polynomial images and show compatibility of the shifted coordinates with the Eisenstein presentation.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumRationalFunctionField.lean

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
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField

set_option autoImplicit false


namespace FourCubes.Minimum

open MvPolynomial

 abbrev p2m_FourCubes_MinimumRationalFunctionField_E := Eisenstein.IntegerRing

abbrev MinimumOrdinaryPolynomial := MvPolynomial TestVariable ℚ
abbrev MinimumOrdinaryFunctionField := FractionRing MinimumOrdinaryPolynomial

/-- The ordinary rational shifted coordinate Vₖ/L. -/
noncomputable def minimumOrdinaryShiftedCoordinate (k : Fin 3) : MinimumOrdinaryFunctionField :=
  let inc := algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
  inc (map (Int.castRingHom ℚ) (minimumTestVOrdinary k)) /
    inc (map (Int.castRingHom ℚ) minimumTestLOrdinary)

 noncomputable def minimumOrdinaryPolynomialExtension (K : Type*) [Field K] [CharZero K] :
    MinimumOrdinaryPolynomial →+* FractionRing (MvPolynomial TestVariable K) :=
  (algebraMap (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))).comp
    (map (Rat.castHom K))

 theorem minimum_ordinary_polynomial_extension_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (minimumOrdinaryPolynomialExtension K) :=
  (IsFractionRing.injective (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))).comp
    (map_injective (Rat.castHom K) Rat.cast_injective)

/-- Extend the coefficients of the ordinary rational function field. -/
noncomputable def minimumOrdinaryFieldEmbedding (K : Type*) [Field K] [CharZero K] :
    MinimumOrdinaryFunctionField →+* FractionRing (MvPolynomial TestVariable K) :=
  IsFractionRing.lift (K := MinimumOrdinaryFunctionField) (minimum_ordinary_polynomial_extension_injective K)

theorem minimum_ordinary_field_embedding_polynomial (K : Type*) [Field K] [CharZero K]
    (p : MinimumOrdinaryPolynomial) :
    minimumOrdinaryFieldEmbedding K (algebraMap _ MinimumOrdinaryFunctionField p) =
      algebraMap (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))
        (map (Rat.castHom K) p) :=
  IsFractionRing.lift_algebraMap (minimum_ordinary_polynomial_extension_injective K) p

/-- First pass from the independent conjugate slots to ordinary slots,
then include the result in the function field. -/
noncomputable def minimumOrdinaryFunctionInclude {K : Type*} [Field K] (ω : K) :
    MvPolynomial TestVariable K →ₐ[K] FractionRing (MvPolynomial TestVariable K) :=
  (IsScalarTower.toAlgHom K (MvPolynomial TestVariable K)
    (FractionRing (MvPolynomial TestVariable K))).comp
    { minimumOrdinarySubstitution ω with
      commutes' := fun c => eval₂Hom_C _ _ c }

theorem minimum_ordinary_function_include_injective {K : Type*} [Field K] (ω : K)
    (hω : ω ≠ ω^2) : Function.Injective (minimumOrdinaryFunctionInclude ω) :=
  (IsFractionRing.injective (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))).comp
    (minimumOrdinarySubstitutionEquiv ω hω).injective

/-- The shifted coordinates after the ordinary change of variables
descend to rational functions with rational coefficients. -/
theorem minimum_ordinary_shifted_coordinate_image {K : Type*} [Field K] [CharZero K]
    (f : p2m_FourCubes_MinimumRationalFunctionField_E →+* K) (hf : Function.Injective f) (k : Fin 3) :
    minimumOrdinaryFieldEmbedding K (minimumOrdinaryShiftedCoordinate k) =
      minimumShiftedCoordinate (f QuadraticAlgebra.omega)
        (minimumOrdinaryFunctionInclude (f QuadraticAlgebra.omega)) k := by
  let ω := f QuadraticAlgebra.omega
  let inc := minimumOrdinaryFunctionInclude ω
  have hω : ω ≠ ω^2 := by
    simpa only [ω, map_pow] using hf.ne
      (show (QuadraticAlgebra.omega : p2m_FourCubes_MinimumRationalFunctionField_E) ≠ QuadraticAlgebra.omega^2 by decide)
  have hinc := minimum_ordinary_function_include_injective ω hω
  have hmap : (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
    apply RingHom.ext
    intro i
    exact map_intCast (Rat.castHom K) i
  simp only [minimumOrdinaryShiftedCoordinate, map_div₀, minimum_ordinary_field_embedding_polynomial,
    MvPolynomial.map_map, hmap, minimum_test_ordinary_L_over f, minimum_test_ordinary_V_over f]
  change inc (minimumShiftedNumerator ω k) / inc (minimumTestL K) = minimumShiftedCoordinate ω inc k
  have hne : inc (minimumTestL K) ≠ 0 :=
    (map_ne_zero_iff inc hinc).mpr (Finset.prod_ne_zero_iff.mpr
      (fun i _ => X_ne_zero (R := K) (Sum.inl i : TestVariable)))
  rw [minimumShiftedNumerator_image ω inc hinc k, ← map_prod inc, ← minimumTestL,
    mul_div_cancel_left₀ _ hne]

end FourCubes.Minimum


