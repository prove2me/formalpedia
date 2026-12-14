-- Prove2me | Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
-- name    : FourCubesMinimum_FourCubes_MinimumTestProgression
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:52:48.239007+00:00
-- url     : https://prove2.me/theorems/ee422349-ffca-56ac-a296-eceb5cc77df5
-- title:
--   Ordinary test coordinates and affine substitutions
-- statement:
--   Defines the four ordinary integral test polynomials and the affine substitution sending a variable x_i to r_i+M x_i. Over a field and for nonzero M this substitution is an algebra equivalence.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumTestProgression.lean

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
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
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue

set_option autoImplicit false


namespace FourCubes.Minimum

open MvPolynomial

/-- Integer polynomials obtained from the four coordinates of the test
family. -/
noncomputable def minimumOrdinaryTestCoordinate : Fin 4 → MvPolynomial TestVariable ℤ :=
  ![minimumTestHOrdinary.x, minimumTestHOrdinary.y, minimumTestHOrdinary.z, minimumTestHOrdinary.w]





/-- Restricting the test family to an ordinary integral affine
progression substitutes rᵢ + M Xᵢ in each coordinate. -/
noncomputable def affinePolynomialSubstitution {σ R : Type*} [CommRing R] (r : σ → R) (M : R) :
    MvPolynomial σ R →+* MvPolynomial σ R :=
  eval₂Hom C (fun i => C (r i) + C M * X i)





/-- Scaling and translating all parameter variables is invertible over a
field when the scale is nonzero. -/
noncomputable def affinePolynomialEquiv {σ K : Type*} [Field K] (r : σ → K) (M : K)
    (hM : M ≠ 0) : MvPolynomial σ K ≃+* MvPolynomial σ K := by
  let forward := affinePolynomialSubstitution r M
  let inverse : MvPolynomial σ K →+* MvPolynomial σ K :=
    eval₂Hom C (fun i => C M⁻¹ * (X i - C (r i)))
  have hfC (c : K) : forward (C c) = C c := eval₂Hom_C _ _ _
  have hiC (c : K) : inverse (C c) = C c := eval₂Hom_C _ _ _
  have hfX (i : σ) : forward (X i) = C (r i) + C M * X i := eval₂Hom_X' _ _ _
  have hiX (i : σ) : inverse (X i) = C M⁻¹ * (X i - C (r i)) := eval₂Hom_X' _ _ _
  have hmul : C M * C M⁻¹ = (1 : MvPolynomial σ K) := by rw [← map_mul, mul_inv_cancel₀ hM, map_one]
  have hfi : forward.comp inverse = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, hiC, hfC, RingHom.id_apply]
    · intro i
      rw [RingHom.comp_apply, hiX, map_mul, map_sub, hfC, hfC, hfX, add_sub_cancel_left,
        ← mul_assoc, mul_comm (C M⁻¹) (C M), hmul, one_mul, RingHom.id_apply]
  have hif : inverse.comp forward = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, hfC, hiC, RingHom.id_apply]
    · intro i
      rw [RingHom.comp_apply, hfX, map_add, map_mul, hiC, hiC, hiX, ← mul_assoc,
        hmul, one_mul, add_sub_cancel, RingHom.id_apply]
  exact ⟨⟨forward,inverse,DFunLike.congr_fun hif,DFunLike.congr_fun hfi⟩,forward.map_mul,forward.map_add⟩





end FourCubes.Minimum


