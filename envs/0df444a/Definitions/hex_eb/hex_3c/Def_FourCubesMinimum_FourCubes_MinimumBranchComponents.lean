-- Prove2me | Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
-- name    : FourCubesMinimum_FourCubes_MinimumBranchComponents
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:53:37.845085+00:00
-- url     : https://prove2.me/theorems/eb3c916d-8547-5d33-8011-001d8a76e7c0
-- title:
--   Source components and dominant branch embedding
-- statement:
--   For polynomial maps into the table ambient space, define the induced source ideal obtained from the table ideal, the quotient by a source prime ideal, and the field embedding of the rational table field into the fraction field of a dominant source component.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumBranchComponents.lean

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

set_option autoImplicit false


namespace FourCubes.Minimum

open MvPolynomial

/-- Source equations of a table map, with additional equations allowed
for a content level set. -/
noncomputable def minimumBranchIdeal {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (J : Ideal (MvPolynomial σ ℚ)) :
    Ideal (MvPolynomial σ ℚ) :=
  Ideal.map (aeval a).toRingHom minimumTableIdeal ⊔ J









abbrev MinimumBranchCoordinateRing {σ : Type*} (P : Ideal (MvPolynomial σ ℚ)) :=
  MvPolynomial σ ℚ ⧸ P

/-- The embedding of function fields associated with a dominant prime
component. Equality of the comap ideal with the target ideal is the
coordinate ring condition for dominance. -/
noncomputable def minimumDominantBranchEmbedding {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) :
    minimumRationalTableField →ₐ[ℚ] FractionRing (MinimumBranchCoordinateRing P) := by
  let q : MinimumTableCoordinateRing →ₐ[ℚ] MinimumBranchCoordinateRing P :=
    Ideal.quotientMapₐ P (aeval a) hdom.ge
  have hq : Function.Injective q := Ideal.quotientMap_injective' (H := hdom.ge) hdom.le
  let F := FractionRing (MinimumBranchCoordinateRing P)
  let i := IsScalarTower.toAlgHom ℚ (MinimumBranchCoordinateRing P) F
  let g := i.comp q
  have hg : Function.Injective g := by
    intro u v huv
    apply hq
    exact (IsFractionRing.injective (MinimumBranchCoordinateRing P) F) huv
  let e : FractionRing MinimumTableCoordinateRing →ₐ[ℚ] F :=
    IsFractionRing.liftAlgHom (K := FractionRing MinimumTableCoordinateRing) hg
  exact e.comp minimumTableCoordinateFunctionField.symm.toAlgHom















end FourCubes.Minimum


