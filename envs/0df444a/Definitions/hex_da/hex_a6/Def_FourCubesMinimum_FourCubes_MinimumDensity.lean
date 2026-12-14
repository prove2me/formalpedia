-- Prove2me | Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
-- name    : FourCubesMinimum_FourCubes_MinimumDensity
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:54:30.030687+00:00
-- url     : https://prove2.me/theorems/daa6b5b0-845b-5a1a-a1fc-d05438c405c6
-- title:
--   Box density, primitive values and component hits
-- statement:
--   Defines the centered integer boxes in the fifteen test variables and their filtered counts, zero and positive lower box density, and primitivity meaning that no prime divides all four coordinates. Packages the positive coprime-value density assertion and the condition that an integral point on a source component maps to the rational gcd table.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumDensity.lean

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
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Interval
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
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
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
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator

set_option autoImplicit false



namespace FourCubes.Minimum

open MvPolynomial

/-- The centered integer box of radius `N` in the ordinary test variables. -/
noncomputable def minimumIntegerBox (N : ℕ) : Finset (TestVariable → ℤ) := by
  classical
  exact Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)



noncomputable def minimumBoxCount (S : (TestVariable → ℤ) → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((minimumIntegerBox N).filter S).card

/-- A vanishing proportion in the centered integer boxes. -/
def MinimumZeroBoxDensity (S : (TestVariable → ℤ) → Prop) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (minimumBoxCount S N : ℚ) ≤ ε * (minimumIntegerBox N).card

/-- A positive lower proportion in the centered integer boxes. -/
def MinimumPositiveBoxDensity (S : (TestVariable → ℤ) → Prop) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    δ * (minimumIntegerBox N).card ≤ (minimumBoxCount S N : ℚ)













/-- An integer value is primitive when every rational prime misses a coordinate. -/
def minimumPrimePrimitive (v : Fin 4 → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ v j

/-- The needed positive lower density consequence of the coprime-value theorem
for integral polynomial tuples with no common rational factor or fixed prime. -/
def MinimumCoprimeValueDensity : Prop :=
  ∀ H : Fin 4 → MvPolynomial TestVariable ℤ,
    (∀ j, H j ≠ 0) →
    (∀ p : MinimumOrdinaryPolynomial,
      (∀ j, p ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit p) →
    (∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s) →
    MinimumPositiveBoxDensity (fun s => minimumPrimePrimitive (fun j => (H j).eval s))






/-- Testing whether an integer point in a source component hits the ordinary
rational table. -/
def minimumComponentHit {n : ℕ} (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) (s : TestVariable → ℤ) : Prop :=
  ∃ t : Fin n → ℤ, P ≤ RingHom.ker (eval (fun i => (t i : ℚ))) ∧
    ∀ i : Fin 11 × Bool, (a i).eval (fun j => (t j : ℚ)) =
      (minimumTestRationalTable i.1 i.2).eval (fun j => (s j : ℚ))













end FourCubes.Minimum


