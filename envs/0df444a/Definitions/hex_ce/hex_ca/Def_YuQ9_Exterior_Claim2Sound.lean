-- Prove2me | Definitions.hex_ce.hex_ca.Def_YuQ9_Exterior_Claim2Sound
-- name    : YuQ9_Exterior_Claim2Sound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T19:25:04.191227+00:00
-- url     : https://prove2.me/theorems/cecaf8a8-1c0c-53a7-9d1b-b3c2633ebc4c
-- title:
--   YuQ9.Exterior.Claim2Sound: verbatim lift of upstream YuQ9/Exterior/Claim2Sound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Exterior/Claim2Sound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 28 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
import Definitions.hex_0f.hex_65.Def_YuQ9_Exterior_Claim2Eval
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim2Sound`: `p = 8` Hypercontractivity, Hölder, and `Claim2Eval` Soundness

Helper module for `YuQ9.Exterior.Claim2`:
1. Classical Bonami–Beckner `(2 → 8)` hypercontractivity (`hypercontractive_eight` and
   `hypercontractive_eight_level`) extending `QStab.hypercontractive_{four,six}`.
2. Self-contained Hölder inequality `abs_E_mul_pow_le` for even exponents and uniform interval
   partition lemma `exists_fin_interval`.
3. Real soundness (`reg1_bounds`, `reg2_bounds`, `total_lt_36_of_Ioc`) of the pure-kernel
   `Ball96Ext` checks in `YuQ9.Exterior.Claim2Eval`.
-/

namespace YuQ9.Exterior

open Finset
open YuHalf.Cert
open YuQ9.Exterior.Claim1Eval
open YuQ9.Exterior.Claim2Eval

/-! ## 1. Bonami–Beckner `(2 → 8)` Hypercontractivity -/

section HC8

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Elementary `L^4` cross-moment bound `E[u^3 w] ≤ P^3 Q` for `u, w ≥ 0` via AM–GM
`3 X^4 + Y^4 - 4 X^3 Y = (X - Y)^2 (3 X^2 + 2 X Y + Y^2) ≥ 0`. -/
private lemma E_cube_mul_le {u w : (α → Bool) → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : QStab.E (fun x => u x ^ 4) ≤ P ^ 4)
    (hw : QStab.E (fun x => w x ^ 4) ≤ Q ^ 4) :
    QStab.E (fun x => u x ^ 3 * w x) ≤ P ^ 3 * Q := by
  rcases hP.eq_or_lt with rfl | hPpos
  · have hz : ∀ x, u x = 0 := fun x => by
      have h4 := QStab.HC.eq_zero_of_E_nonpos (f := fun x => u x ^ 4)
        (fun y => pow_nonneg (hu0 y) 4) (by simpa using hu) x
      simpa using h4
    simp [hz, QStab.E_const]
  rcases hQ.eq_or_lt with rfl | hQpos
  · have hz : ∀ x, w x = 0 := fun x => by
      have h4 := QStab.HC.eq_zero_of_E_nonpos (f := fun x => w x ^ 4)
        (fun y => pow_nonneg (hw0 y) 4) (by simpa using hw) x
      simpa using h4
    simp [hz, QStab.E_const]
  have key : ∀ x,
      4 * P * Q ^ 3 * (u x ^ 3 * w x) ≤ 3 * Q ^ 4 * u x ^ 4 + P ^ 4 * w x ^ 4 := by
    intro x
    set X := Q * u x
    set Y := P * w x
    have hX : 0 ≤ X := mul_nonneg hQ (hu0 x)
    have hY : 0 ≤ Y := mul_nonneg hP (hw0 x)
    have hfac : 0 ≤ (X - Y) ^ 2 * (3 * X ^ 2 + 2 * X * Y + Y ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    have hid : 3 * Q ^ 4 * u x ^ 4 + P ^ 4 * w x ^ 4 - 4 * P * Q ^ 3 * (u x ^ 3 * w x) =
        (X - Y) ^ 2 * (3 * X ^ 2 + 2 * X * Y + Y ^ 2) := by
      simp only [X, Y]; ring
    linarith
  have h1 := QStab.E_mono key
  rw [QStab.E_smul, QStab.E_add, QStab.E_smul, QStab.E_smul] at h1
  have h2 : 4 * P * Q ^ 3 * QStab.E (fun x => u x ^ 3 * w x) ≤ 4 * P * Q ^ 3 * (P ^ 3 * Q) := by
    have h3 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 3 * Q ^ 4)
    have h4 := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ P ^ 4)
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- `E[u^2 w^2] ≤ P^2 Q^2` via Cauchy–Schwarz (`QStab.HC.E_mul_sq_le`). -/
private lemma E_sq_mul_sq_le {u w : (α → Bool) → ℝ}
    {P Q : ℝ}
    (hu : QStab.E (fun x => u x ^ 4) ≤ P ^ 4)
    (hw : QStab.E (fun x => w x ^ 4) ≤ Q ^ 4) :
    QStab.E (fun x => u x ^ 2 * w x ^ 2) ≤ P ^ 2 * Q ^ 2 := by
  have hcs := QStab.HC.E_mul_sq_le (fun x => u x ^ 2) (fun x => w x ^ 2)
  have hu' : QStab.E (fun x => (u x ^ 2) ^ 2) ≤ P ^ 4 := by
    convert hu using 1; congr 1; funext x; ring
  have hw' : QStab.E (fun x => (w x ^ 2) ^ 2) ≤ Q ^ 4 := by
    convert hw using 1; congr 1; funext x; ring
  have hsq : QStab.E (fun x => u x ^ 2 * w x ^ 2) ^ 2 ≤ (P ^ 2 * Q ^ 2) ^ 2 := by
    calc QStab.E (fun x => u x ^ 2 * w x ^ 2) ^ 2
        ≤ QStab.E (fun x => (u x ^ 2) ^ 2) * QStab.E (fun x => (w x ^ 2) ^ 2) := hcs
      _ ≤ P ^ 4 * Q ^ 4 := mul_le_mul hu' hw'
            (QStab.HC.E_nonneg_of fun x => sq_nonneg _) (by positivity)
      _ = (P ^ 2 * Q ^ 2) ^ 2 := by ring
  nlinarith [mul_nonneg (sq_nonneg P) (sq_nonneg Q),
    QStab.HC.E_nonneg_of (fun x => mul_nonneg (sq_nonneg (u x)) (sq_nonneg (w x)))]

/-- Minkowski's inequality in `L^4`: `E[(u + w)^4] ≤ (P + Q)^4` for `u, w ≥ 0`. -/
private lemma E_add_pow_four_le {u w : (α → Bool) → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : QStab.E (fun x => u x ^ 4) ≤ P ^ 4)
    (hw : QStab.E (fun x => w x ^ 4) ≤ Q ^ 4) :
    QStab.E (fun x => (u x + w x) ^ 4) ≤ (P + Q) ^ 4 := by
  have hexp : QStab.E (fun x => (u x + w x) ^ 4) =
      QStab.E (fun x => u x ^ 4) + 4 * QStab.E (fun x => u x ^ 3 * w x) +
      6 * QStab.E (fun x => u x ^ 2 * w x ^ 2) + 4 * QStab.E (fun x => w x ^ 3 * u x) +
      QStab.E (fun x => w x ^ 4) := by
    rw [show (fun x => (u x + w x) ^ 4) =
        (fun x => u x ^ 4 + 4 * (u x ^ 3 * w x) + 6 * (u x ^ 2 * w x ^ 2) +
          4 * (w x ^ 3 * u x) + w x ^ 4) from funext fun x => by ring,
      QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
      QStab.E_smul, QStab.E_smul, QStab.E_smul]
  have h1 := E_cube_mul_le hu0 hw0 hP hQ hu hw
  have h2 := E_sq_mul_sq_le hu hw
  have h3 := E_cube_mul_le hw0 hu0 hQ hP hw hu
  rw [hexp]
  nlinarith

private lemma hc8_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 7)
    (ih : ∀ g : (α → Bool) → ℝ, QStab.E (fun x => QStab.T σ g x ^ 8) ≤ QStab.E (fun x => g x ^ 2) ^ 4)
    (h : (Option α → Bool) → ℝ) :
    QStab.E (fun x => QStab.T σ h x ^ 8) ≤ QStab.E (fun x => h x ^ 2) ^ 4 := by
  rw [QStab.HC.E_T_pow_option, QStab.HC.E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (QStab.HC.ocons true y) + h (QStab.HC.ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (QStab.HC.ocons true y) - h (QStab.HC.ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : QStab.E (fun x => (QStab.T σ a x ^ 2) ^ 4) ≤ QStab.E (fun x => a x ^ 2) ^ 4 := by
    rw [show (fun x => (QStab.T σ a x ^ 2) ^ 4) = (fun x => QStab.T σ a x ^ 8) from
      funext fun x => by ring]
    exact ih a
  have hB : QStab.E (fun x => (QStab.T σ b x ^ 2) ^ 4) ≤ QStab.E (fun x => b x ^ 2) ^ 4 := by
    rw [show (fun x => (QStab.T σ b x ^ 2) ^ 4) = (fun x => QStab.T σ b x ^ 8) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ QStab.E (fun x => (QStab.T σ a x ^ 2 + QStab.T σ b x ^ 2) ^ 4) := by
        apply QStab.E_mono
        intro x
        set A2 := QStab.T σ a x ^ 2
        set B2 := QStab.T σ b x ^ 2
        have hA2 : 0 ≤ A2 := sq_nonneg _
        have hB2 : 0 ≤ B2 := sq_nonneg _
        have hs2 : (σ ^ 2) ^ 2 ≤ 1 / 49 := by nlinarith
        have hs3 : (σ ^ 2) ^ 3 ≤ 1 / 343 := by nlinarith
        have hs4 : (σ ^ 2) ^ 4 ≤ 1 / 2401 := by nlinarith
        have hdiff : (A2 + B2) ^ 4 -
            ((QStab.T σ a x + σ * QStab.T σ b x) ^ 8 +
             (QStab.T σ a x - σ * QStab.T σ b x) ^ 8) / 2 =
            (4 - 28 * σ ^ 2) * (A2 ^ 3 * B2) +
            (6 - 70 * (σ ^ 2) ^ 2) * (A2 ^ 2 * B2 ^ 2) +
            (4 - 28 * (σ ^ 2) ^ 3) * (A2 * B2 ^ 3) +
            (1 - (σ ^ 2) ^ 4) * B2 ^ 4 := by
          simp only [A2, B2]; ring
        have hpos : 0 ≤ (4 - 28 * σ ^ 2) * (A2 ^ 3 * B2) +
            (6 - 70 * (σ ^ 2) ^ 2) * (A2 ^ 2 * B2 ^ 2) +
            (4 - 28 * (σ ^ 2) ^ 3) * (A2 * B2 ^ 3) +
            (1 - (σ ^ 2) ^ 4) * B2 ^ 4 := by
          have c1 : 0 ≤ 4 - 28 * σ ^ 2 := by linarith
          have c2 : 0 ≤ 6 - 70 * (σ ^ 2) ^ 2 := by linarith
          have c3 : 0 ≤ 4 - 28 * (σ ^ 2) ^ 3 := by linarith
          have c4 : 0 ≤ 1 - (σ ^ 2) ^ 4 := by linarith
          positivity
        linarith
    _ ≤ _ := E_add_pow_four_le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
          (QStab.HC.E_nonneg_of fun x => sq_nonneg _)
          (QStab.HC.E_nonneg_of fun x => sq_nonneg _) hA hB

/-- Bonami's `(2 → 8)` inequality `E (T_σ h)^8 ≤ (E h²)^4` for `σ² ≤ 1/7`. -/
theorem hypercontractive_eight {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 7)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → ℝ) :
    QStab.E (fun x => QStab.T σ h x ^ 8) ≤ QStab.E (fun x => h x ^ 2) ^ 4 := by
  revert h
  refine QStab.HC.cube_induction (P := fun β [Fintype β] [DecidableEq β] =>
    ∀ h : (β → Bool) → ℝ, QStab.E (fun x => QStab.T σ h x ^ 8) ≤ QStab.E (fun x => h x ^ 2) ^ 4)
    ?_ ?_ ?_ ι
  · intro β γ _ _ _ _ e hβ h
    have := hβ (fun y => h (y ∘ e.symm))
    rw [show (fun x => QStab.T σ (fun y => h (y ∘ e.symm)) x ^ 8) =
        (fun x => QStab.T σ h (x ∘ e.symm) ^ 8) from
      funext fun x => by rw [QStab.HC.T_comp_equiv e σ h x]] at this
    rwa [QStab.HC.E_comp_equiv e (fun z => QStab.T σ h z ^ 8),
         QStab.HC.E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro β _ _ _ h
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true), QStab.HC.E_of_isEmpty _ (fun _ => true),
        QStab.HC.T_of_isEmpty]
    ring_nf
    exact le_rfl
  · intro β _ _ ih h
    exact hc8_step hσ ih h

/-- Level-`≥ d` Bonami–Beckner `(2 → 8)` inequality: if `ĥ(S) = 0` for `|S| < d` and `7ρ² ≤ 1`,
then `E (T_ρ h)^8 ≤ (7ρ²)^{4d} (E h²)^4`. -/
theorem hypercontractive_eight_level {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 7 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → QStab.fc h S = 0) :
    QStab.E (fun x => QStab.T ρ h x ^ 8) ≤
      (7 * ρ ^ 2) ^ (4 * d) * QStab.E (fun x => h x ^ 2) ^ 4 := by
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 7 / 7) ^ 2 ≤ 1 / 7 := by rw [div_pow, hs7]; norm_num
  have hτ : (Real.sqrt 7 * ρ) ^ 2 = 7 * ρ ^ 2 := by rw [mul_pow, hs7]
  have hστ : Real.sqrt 7 / 7 * (Real.sqrt 7 * ρ) = ρ := by
    rw [show Real.sqrt 7 / 7 * (Real.sqrt 7 * ρ) = Real.sqrt 7 ^ 2 / 7 * ρ by ring, hs7]
    ring
  have hT : (fun x => QStab.T ρ h x ^ 8) =
      (fun x => QStab.T (Real.sqrt 7 / 7) (QStab.T (Real.sqrt 7 * ρ) h) x ^ 8) := by
    funext x; rw [QStab.HC.T_T, hστ]
  have h1 := hypercontractive_eight hσ ι (QStab.T (Real.sqrt 7 * ρ) h)
  have h2 := QStab.HC.E_T_sq_le_of_level (τ := Real.sqrt 7 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ QStab.E (fun x => QStab.T (Real.sqrt 7 * ρ) h x ^ 2) :=
    QStab.HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ QStab.E (fun x => QStab.T (Real.sqrt 7 * ρ) h x ^ 2) ^ 4 := h1
    _ ≤ ((7 * ρ ^ 2) ^ d * QStab.E (fun x => h x ^ 2)) ^ 4 := by gcongr
    _ = (7 * ρ ^ 2) ^ (4 * d) * QStab.E (fun x => h x ^ 2) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm d 4]

end HC8

/-! ## 2. Self-Contained Hölder Inequality and Interval Partition -/

lemma abs_E_le_E_abs {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    |QStab.E f| ≤ QStab.E (fun x => |f x|) := by
  unfold QStab.E
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin N) := by positivity
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le

/-- Self-contained Hölder inequality for even exponents `m = 2 k > 0`:
if `E[u^m] ≤ A^m` and `E[w^m] ≤ B^m`, then `|E[u^{m-j} w^j]| ≤ A^{m-j} B^j` for `j ≤ m`. -/
theorem abs_E_mul_pow_le {N : ℕ} {u w : (Fin N → Bool) → ℝ}
    {m j : ℕ} (hm_even : Even m) (hm_pos : 0 < m) (hjm : j ≤ m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : QStab.E (fun x => u x ^ m) ≤ A ^ m)
    (hw : QStab.E (fun x => w x ^ m) ≤ B ^ m) :
    |QStab.E (fun x => u x ^ (m - j) * w x ^ j)| ≤ A ^ (m - j) * B ^ j := by
  have habs_pow : ∀ (z : ℝ), |z| ^ m = z ^ m := fun z => by
    obtain ⟨k, rfl⟩ := hm_even
    rw [← two_mul, pow_mul, pow_mul, sq_abs]
  have hu_nn : ∀ x, 0 ≤ u x ^ m := fun x => by rw [← habs_pow]; positivity
  have hw_nn : ∀ x, 0 ≤ w x ^ m := fun x => by rw [← habs_pow]; positivity
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
  · simp only [Nat.sub_zero, pow_zero, mul_one]
    rw [abs_of_nonneg (QStab.HC.E_nonneg_of hu_nn)]
    exact hu
  rcases hjm.eq_or_lt with rfl | hj_lt
  · simp only [Nat.sub_self, pow_zero, one_mul]
    rw [abs_of_nonneg (QStab.HC.E_nonneg_of hw_nn)]
    exact hw
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hmj_pos : 0 < m - j := Nat.sub_pos_of_lt hj_lt
    have hu0 : ∀ x, u x = 0 := fun x => by
      have h := QStab.HC.eq_zero_of_E_nonpos hu_nn (by simpa [zero_pow hm_pos.ne'] using hu) x
      exact eq_zero_of_pow_eq_zero h
    have hfun : (fun x => u x ^ (m - j) * w x ^ j) = fun _ => (0 : ℝ) := by
      funext x; simp [hu0 x, zero_pow hmj_pos.ne']
    rw [hfun, QStab.E_const, abs_zero, zero_pow hmj_pos.ne', zero_mul]
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hw0 : ∀ x, w x = 0 := fun x => by
      have h := QStab.HC.eq_zero_of_E_nonpos hw_nn (by simpa [zero_pow hm_pos.ne'] using hw) x
      exact eq_zero_of_pow_eq_zero h
    have hfun : (fun x => u x ^ (m - j) * w x ^ j) = fun _ => (0 : ℝ) := by
      funext x; simp [hw0 x, zero_pow hj_pos.ne']
    rw [hfun, QStab.E_const, abs_zero, zero_pow hj_pos.ne', mul_zero]
  set p : ℝ := ((m - j : ℕ) : ℝ) / (m : ℝ)
  set q : ℝ := (j : ℝ) / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hp_nn : 0 ≤ p := by positivity
  have hq_nn : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by
    simp only [p, q, ← add_div]
    rw [← Nat.cast_add, Nat.sub_add_cancel hjm, div_self hmR.ne']
  have hpt : ∀ x, |u x ^ (m - j) * w x ^ j| / (A ^ (m - j) * B ^ j) ≤
      p * (u x ^ m / A ^ m) + q * (w x ^ m / B ^ m) := by
    intro x
    set a := |u x| / A
    set b := |w x| / B
    have ha_nn : 0 ≤ a := div_nonneg (abs_nonneg _) hA
    have hb_nn : 0 ≤ b := div_nonneg (abs_nonneg _) hB
    have ham := Real.geom_mean_le_arith_mean2_weighted hp_nn hq_nn
      (pow_nonneg ha_nn m) (pow_nonneg hb_nn m) hpq
    have ha_pow : (a ^ m) ^ p = a ^ (m - j) := by
      rw [← Real.rpow_natCast a m, ← Real.rpow_mul ha_nn]
      have hmp : (m : ℝ) * p = ((m - j : ℕ) : ℝ) := by
        simp only [p]; field_simp [hmR.ne']
      rw [hmp, Real.rpow_natCast]
    have hb_pow : (b ^ m) ^ q = b ^ j := by
      rw [← Real.rpow_natCast b m, ← Real.rpow_mul hb_nn]
      have hmq : (m : ℝ) * q = (j : ℝ) := by
        simp only [q]; field_simp [hmR.ne']
      rw [hmq, Real.rpow_natCast]
    rw [ha_pow, hb_pow] at ham
    have hlhs : |u x ^ (m - j) * w x ^ j| / (A ^ (m - j) * B ^ j) = a ^ (m - j) * b ^ j := by
      rw [abs_mul, abs_pow, abs_pow]
      simp only [a, b, div_pow]; ring
    have ha_eq : a ^ m = u x ^ m / A ^ m := by simp only [a, div_pow, habs_pow]
    have hb_eq : b ^ m = w x ^ m / B ^ m := by simp only [b, div_pow, habs_pow]
    rw [hlhs, ← ha_eq, ← hb_eq]
    exact ham
  have hAB_pos : 0 < A ^ (m - j) * B ^ j := by positivity
  have hE_le : QStab.E (fun x => |u x ^ (m - j) * w x ^ j|) / (A ^ (m - j) * B ^ j) ≤ 1 := by
    calc QStab.E (fun x => |u x ^ (m - j) * w x ^ j|) / (A ^ (m - j) * B ^ j)
        = QStab.E (fun x => |u x ^ (m - j) * w x ^ j| / (A ^ (m - j) * B ^ j)) := by
          simp only [div_eq_mul_inv, mul_comm _ ((A ^ (m - j) * B ^ j)⁻¹), ← QStab.E_smul]
      _ ≤ QStab.E (fun x => p * (u x ^ m / A ^ m) + q * (w x ^ m / B ^ m)) := QStab.E_mono hpt
      _ = p * (QStab.E (fun x => u x ^ m) / A ^ m) + q * (QStab.E (fun x => w x ^ m) / B ^ m) := by
          rw [QStab.E_add, QStab.E_smul, QStab.E_smul]
          simp only [div_eq_mul_inv, mul_comm _ ((A ^ m)⁻¹), mul_comm _ ((B ^ m)⁻¹), QStab.E_smul]
      _ ≤ p * 1 + q * 1 := by
          have h1 : QStab.E (fun x => u x ^ m) / A ^ m ≤ 1 := (div_le_one (by positivity)).mpr hu
          have h2 : QStab.E (fun x => w x ^ m) / B ^ m ≤ 1 := (div_le_one (by positivity)).mpr hw
          nlinarith
      _ = 1 := by linarith
  calc |QStab.E (fun x => u x ^ (m - j) * w x ^ j)|
      ≤ QStab.E (fun x => |u x ^ (m - j) * w x ^ j|) := abs_E_le_E_abs _
    _ ≤ A ^ (m - j) * B ^ j := (div_le_one hAB_pos).mp hE_le

/-- Partition `[0, 1]` into `n` uniform subintervals `[k/n, (k+1)/n]`. -/
lemma exists_fin_interval (n : ℕ) (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ k : Fin n, (k.val : ℝ) / n ≤ x ∧ x ≤ ((k.val + 1 : ℕ) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m := min (n - 1) (Nat.floor (x * n))
  have hm_lt : m < n := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)
  refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
  · change (m : ℝ) / n ≤ x
    rw [div_le_iff₀ hnR]
    calc (m : ℝ) ≤ (Nat.floor (x * n) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      _ ≤ x * n := Nat.floor_le (mul_nonneg h0 hnR.le)
  · change x ≤ ((m + 1 : ℕ) : ℝ) / n
    rw [le_div_iff₀ hnR]
    rcases le_total (Nat.floor (x * n)) (n - 1) with hle | hge
    · have hm_eq : m = Nat.floor (x * n) := min_eq_right hle
      rw [hm_eq, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (x * n)).le
    · have hm_eq : m = n - 1 := min_eq_left hge
      rw [hm_eq, Nat.sub_add_cancel hn]
      nlinarith

/-! ## 3. Soundness of `YuQ9.Exterior.Claim2Eval` -/

private lemma Bmem_four : Bmem B.four (4 : ℝ) := by
  intro _
  have hM : B.four.M = 2 ^ 192 + 4 * 2 ^ 96 := by decide
  have hR : B.four.R = 0 := rfl
  unfold Bin B.mid B.rad
  rw [hM, hR]; push_cast; norm_num

private lemma Bmem_five : Bmem B.five (5 : ℝ) := by
  intro _; unfold Bin B.five B.mid B.rad B.cO B.cS
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast; norm_num

private lemma Bmem_six : Bmem B.six (6 : ℝ) := by
  intro _; unfold Bin B.six B.mid B.rad B.cO B.cS
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast; norm_num

private lemma Bmem_eight : Bmem B.eight (8 : ℝ) := by
  intro _
  have hM : B.eight.M = 2 ^ 192 + 8 * 2 ^ 96 := by decide
  have hR : B.eight.R = 0 := rfl
  unfold Bin B.mid B.rad
  rw [hM, hR]; push_cast; norm_num

private lemma Bmem_sqrt2B : Bmem sqrt2B (Real.sqrt 2) := Bmem_sqrt Bmem_two
private lemma Bmem_sqrt15B : Bmem sqrt15B (Real.sqrt 15) := Bmem_sqrt (by simpa using Bmem_ofInt 15)
private lemma Bmem_sqrt105B : Bmem sqrt105B (Real.sqrt 105) := Bmem_sqrt (by simpa using Bmem_ofInt 105)
private lemma Bmem_sqrt945B : Bmem sqrt945B (Real.sqrt 945) := Bmem_sqrt (by simpa using Bmem_ofInt 945)
private lemma Bmem_sqrt10395B : Bmem sqrt10395B (Real.sqrt 10395) :=
  Bmem_sqrt (by simpa using Bmem_ofInt 10395)
private lemma Bmem_sqrt135135B : Bmem sqrt135135B (Real.sqrt 135135) :=
  Bmem_sqrt (by simpa using Bmem_ofInt 135135)

private def hornerIntR (x : ℝ) (cs : List Int) : ℝ :=
  cs.foldl (fun acc (c : Int) => acc * x + (c : ℝ)) 0

private def hornerBR (x : ℝ) (cs : List ℝ) : ℝ :=
  cs.foldl (fun acc c => acc * x + c) 0

private lemma Bmem_foldl_hornerInt {xB : B} {x : ℝ} (hx : Bmem xB x)
    (cs : List Int) (accB : B) (acc : ℝ) (hacc : Bmem accB acc) :
    Bmem (cs.foldl (fun a c => B.add (B.mul a xB) (B.ofInt c)) accB)
         (cs.foldl (fun a (c : Int) => a * x + (c : ℝ)) acc) := by
  induction cs generalizing accB acc with
  | nil => exact hacc
  | cons c cs ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (Bmem_add (Bmem_mul hacc hx) (Bmem_ofInt c))

private lemma Bmem_hornerInt {xB : B} {x : ℝ} (hx : Bmem xB x) (cs : List Int) :
    Bmem (hornerInt xB cs) (hornerIntR x cs) :=
  Bmem_foldl_hornerInt hx cs B.zero 0 Bmem_zero

private lemma Bmem_foldl_hornerB {xB : B} {x : ℝ} (hx : Bmem xB x)
    {csB : List B} {cs : List ℝ} (hcs : List.Forall₂ Bmem csB cs)
    (accB : B) (acc : ℝ) (hacc : Bmem accB acc) :
    Bmem (csB.foldl (fun a c => B.add (B.mul a xB) c) accB)
         (cs.foldl (fun a c => a * x + c) acc) := by
  induction hcs generalizing accB acc with
  | nil => simpa only [List.foldl_nil] using hacc
  | cons hc _ ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (Bmem_add (Bmem_mul hacc hx) hc)

private lemma Bmem_hornerB {xB : B} {x : ℝ} (hx : Bmem xB x)
    {csB : List B} {cs : List ℝ} (hcs : List.Forall₂ Bmem csB cs) :
    Bmem (hornerB xB csB) (hornerBR x cs) :=
  Bmem_foldl_hornerB hx hcs B.zero 0 Bmem_zero

/-- Exact real linear-moment upper bounds `E[L^m]_ub(b, v)`. -/
def ub4R (b v : ℝ) : ℝ := b ^ 4 + 6 * b ^ 2 * v + 3 * v ^ 2
def ub6R (b v : ℝ) : ℝ := b ^ 6 + 15 * b ^ 4 * v + 45 * b ^ 2 * v ^ 2 + 15 * v ^ 3
def ub8R (b v : ℝ) : ℝ :=
  b ^ 8 + 28 * b ^ 6 * v + 210 * b ^ 4 * v ^ 2 + 420 * b ^ 2 * v ^ 3 + 105 * v ^ 4

/-- Exact real `j = 1` cross-term numerators `M_m(b, v)`. -/
noncomputable def M4NumR (b v : ℝ) : ℝ :=
  3 * b * Real.sqrt 2 * v + Real.sqrt 15 * (v * Real.sqrt v)

noncomputable def M6NumR (b v : ℝ) : ℝ :=
  10 * b ^ 3 * Real.sqrt 2 * v + 10 * b ^ 2 * Real.sqrt 15 * (v * Real.sqrt v) +
  5 * b * Real.sqrt 105 * v ^ 2 + Real.sqrt 945 * (v ^ 2 * Real.sqrt v)

noncomputable def M8NumR (b v : ℝ) : ℝ :=
  21 * b ^ 5 * Real.sqrt 2 * v + 35 * b ^ 4 * Real.sqrt 15 * (v * Real.sqrt v) +
  35 * b ^ 3 * Real.sqrt 105 * v ^ 2 + 21 * b ^ 2 * Real.sqrt 945 * (v ^ 2 * Real.sqrt v) +
  7 * b * Real.sqrt 10395 * v ^ 3 + Real.sqrt 135135 * (v ^ 3 * Real.sqrt v)

private lemma Bmem_quotPoly4B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : eta ≠ 0) :
    Bmem (quotPoly4B eB tB) ((ub4R (1 - eta) (t * eta) - 1) / eta) := by
  have h := Bmem_hornerB he (List.Forall₂.cons Bmem_one
    (List.Forall₂.cons (Bmem_hornerInt ht [6, -4])
    (List.Forall₂.cons (Bmem_hornerInt ht [3, -12, 6])
    (List.Forall₂.cons (Bmem_hornerInt ht [6, -4]) List.Forall₂.nil))))
  have heq : hornerBR eta [1, hornerIntR t [6, -4], hornerIntR t [3, -12, 6],
      hornerIntR t [6, -4]] = (ub4R (1 - eta) (t * eta) - 1) / eta := by
    rw [eq_div_iff hη]; simp [hornerBR, hornerIntR, ub4R]; ring
  rwa [heq] at h

private lemma Bmem_quotPoly6B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : eta ≠ 0) :
    Bmem (quotPoly6B eB tB) ((ub6R (1 - eta) (t * eta) - 1) / eta) := by
  have h := Bmem_hornerB he (List.Forall₂.cons Bmem_one
    (List.Forall₂.cons (Bmem_hornerInt ht [15, -6])
    (List.Forall₂.cons (Bmem_hornerInt ht [45, -60, 15])
    (List.Forall₂.cons (Bmem_hornerInt ht [15, -90, 90, -20])
    (List.Forall₂.cons (Bmem_hornerInt ht [45, -60, 15])
    (List.Forall₂.cons (Bmem_hornerInt ht [15, -6]) List.Forall₂.nil))))))
  have heq : hornerBR eta [1, hornerIntR t [15, -6], hornerIntR t [45, -60, 15],
      hornerIntR t [15, -90, 90, -20], hornerIntR t [45, -60, 15],
      hornerIntR t [15, -6]] = (ub6R (1 - eta) (t * eta) - 1) / eta := by
    rw [eq_div_iff hη]; simp [hornerBR, hornerIntR, ub6R]; ring
  rwa [heq] at h

private lemma Bmem_quotPoly8B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : eta ≠ 0) :
    Bmem (quotPoly8B eB tB) ((ub8R (1 - eta) (t * eta) - 1) / eta) := by
  have h := Bmem_hornerB he (List.Forall₂.cons Bmem_one
    (List.Forall₂.cons (Bmem_hornerInt ht [28, -8])
    (List.Forall₂.cons (Bmem_hornerInt ht [210, -168, 28])
    (List.Forall₂.cons (Bmem_hornerInt ht [420, -840, 420, -56])
    (List.Forall₂.cons (Bmem_hornerInt ht [105, -840, 1260, -560, 70])
    (List.Forall₂.cons (Bmem_hornerInt ht [420, -840, 420, -56])
    (List.Forall₂.cons (Bmem_hornerInt ht [210, -168, 28])
    (List.Forall₂.cons (Bmem_hornerInt ht [28, -8]) List.Forall₂.nil))))))))
  have heq : hornerBR eta [1, hornerIntR t [28, -8], hornerIntR t [210, -168, 28],
      hornerIntR t [420, -840, 420, -56], hornerIntR t [105, -840, 1260, -560, 70],
      hornerIntR t [420, -840, 420, -56], hornerIntR t [210, -168, 28],
      hornerIntR t [28, -8]] = (ub8R (1 - eta) (t * eta) - 1) / eta := by
    rw [eq_div_iff hη]; simp [hornerBR, hornerIntR, ub8R]; ring
  rwa [heq] at h

private lemma Bmem_M4Reg1B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : 0 < eta) (ht0 : 0 ≤ t) (hd : 0 < 2 - t - eta) :
    Bmem (M4Reg1B eB tB) (M4NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta))) := by
  have hb := Bmem_sub Bmem_one he
  have hse := Bmem_sqrtNonneg he
  have hst := Bmem_sqrtNonneg ht
  have hsd := Bmem_sqrt (Bmem_sub (Bmem_sub Bmem_two ht) he)
  have ht2 := Bmem_mul (Bmem_mul (Bmem_mul Bmem_three hb) Bmem_sqrt2B) (Bmem_mul ht hse)
  have ht3 := Bmem_mul Bmem_sqrt15B (Bmem_mul (Bmem_mul ht hst) he)
  have hdiv := Bmem_div (Bmem_add ht2 ht3) hsd
  have heq : (3 * (1 - eta) * Real.sqrt 2 * (t * Real.sqrt eta) +
      Real.sqrt 15 * (t * Real.sqrt t * eta)) / Real.sqrt (2 - t - eta) =
      M4NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta)) := by
    have hsqe : Real.sqrt eta ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsqd : Real.sqrt (2 - t - eta) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hsq : Real.sqrt eta ^ 2 = eta := Real.sq_sqrt hη.le
    unfold M4NumR
    rw [Real.sqrt_mul hη.le, Real.sqrt_mul ht0, div_eq_div_iff hsqd (mul_ne_zero hsqe hsqd)]
    linear_combination (3 * (1 - eta) * Real.sqrt 2 * t * Real.sqrt (2 - t - eta)) * hsq
  simpa only [M4Reg1B, heq] using hdiv

private lemma Bmem_M6Reg1B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : 0 < eta) (ht0 : 0 ≤ t) (hd : 0 < 2 - t - eta) :
    Bmem (M6Reg1B eB tB) (M6NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta))) := by
  have hb := Bmem_sub Bmem_one he
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hse := Bmem_sqrtNonneg he
  have hst := Bmem_sqrtNonneg ht
  have ht2 := Bmem_sq ht
  have he2 := Bmem_sq he
  have hsd := Bmem_sqrt (Bmem_sub (Bmem_sub Bmem_two ht) he)
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb3) Bmem_sqrt2B) (Bmem_mul ht hse)
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb2) Bmem_sqrt15B) (Bmem_mul (Bmem_mul ht hst) he)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul Bmem_five hb) Bmem_sqrt105B) (Bmem_mul ht2 (Bmem_mul he hse))
  have hs5 := Bmem_mul Bmem_sqrt945B (Bmem_mul (Bmem_mul ht2 hst) he2)
  have hdiv := Bmem_div (Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5) hsd
  have heq : (10 * ((1 - eta) ^ 2 * (1 - eta)) * Real.sqrt 2 * (t * Real.sqrt eta) +
      10 * (1 - eta) ^ 2 * Real.sqrt 15 * (t * Real.sqrt t * eta) +
      5 * (1 - eta) * Real.sqrt 105 * (t ^ 2 * (eta * Real.sqrt eta)) +
      Real.sqrt 945 * (t ^ 2 * Real.sqrt t * eta ^ 2)) / Real.sqrt (2 - t - eta) =
      M6NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta)) := by
    have hsqe : Real.sqrt eta ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsqd : Real.sqrt (2 - t - eta) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hsq : Real.sqrt eta ^ 2 = eta := Real.sq_sqrt hη.le
    unfold M6NumR
    rw [Real.sqrt_mul hη.le, Real.sqrt_mul ht0, div_eq_div_iff hsqd (mul_ne_zero hsqe hsqd)]
    linear_combination
      (10 * (1 - eta) ^ 3 * Real.sqrt 2 * t * Real.sqrt (2 - t - eta) +
       5 * (1 - eta) * Real.sqrt 105 * t ^ 2 * eta * Real.sqrt (2 - t - eta)) * hsq
  simpa only [M6Reg1B, heq] using hdiv

private lemma Bmem_M8Reg1B {eB tB : B} {eta t : ℝ} (he : Bmem eB eta) (ht : Bmem tB t)
    (hη : 0 < eta) (ht0 : 0 ≤ t) (hd : 0 < 2 - t - eta) :
    Bmem (M8Reg1B eB tB) (M8NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta))) := by
  have hb := Bmem_sub Bmem_one he
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hb4 := Bmem_sq hb2
  have hb5 := Bmem_mul hb4 hb
  have hse := Bmem_sqrtNonneg he
  have hst := Bmem_sqrtNonneg ht
  have ht2 := Bmem_sq ht
  have ht3 := Bmem_mul ht2 ht
  have he2 := Bmem_sq he
  have he3 := Bmem_mul he2 he
  have hsd := Bmem_sqrt (Bmem_sub (Bmem_sub Bmem_two ht) he)
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb5) Bmem_sqrt2B) (Bmem_mul ht hse)
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb4) Bmem_sqrt15B) (Bmem_mul (Bmem_mul ht hst) he)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb3) Bmem_sqrt105B) (Bmem_mul ht2 (Bmem_mul he hse))
  have hs5 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb2) Bmem_sqrt945B) (Bmem_mul (Bmem_mul ht2 hst) he2)
  have hs6 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 7) hb) Bmem_sqrt10395B) (Bmem_mul ht3 (Bmem_mul he2 hse))
  have hs7 := Bmem_mul Bmem_sqrt135135B (Bmem_mul (Bmem_mul ht3 hst) he3)
  have hdiv := Bmem_div (Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5) hs6) hs7) hsd
  have heq : (21 * (((1 - eta) ^ 2) ^ 2 * (1 - eta)) * Real.sqrt 2 * (t * Real.sqrt eta) +
      35 * ((1 - eta) ^ 2) ^ 2 * Real.sqrt 15 * (t * Real.sqrt t * eta) +
      35 * ((1 - eta) ^ 2 * (1 - eta)) * Real.sqrt 105 * (t ^ 2 * (eta * Real.sqrt eta)) +
      21 * (1 - eta) ^ 2 * Real.sqrt 945 * (t ^ 2 * Real.sqrt t * eta ^ 2) +
      7 * (1 - eta) * Real.sqrt 10395 * (t ^ 2 * t * (eta ^ 2 * Real.sqrt eta)) +
      Real.sqrt 135135 * (t ^ 2 * t * Real.sqrt t * (eta ^ 2 * eta))) / Real.sqrt (2 - t - eta) =
      M8NumR (1 - eta) (t * eta) / Real.sqrt (eta * (2 - t - eta)) := by
    have hsqe : Real.sqrt eta ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsqd : Real.sqrt (2 - t - eta) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hsq : Real.sqrt eta ^ 2 = eta := Real.sq_sqrt hη.le
    unfold M8NumR
    rw [Real.sqrt_mul hη.le, Real.sqrt_mul ht0, div_eq_div_iff hsqd (mul_ne_zero hsqe hsqd)]
    linear_combination
      (21 * (1 - eta) ^ 5 * Real.sqrt 2 * t * Real.sqrt (2 - t - eta) +
       35 * (1 - eta) ^ 3 * Real.sqrt 105 * t ^ 2 * eta * Real.sqrt (2 - t - eta) +
       7 * (1 - eta) * Real.sqrt 10395 * t ^ 3 * eta ^ 2 * Real.sqrt (2 - t - eta)) * hsq
  simpa only [M8Reg1B, heq] using hdiv

private lemma Bmem_ub4B {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (ub4B bB vB) (ub4R b v) := by
  have hb2 := Bmem_sq hb
  have h := Bmem_add (Bmem_add (Bmem_sq hb2) (Bmem_mul (Bmem_mul Bmem_six hb2) hv))
                     (Bmem_mul Bmem_three (Bmem_sq hv))
  have heq : (b ^ 2) ^ 2 + 6 * b ^ 2 * v + 3 * v ^ 2 = ub4R b v := by unfold ub4R; ring
  simpa only [ub4B, heq] using h

private lemma Bmem_ub6B {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (ub6B bB vB) (ub6R b v) := by
  have hb2 := Bmem_sq hb
  have hb4 := Bmem_sq hb2
  have hb6 := Bmem_mul hb4 hb2
  have hv2 := Bmem_sq hv
  have hv3 := Bmem_mul hv2 hv
  have h := Bmem_add (Bmem_add (Bmem_add hb6 (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 15) hb4) hv))
                               (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 45) hb2) hv2))
                     (Bmem_mul (by simpa using Bmem_ofInt 15) hv3)
  have heq : (b ^ 2) ^ 2 * b ^ 2 + 15 * (b ^ 2) ^ 2 * v + 45 * b ^ 2 * v ^ 2 + 15 * (v ^ 2 * v) =
      ub6R b v := by unfold ub6R; ring
  simpa only [ub6B, heq] using h

private lemma Bmem_ub8B {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (ub8B bB vB) (ub8R b v) := by
  have hb2 := Bmem_sq hb
  have hb4 := Bmem_sq hb2
  have hb6 := Bmem_mul hb4 hb2
  have hb8 := Bmem_sq hb4
  have hv2 := Bmem_sq hv
  have hv3 := Bmem_mul hv2 hv
  have hv4 := Bmem_sq hv2
  have h := Bmem_add (Bmem_add (Bmem_add (Bmem_add hb8
              (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 28) hb6) hv))
              (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 210) hb4) hv2))
              (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 420) hb2) hv3))
              (Bmem_mul (by simpa using Bmem_ofInt 105) hv4)
  have heq : ((b ^ 2) ^ 2) ^ 2 + 28 * ((b ^ 2) ^ 2 * b ^ 2) * v + 210 * (b ^ 2) ^ 2 * v ^ 2 +
      420 * b ^ 2 * (v ^ 2 * v) + 105 * (v ^ 2) ^ 2 = ub8R b v := by unfold ub8R; ring
  simpa only [ub8B, heq] using h

private lemma Bmem_M4NumB {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (M4NumB bB vB) (M4NumR b v) := by
  have hsv := Bmem_sqrtNonneg hv
  have h := Bmem_add (Bmem_mul (Bmem_mul (Bmem_mul Bmem_three hb) Bmem_sqrt2B) hv)
                     (Bmem_mul Bmem_sqrt15B (Bmem_mul hv hsv))
  simpa only [M4NumB, M4NumR] using h

private lemma Bmem_M6NumB {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (M6NumB bB vB) (M6NumR b v) := by
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hsv := Bmem_sqrtNonneg hv
  have hv2 := Bmem_sq hv
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb3) Bmem_sqrt2B) hv
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 10) hb2) Bmem_sqrt15B) (Bmem_mul hv hsv)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul Bmem_five hb) Bmem_sqrt105B) hv2
  have hs5 := Bmem_mul Bmem_sqrt945B (Bmem_mul hv2 hsv)
  have h := Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5
  have heq : 10 * (b ^ 2 * b) * Real.sqrt 2 * v + 10 * b ^ 2 * Real.sqrt 15 * (v * Real.sqrt v) +
      5 * b * Real.sqrt 105 * v ^ 2 + Real.sqrt 945 * (v ^ 2 * Real.sqrt v) = M6NumR b v := by
    unfold M6NumR; ring
  simpa only [M6NumB, heq] using h

private lemma Bmem_M8NumB {bB vB : B} {b v : ℝ} (hb : Bmem bB b) (hv : Bmem vB v) :
    Bmem (M8NumB bB vB) (M8NumR b v) := by
  have hb2 := Bmem_sq hb
  have hb3 := Bmem_mul hb2 hb
  have hb4 := Bmem_sq hb2
  have hb5 := Bmem_mul hb4 hb
  have hsv := Bmem_sqrtNonneg hv
  have hv2 := Bmem_sq hv
  have hv3 := Bmem_mul hv2 hv
  have hs2 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb5) Bmem_sqrt2B) hv
  have hs3 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb4) Bmem_sqrt15B) (Bmem_mul hv hsv)
  have hs4 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 35) hb3) Bmem_sqrt105B) hv2
  have hs5 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 21) hb2) Bmem_sqrt945B) (Bmem_mul hv2 hsv)
  have hs6 := Bmem_mul (Bmem_mul (Bmem_mul (by simpa using Bmem_ofInt 7) hb) Bmem_sqrt10395B) hv3
  have hs7 := Bmem_mul Bmem_sqrt135135B (Bmem_mul hv3 hsv)
  have h := Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add hs2 hs3) hs4) hs5) hs6) hs7
  have heq : 21 * ((b ^ 2) ^ 2 * b) * Real.sqrt 2 * v +
      35 * (b ^ 2) ^ 2 * Real.sqrt 15 * (v * Real.sqrt v) +
      35 * (b ^ 2 * b) * Real.sqrt 105 * v ^ 2 +
      21 * b ^ 2 * Real.sqrt 945 * (v ^ 2 * Real.sqrt v) +
      7 * b * Real.sqrt 10395 * (v ^ 2 * v) +
      Real.sqrt 135135 * (v ^ 2 * v * Real.sqrt v) = M8NumR b v := by
    unfold M8NumR; ring
  simpa only [M8NumB, heq] using h

private lemma Bmem_hull_of_Icc {a b : B} {x y z : ℝ} (ha : Bmem a x) (hb : Bmem b y)
    (hxy : x ≤ y) (hxz : x ≤ z) (hzy : z ≤ y) : Bmem (B.hull a b) z := by
  refine Bmem_hull ha hb ?_
  rw [min_eq_left hxy, max_eq_right hxy]
  exact ⟨hxz, hzy⟩

/-- Uniform certified bounds `(K_m, M_m)` on Region 1 (`β ∈ [1/2, 1)`, `v ∈ [0, 1 - β]`). -/
theorem reg1_bounds {b v : ℝ} (hb_lo : 1 / 2 ≤ b) (hb_lt : b < 1)
    (hv_nn : 0 ≤ v) (hbv : b + v ≤ 1) :
    let e := 1 - b ^ 2 - v
    (ub4R b v - 1) / e ≤ (K4Cap : ℝ) ∧
    (ub6R b v - 1) / e ≤ (K6Cap : ℝ) ∧
    (ub8R b v - 1) / e ≤ (K8Cap : ℝ) ∧
    M4NumR b v / Real.sqrt e ≤ (M4Cap : ℝ) ∧
    M6NumR b v / Real.sqrt e ≤ (M6Cap : ℝ) ∧
    M8NumR b v / Real.sqrt e ≤ (M8Cap : ℝ) := by
  intro e
  set eta := 1 - b
  have hη_pos : 0 < eta := by simp only [eta]; linarith
  have hη_le : eta ≤ 1 / 2 := by simp only [eta]; linarith
  set t := v / eta
  have ht_nn : 0 ≤ t := div_nonneg hv_nn hη_pos.le
  have ht_le : t ≤ 1 := (div_le_one hη_pos).mpr (by simp only [eta]; linarith)
  have hv_eq : v = t * eta := by simp only [t]; field_simp [hη_pos.ne']
  have hb_eq : b = 1 - eta := by simp only [eta]; ring
  have hd_pos : 0 < 2 - t - eta := by linarith
  have he_eq : e = eta * (2 - t - eta) := by simp only [e, hb_eq, hv_eq]; ring
  obtain ⟨ie, hie_lo, hie_hi⟩ := exists_fin_interval 8 (by decide)
    (show 0 ≤ 2 * eta by linarith) (show 2 * eta ≤ 1 by linarith)
  obtain ⟨it, hit_lo, hit_hi⟩ := exists_fin_interval 8 (by decide) ht_nn ht_le
  have hη_lo : (ie.val : ℝ) / 16 ≤ eta := by push_cast at hie_lo ⊢; linarith
  have hη_hi : eta ≤ ((ie.val + 1 : ℕ) : ℝ) / 16 := by push_cast at hie_hi ⊢; linarith
  have heB : Bmem (B.hull (B.ofRat (Int.ofNat ie.val) 16) (B.ofRat (Int.ofNat (ie.val + 1)) 16)) eta :=
    Bmem_hull_of_Icc (by simpa using Bmem_ofRat (Int.ofNat ie.val) 16)
      (by simpa using Bmem_ofRat (Int.ofNat (ie.val + 1)) 16)
      (by push_cast; linarith) hη_lo hη_hi
  have htB : Bmem (B.hull (B.ofRat (Int.ofNat it.val) 8) (B.ofRat (Int.ofNat (it.val + 1)) 8)) t :=
    Bmem_hull_of_Icc (by simpa using Bmem_ofRat (Int.ofNat it.val) 8)
      (by simpa using Bmem_ofRat (Int.ofNat (it.val + 1)) 8)
      (by push_cast; linarith) hit_lo hit_hi
  have hdenomB := Bmem_sub (Bmem_sub Bmem_two htB) heB
  have hok := checkReg1_ok ie it
  unfold checkReg1Box at hok
  dsimp only [] at hok
  obtain ⟨hk4, h1⟩ := band_eq_true_iff.mp hok
  obtain ⟨hk6, h2⟩ := band_eq_true_iff.mp h1
  obtain ⟨hk8, h3⟩ := band_eq_true_iff.mp h2
  obtain ⟨hm4, h4⟩ := band_eq_true_iff.mp h3
  obtain ⟨hm6, hm8⟩ := band_eq_true_iff.mp h4
  have hdiv_eq : ∀ u : ℝ, (u - 1) / eta / (2 - t - eta) = (u - 1) / (eta * (2 - t - eta)) :=
    fun u => by rw [div_div]
  rw [hb_eq, hv_eq, he_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdiv_eq]
    exact B.le_sound hk4 (Bmem_div (Bmem_quotPoly4B heB htB hη_pos.ne') hdenomB)
      (by simpa using Bmem_ofInt (Int.ofNat K4Cap))
  · rw [← hdiv_eq]
    exact B.le_sound hk6 (Bmem_div (Bmem_quotPoly6B heB htB hη_pos.ne') hdenomB)
      (by simpa using Bmem_ofInt (Int.ofNat K6Cap))
  · rw [← hdiv_eq]
    exact B.le_sound hk8 (Bmem_div (Bmem_quotPoly8B heB htB hη_pos.ne') hdenomB)
      (by simpa using Bmem_ofInt (Int.ofNat K8Cap))
  · exact B.le_sound hm4 (Bmem_M4Reg1B heB htB hη_pos ht_nn hd_pos)
      (by simpa using Bmem_ofInt (Int.ofNat M4Cap))
  · exact B.le_sound hm6 (Bmem_M6Reg1B heB htB hη_pos ht_nn hd_pos)
      (by simpa using Bmem_ofInt (Int.ofNat M6Cap))
  · exact B.le_sound hm8 (Bmem_M8Reg1B heB htB hη_pos ht_nn hd_pos)
      (by simpa using Bmem_ofInt (Int.ofNat M8Cap))

/-- Uniform certified bounds `(K_m, M_m)` on Region 2 (`β ∈ [k/20, (k+1)/20]`, Table-2 cap). -/
theorem reg2_bounds (k : Fin 10) {b v : ℝ}
    (hb_lo : (k.val : ℝ) / 20 ≤ b) (hb_hi : b ≤ ((k.val + 1 : ℕ) : ℝ) / 20)
    (hv_nn : 0 ≤ v) (hbv : b + v ≤ 1)
    (hW1 : b ^ 2 + v ≤ (table2CapNum k : ℝ) / 200) :
    let e := 1 - b ^ 2 - v
    (ub4R b v - 1) / e ≤ (K4Cap : ℝ) ∧
    (ub6R b v - 1) / e ≤ (K6Cap : ℝ) ∧
    (ub8R b v - 1) / e ≤ (K8Cap : ℝ) ∧
    M4NumR b v / Real.sqrt e ≤ (M4Cap : ℝ) ∧
    M6NumR b v / Real.sqrt e ≤ (M6Cap : ℝ) ∧
    M8NumR b v / Real.sqrt e ≤ (M8Cap : ℝ) := by
  intro e
  have hcap_lt200 : table2CapNum k < 200 := by fin_cases k <;> decide
  have hk_le : k.val ≤ 9 := Nat.lt_succ_iff.mp k.isLt
  have hk2_le : k.val * k.val ≤ 2 * table2CapNum k := by fin_cases k <;> decide
  have hk20_le : 20 * k.val ≤ 400 := by omega
  have hv_le1 : v ≤ ((400 - 20 * k.val : ℕ) : ℝ) / 400 := by
    rw [Nat.cast_sub hk20_le]; push_cast; linarith
  have hv_le2 : v ≤ ((2 * table2CapNum k - k.val * k.val : ℕ) : ℝ) / 400 := by
    rw [Nat.cast_sub hk2_le]; push_cast
    have hb2_ge : ((k.val : ℝ) / 20) ^ 2 ≤ b ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (k.val : ℝ) / 20 by positivity]
    nlinarith
  have hv_le : v ≤ (vMaxNum k : ℝ) / 400 := by
    unfold vMaxNum Nat.min
    rcases le_total (400 - 20 * k.val) (2 * table2CapNum k - k.val * k.val) with h | h
    · rw [min_eq_left h]; exact hv_le1
    · rw [min_eq_right h]; exact hv_le2
  have hepsLo_pos : (0 : ℝ) < ((200 - table2CapNum k : ℕ) : ℝ) / 200 := by
    have : 0 < 200 - table2CapNum k := Nat.sub_pos_of_lt hcap_lt200
    positivity
  have he_lo : ((200 - table2CapNum k : ℕ) : ℝ) / 200 ≤ e := by
    rw [Nat.cast_sub hcap_lt200.le]; push_cast; simp only [e]; linarith
  have he_hi : e ≤ 1 := by simp only [e]; nlinarith [sq_nonneg b]
  have hbB : Bmem (B.hull (B.ofRat (Int.ofNat k.val) 20) (B.ofRat (Int.ofNat (k.val + 1)) 20)) b :=
    Bmem_hull_of_Icc (by simpa using Bmem_ofRat (Int.ofNat k.val) 20)
      (by simpa using Bmem_ofRat (Int.ofNat (k.val + 1)) 20)
      (by push_cast; linarith) hb_lo hb_hi
  have hvB : Bmem (B.hull B.zero (B.ofRat (Int.ofNat (vMaxNum k)) 400)) v :=
    Bmem_hull_of_Icc Bmem_zero (by simpa using Bmem_ofRat (Int.ofNat (vMaxNum k)) 400)
      (by positivity) hv_nn hv_le
  have hepsLoB : Bmem (B.ofRat (Int.ofNat (200 - table2CapNum k)) 200)
      (((200 - table2CapNum k : ℕ) : ℝ) / 200) := by
    simpa using Bmem_ofRat (Int.ofNat (200 - table2CapNum k)) 200
  have hepsB : Bmem (B.hull (B.ofRat (Int.ofNat (200 - table2CapNum k)) 200) B.one) e :=
    Bmem_hull_of_Icc hepsLoB Bmem_one (by linarith) he_lo he_hi
  have hseB : Bmem (B.sqrt (B.ofRat (Int.ofNat (200 - table2CapNum k)) 200))
      (Real.sqrt (((200 - table2CapNum k : ℕ) : ℝ) / 200)) := Bmem_sqrt hepsLoB
  have hok := checkReg2_ok k
  unfold checkReg2Piece at hok
  dsimp only [] at hok
  obtain ⟨hk4, h1⟩ := band_eq_true_iff.mp hok
  obtain ⟨hk6, h2⟩ := band_eq_true_iff.mp h1
  obtain ⟨hk8, h3⟩ := band_eq_true_iff.mp h2
  obtain ⟨hm4, h4⟩ := band_eq_true_iff.mp h3
  obtain ⟨hm6, hm8⟩ := band_eq_true_iff.mp h4
  have hsq_le : Real.sqrt (((200 - table2CapNum k : ℕ) : ℝ) / 200) ≤ Real.sqrt e :=
    Real.sqrt_le_sqrt he_lo
  have hsq_pos : 0 < Real.sqrt (((200 - table2CapNum k : ℕ) : ℝ) / 200) :=
    Real.sqrt_pos.mpr hepsLo_pos
  have hb_nn : 0 ≤ b := le_trans (by positivity) hb_lo
  have hM4_nn : 0 ≤ M4NumR b v := by unfold M4NumR; positivity
  have hM6_nn : 0 ≤ M6NumR b v := by unfold M6NumR; positivity
  have hM8_nn : 0 ≤ M8NumR b v := by unfold M8NumR; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact B.le_sound hk4 (Bmem_div (Bmem_sub (Bmem_ub4B hbB hvB) Bmem_one) hepsB)
      (by simpa using Bmem_ofInt (Int.ofNat K4Cap))
  · exact B.le_sound hk6 (Bmem_div (Bmem_sub (Bmem_ub6B hbB hvB) Bmem_one) hepsB)
      (by simpa using Bmem_ofInt (Int.ofNat K6Cap))
  · exact B.le_sound hk8 (Bmem_div (Bmem_sub (Bmem_ub8B hbB hvB) Bmem_one) hepsB)
      (by simpa using Bmem_ofInt (Int.ofNat K8Cap))
  · exact le_trans (div_le_div_of_nonneg_left hM4_nn hsq_pos hsq_le)
      (B.le_sound hm4 (Bmem_div (Bmem_M4NumB hbB hvB) hseB)
        (by simpa using Bmem_ofInt (Int.ofNat M4Cap)))
  · exact le_trans (div_le_div_of_nonneg_left hM6_nn hsq_pos hsq_le)
      (B.le_sound hm6 (Bmem_div (Bmem_M6NumB hbB hvB) hseB)
        (by simpa using Bmem_ofInt (Int.ofNat M6Cap)))
  · exact le_trans (div_le_div_of_nonneg_left hM8_nn hsq_pos hsq_le)
      (B.le_sound hm8 (Bmem_div (Bmem_M8NumB hbB hvB) hseB)
        (by simpa using Bmem_ofInt (Int.ofNat M8Cap)))

/-! ## 4. Step B: Real Contribution Functions and `total(ρ) < 36` on `(0, 3/20]` -/

noncomputable def A4R : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
noncomputable def A6R : ℝ := (15 : ℝ) ^ ((1 : ℝ) / 6)
noncomputable def A8R : ℝ := (105 : ℝ) ^ ((1 : ℝ) / 8)

def t3TermR (binom : ℕ) (A : ℝ) (m j : ℕ) (r : ℝ) : ℝ :=
  (binom : ℝ) * A ^ (m - j) * (((m - 1 : ℕ) : ℝ) ^ j * r ^ (m + j - 2))

noncomputable def contrib4R (r : ℝ) : ℝ :=
  ((K4Cap : ℝ) * r ^ 2 + (4 * (M4Cap : ℝ)) * r ^ 4 +
    (t3TermR 6 A4R 4 2 r + t3TermR 4 A4R 4 3 r + t3TermR 1 A4R 4 4 r)) / (1 - r ^ 2)

noncomputable def contrib6R (r : ℝ) : ℝ :=
  ((K6Cap : ℝ) * r ^ 4 + (6 * (M6Cap : ℝ)) * r ^ 6 +
    (t3TermR 15 A6R 6 2 r + t3TermR 20 A6R 6 3 r + t3TermR 15 A6R 6 4 r +
     t3TermR 6 A6R 6 5 r + t3TermR 1 A6R 6 6 r)) / (1 - r ^ 2)

noncomputable def contrib8R (r : ℝ) : ℝ :=
  ((K8Cap : ℝ) * r ^ 6 + (8 * (M8Cap : ℝ)) * r ^ 8 +
    (t3TermR 28 A8R 8 2 r + t3TermR 56 A8R 8 3 r + t3TermR 70 A8R 8 4 r +
     t3TermR 56 A8R 8 5 r + t3TermR 28 A8R 8 6 r + t3TermR 8 A8R 8 7 r +
     t3TermR 1 A8R 8 8 r)) / (1 - r ^ 2)

lemma A4R_pos : 0 < A4R := Real.rpow_pos_of_pos (by norm_num) _
lemma A6R_pos : 0 < A6R := Real.rpow_pos_of_pos (by norm_num) _
lemma A8R_pos : 0 < A8R := Real.rpow_pos_of_pos (by norm_num) _

lemma A4R_pow4 : A4R ^ 4 = 3 := by
  unfold A4R; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma A6R_pow6 : A6R ^ 6 = 15 := by
  unfold A6R; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma A8R_pow8 : A8R ^ 8 = 105 := by
  unfold A8R; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma Bmem_A4B : Bmem A4B A4R :=
  Bmem_rpow Bmem_three (by simpa using Bmem_ofRat 1 4)

private lemma Bmem_A6B : Bmem A6B A6R :=
  Bmem_rpow (by simpa using Bmem_ofInt 15) (by simpa using Bmem_ofRat 1 6)

private lemma Bmem_A8B : Bmem A8B A8R :=
  Bmem_rpow (by simpa using Bmem_ofInt 105) (by simpa using Bmem_ofRat 1 8)

private lemma Bmem_t3TermB {AB rB : B} {A r : ℝ} (hA : Bmem AB A) (hr : Bmem rB r)
    (binom m j : ℕ) :
    Bmem (t3TermB binom AB m j rB) (t3TermR binom A m j r) := by
  unfold t3TermB t3TermR
  exact Bmem_mul
    (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat binom)) (Bmem_powNat hA (m - j)))
    (Bmem_mul (Bmem_powNat (by simpa using Bmem_ofInt (Int.ofNat (m - 1))) j)
              (Bmem_powNat hr (m + j - 2)))

private lemma Bmem_contrib4B {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (contrib4B rB) (contrib4R r) := by
  unfold contrib4B contrib4R
  exact Bmem_div
    (Bmem_add
      (Bmem_add
        (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat K4Cap)) (Bmem_powNat hr 2))
        (Bmem_mul (Bmem_mul Bmem_four (by simpa using Bmem_ofInt (Int.ofNat M4Cap))) (Bmem_powNat hr 4)))
      (Bmem_add (Bmem_add (Bmem_t3TermB Bmem_A4B hr 6 4 2) (Bmem_t3TermB Bmem_A4B hr 4 4 3))
                (Bmem_t3TermB Bmem_A4B hr 1 4 4)))
    (Bmem_sub Bmem_one (Bmem_sq hr))

private lemma Bmem_contrib6B {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (contrib6B rB) (contrib6R r) := by
  unfold contrib6B contrib6R
  exact Bmem_div
    (Bmem_add
      (Bmem_add
        (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat K6Cap)) (Bmem_powNat hr 4))
        (Bmem_mul (Bmem_mul Bmem_six (by simpa using Bmem_ofInt (Int.ofNat M6Cap))) (Bmem_powNat hr 6)))
      (Bmem_add (Bmem_add (Bmem_add (Bmem_add
        (Bmem_t3TermB Bmem_A6B hr 15 6 2) (Bmem_t3TermB Bmem_A6B hr 20 6 3))
        (Bmem_t3TermB Bmem_A6B hr 15 6 4))
        (Bmem_t3TermB Bmem_A6B hr 6 6 5))
        (Bmem_t3TermB Bmem_A6B hr 1 6 6)))
    (Bmem_sub Bmem_one (Bmem_sq hr))

private lemma Bmem_contrib8B {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (contrib8B rB) (contrib8R r) := by
  unfold contrib8B contrib8R
  exact Bmem_div
    (Bmem_add
      (Bmem_add
        (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat K8Cap)) (Bmem_powNat hr 6))
        (Bmem_mul (Bmem_mul Bmem_eight (by simpa using Bmem_ofInt (Int.ofNat M8Cap))) (Bmem_powNat hr 8)))
      (Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add (Bmem_add
        (Bmem_t3TermB Bmem_A8B hr 28 8 2) (Bmem_t3TermB Bmem_A8B hr 56 8 3))
        (Bmem_t3TermB Bmem_A8B hr 70 8 4))
        (Bmem_t3TermB Bmem_A8B hr 56 8 5))
        (Bmem_t3TermB Bmem_A8B hr 28 8 6))
        (Bmem_t3TermB Bmem_A8B hr 8 8 7))
        (Bmem_t3TermB Bmem_A8B hr 1 8 8)))
    (Bmem_sub Bmem_one (Bmem_sq hr))

/-- Certified strict inequality at `ρ = 3/20`: `126 c_4 + 84 c_6 + 9 c_8 < 36`. -/
theorem total_at_3_20_lt_36 :
    126 * contrib4R (3 / 20) + 84 * contrib6R (3 / 20) + 9 * contrib8R (3 / 20) < 36 := by
  have hrB : Bmem (B.ofRat 3 20) ((3 : ℝ) / 20) := by simpa using Bmem_ofRat 3 20
  have htot := Bmem_add
    (Bmem_add (Bmem_mul (by simpa using Bmem_ofInt 126) (Bmem_contrib4B hrB))
              (Bmem_mul (by simpa using Bmem_ofInt 84) (Bmem_contrib6B hrB)))
    (Bmem_mul Bmem_nine (Bmem_contrib8B hrB))
  have hok := checkTotalLt36_ok
  unfold checkTotalLt36 at hok
  exact B.lt_sound hok htot (by simpa using Bmem_ofInt 36)

private lemma t3TermR_mono {A : ℝ} (hA : 0 ≤ A) (binom m j : ℕ) {r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    t3TermR binom A m j r₁ ≤ t3TermR binom A m j r₂ := by
  unfold t3TermR
  have hc : 0 ≤ (binom : ℝ) * A ^ (m - j) := by positivity
  have hm : 0 ≤ ((m - 1 : ℕ) : ℝ) ^ j := by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h12 _) hm) hc

theorem total_lt_36_of_Ioc {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 3 / 20) :
    126 * contrib4R ρ + 84 * contrib6R ρ + 9 * contrib8R ρ < 36 := by
  have hden_pos : 0 < 1 - (3 / 20 : ℝ) ^ 2 := by norm_num
  have hden_le : 1 - (3 / 20 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith
  have hA4 := A4R_pos.le
  have hA6 := A6R_pos.le
  have hA8 := A8R_pos.le
  have hc4 : contrib4R ρ ≤ contrib4R (3 / 20) := by
    unfold contrib4R
    refine div_le_div₀ (by unfold t3TermR; positivity) ?_ hden_pos hden_le
    gcongr
    · exact t3TermR_mono hA4 6 4 2 hρ0.le hρ
    · exact t3TermR_mono hA4 4 4 3 hρ0.le hρ
    · exact t3TermR_mono hA4 1 4 4 hρ0.le hρ
  have hc6 : contrib6R ρ ≤ contrib6R (3 / 20) := by
    unfold contrib6R
    refine div_le_div₀ (by unfold t3TermR; positivity) ?_ hden_pos hden_le
    gcongr
    · exact t3TermR_mono hA6 15 6 2 hρ0.le hρ
    · exact t3TermR_mono hA6 20 6 3 hρ0.le hρ
    · exact t3TermR_mono hA6 15 6 4 hρ0.le hρ
    · exact t3TermR_mono hA6 6 6 5 hρ0.le hρ
    · exact t3TermR_mono hA6 1 6 6 hρ0.le hρ
  have hc8 : contrib8R ρ ≤ contrib8R (3 / 20) := by
    unfold contrib8R
    refine div_le_div₀ (by unfold t3TermR; positivity) ?_ hden_pos hden_le
    gcongr
    · exact t3TermR_mono hA8 28 8 2 hρ0.le hρ
    · exact t3TermR_mono hA8 56 8 3 hρ0.le hρ
    · exact t3TermR_mono hA8 70 8 4 hρ0.le hρ
    · exact t3TermR_mono hA8 56 8 5 hρ0.le hρ
    · exact t3TermR_mono hA8 28 8 6 hρ0.le hρ
    · exact t3TermR_mono hA8 8 8 7 hρ0.le hρ
    · exact t3TermR_mono hA8 1 8 8 hρ0.le hρ
  linarith [total_at_3_20_lt_36]

end YuQ9.Exterior


