-- Prove2me | Definitions.hex_36.hex_9a.Def_YuQ9_Bridge_Defs
-- name    : YuQ9_Bridge_Defs
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:37:40.463925+00:00
-- url     : https://prove2.me/theorems/369adc12-aa1d-567c-8aa8-3eeae42a930d
-- title:
--   YuQ9.Bridge.Defs: verbatim lift of upstream YuQ9/Bridge/Defs.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Bridge/Defs.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 43 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_a0.hex_76.Def_YuHalf_HeadlineFull
import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Definitions.hex_f2.hex_e9.Def_YuQ9_SpecSanityLite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
import Mathlib.Tactic.FinCases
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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Bridge.Defs`: Bridges to `YuHalf` and `QStab`, `IsMonotone`, and `q = 1/2` / `L^2` Lifts

Provides:
1. Zero-overhead definitional equalities between `YuQ9.Spec` and `YuHalf.Spec` / `QStab.Spec` / `QStab`.
2. `IsMonotone` on the Boolean cube `Fin N → Bool`.
3. Basic properties of `expect`, `noiseOp`, sign-reflection symmetry, and dictator values for even
   potentials.
4. Direct lifts of the already-verified `q = 1/2` theorem (`YuHalf.yuHalfFullBoolean`,
   `YuHalf.yuHalfFullBooleanEq`, `YuHalf.yuHalfFullBounded`, `YuHalf.yuHalfFullBoundedEq`) into
   `YuQ9.Spec.Sq (1 / 2)` statements.
5. Strict `|T_ρ f(x)| < 1`, `W_1(f) < 1`, and `E[(T_ρ f)^2] < ρ^2` for balanced Boolean non-dictators
   at `0 < ρ < 1`.
-/

namespace YuQ9.Bridge

open YuQ9.Spec
open YuQ9.SpecSanity

/-! ## Monotonicity on the Boolean Cube -/

/-- `f` is monotone on the Boolean cube `{-1, 1}^N` (with `false < true`, corresponding to `-1 < +1`). -/
def IsMonotone {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  Monotone f

/-! ## Zero-Overhead Bridges `YuQ9.Spec` ↔ `YuHalf.Spec` -/

theorem expect_eq_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = YuHalf.Spec.expect f := rfl

theorem isBalanced_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ YuHalf.Spec.IsBalanced f := Iff.rfl

theorem isBoolean_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ YuHalf.Spec.IsBoolean f := Iff.rfl

theorem isBounded_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ YuHalf.Spec.IsBounded f := Iff.rfl

theorem isDictator_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ YuHalf.Spec.IsDictator f := Iff.rfl

theorem noiseKernel_eq_yuhalf {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = YuHalf.Spec.noiseKernel ρ x y := rfl

theorem noiseOp_eq_yuhalf {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = YuHalf.Spec.noiseOp ρ f := rfl

/-! ## Zero-Overhead Bridges `YuQ9.Spec` ↔ `QStab.Spec` / `QStab` -/

theorem expect_eq_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.Spec.expect f := rfl

theorem isBalanced_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.Spec.IsBalanced f := Iff.rfl

theorem isBounded_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.Spec.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.Spec.IsDictator f := Iff.rfl

theorem noiseKernel_eq_qstab_spec {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = QStab.Spec.noiseKernel ρ x y := rfl

theorem noiseOp_eq_qstab_spec {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = QStab.Spec.noiseOp ρ f := rfl

theorem expect_eq_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.E f :=
  QStab.spec_expect_eq f

theorem isBalanced_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.E f = 0 :=
  QStab.spec_isBalanced_iff f

theorem isBoolean_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ QStab.IsBoolean f := Iff.rfl

theorem isBounded_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.IsDictator f :=
  QStab.spec_isDictator_iff f

theorem noiseOp_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = QStab.T ρ f x := rfl

/-! ## Basic Properties of `expect` and `noiseOp` -/

theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

theorem abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (x : Fin N → Bool) : |noiseOp ρ f x| ≤ 1 :=
  QStab.abs_T_le_one hρ hf x

theorem expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  rw [expect_eq_qstab, QStab.E_const]

theorem expect_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  rw [expect_eq_qstab, expect_eq_qstab, expect_eq_qstab, QStab.E_add]

theorem expect_smul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  rw [expect_eq_qstab, expect_eq_qstab, QStab.E_smul]

theorem expect_sub {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  have h : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by funext x; ring
  rw [h, expect_add, expect_smul]
  ring

theorem expect_neg {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect (fun x => -f x) = -expect f := by
  have h : (fun x => -f x) = fun x => (-1 : ℝ) * f x := by funext x; ring
  rw [h, expect_smul]; ring

theorem expect_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g := by
  rw [expect_eq_qstab, expect_eq_qstab]
  exact QStab.E_mono h

theorem expect_lt_of_le_of_lt {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x)
    (x₀ : Fin N → Bool) (h₀ : f x₀ < g x₀) : expect f < expect g := by
  rw [expect_eq_qstab, expect_eq_qstab]
  exact QStab.E_lt_of_le_of_lt h x₀ h₀

/-- `(T_{-ρ} f)(x) = (T_ρ f)(-x)`. -/
theorem noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) :=
  QStab.T_neg ρ f x

/-- Sign-reflection invariance: `E[Ψ(T_{-ρ} f)] = E[Ψ(T_ρ f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_neg_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp (-ρ) f x)) = expect (fun x => Ψ (noiseOp ρ f x)) := by
  rw [expect_eq_qstab, expect_eq_qstab]
  simp_rw [noiseOp_neg_rho]
  exact QStab.E_comp_not (fun x => Ψ (noiseOp ρ f x))

/-- Sign-reflection invariance with `|ρ|`: `E[Ψ(T_ρ f)] = E[Ψ(T_{|ρ|} f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_abs_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = expect (fun x => Ψ (noiseOp |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, expect_noiseOp_neg_rho]

/-- Any dictator attains `E[Ψ(T_ρ f)] = Ψ(|ρ|)` for every even potential `Ψ` and every `ρ : ℝ`. -/
theorem expect_noiseOp_dictator {N : ℕ} {Ψ : ℝ → ℝ} (heven : ∀ t, Ψ (-t) = Ψ t)
    {f : (Fin N → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = Ψ |ρ| := by
  have hfQ : QStab.IsDictator f := (isDictator_iff_qstab f).mp hf
  have hΨabs : Ψ |ρ| = Ψ ρ := by
    rcases le_or_gt 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, heven]
  rw [hΨabs, expect_eq_qstab]
  obtain ⟨i, hi | hi⟩ := hfQ
  · have hfeq : f = fun y => QStab.sgn (y i) := funext hi
    rw [hfeq]
    have hpt : ∀ x, Ψ (noiseOp ρ (fun y => QStab.sgn (y i)) x) = Ψ ρ := by
      intro x
      rw [noiseOp_eq_qstab, QStab.T_sgn]
      cases x i <;> simp [QStab.sgn, heven]
    simp_rw [hpt]
    exact QStab.E_const (Ψ ρ)
  · have hfeq : f = fun y => (-1 : ℝ) * QStab.sgn (y i) := by
      funext y; rw [hi y]; ring
    rw [hfeq]
    have hpt : ∀ x, Ψ (noiseOp ρ (fun y => (-1 : ℝ) * QStab.sgn (y i)) x) = Ψ ρ := by
      intro x
      rw [noiseOp_eq_qstab, QStab.T_smul, QStab.T_sgn]
      cases x i <;> simp [QStab.sgn, heven]
    simp_rw [hpt]
    exact QStab.E_const (Ψ ρ)

/-! ## Direct Lifts of `YuHalf` (`q = 1/2`) into `YuQ9.Spec.Sq (1 / 2)` -/

/-- For any bounded `f` and `|ρ| ≤ 1`, `E[S_{1/2}(T_ρ f)] - S_{1/2}(|ρ|) = YuHalf.Spec.deficit ρ f`. -/
theorem expect_Sq_half_sub_eq_deficit {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBounded f)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) - Sq (1 / 2) |ρ| =
      YuHalf.Spec.deficit ρ f := by
  unfold YuHalf.Spec.deficit
  rw [Sq_half_eq_D (by rwa [abs_abs]), expect_eq_yuhalf]
  congr 1
  unfold YuHalf.Spec.expect
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Sq_half_eq_D (abs_noiseOp_le_one hρ hf x)

/-- Lift of `YuHalf.yuHalfFullBounded` to `YuQ9.Spec.Sq (1 / 2)`. -/
theorem sq_half_le_expect_bounded {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbd : IsBounded f) (hρ : |ρ| ≤ 1) :
    Sq (1 / 2) |ρ| ≤ expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) := by
  have h := YuHalf.yuHalfFullBounded N f ρ hbal hbd hρ
  linarith [expect_Sq_half_sub_eq_deficit hbd hρ]

/-- Lift of `YuHalf.yuHalfFullBoolean` to `YuQ9.Spec.Sq (1 / 2)`. -/
theorem sq_half_le_expect_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ : |ρ| ≤ 1) :
    Sq (1 / 2) |ρ| ≤ expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) :=
  sq_half_le_expect_bounded hbal (isBounded_of_isBoolean hB) hρ

/-- Lift of `YuHalf.yuHalfFullBoundedEq` to `YuQ9.Spec.Sq (1 / 2)`. -/
theorem sq_half_eq_iff_dictator_bounded {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbd : IsBounded f) (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) :
    expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) = Sq (1 / 2) |ρ| ↔ IsDictator f := by
  have h := YuHalf.yuHalfFullBoundedEq N f ρ hbal hbd hρ0 hρ1
  rw [← expect_Sq_half_sub_eq_deficit hbd hρ1.le, sub_eq_zero] at h
  exact h

/-- Lift of `YuHalf.yuHalfFullBooleanEq`: for a balanced Boolean non-dictator `f` and
`0 < ρ < 1`, `S_{1/2}(ρ) < E[S_{1/2}(T_ρ f)]` strictly. -/
theorem sq_half_lt_expect_boolean_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Sq (1 / 2) ρ < expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) := by
  have habs : |ρ| = ρ := abs_of_pos hρ0
  have hle := sq_half_le_expect_boolean hbal hB (by rw [habs]; exact hρ1.le)
  have hne : expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) ≠ Sq (1 / 2) |ρ| := by
    intro heq
    exact hnd ((sq_half_eq_iff_dictator_bounded hbal (isBounded_of_isBoolean hB)
      (by rwa [habs]) (by rwa [habs])).mp heq)
  rw [habs] at hle hne
  exact lt_of_le_of_ne hle hne.symm

/-! ## Strict Interior Bounds and Strict `L^2` Contraction for Balanced Boolean Non-Dictators -/

/-- Any balanced Boolean function takes both `+1` and `-1`. -/
theorem exists_pos_neg_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) :
    (∃ y₁, f y₁ = 1) ∧ (∃ y₂, f y₂ = -1) := by
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcard : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = -1 := fun y => (hB y).resolve_left (hno y)
    have hsum : ∑ y, f y = -(2 : ℝ) ^ N := by
      simp_rw [hall, Finset.sum_neg_distrib, hcard]
    rw [IsBalanced] at hbal
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = 1 := fun y => (hB y).resolve_right (hno y)
    have hsum : ∑ y, f y = (2 : ℝ) ^ N := by
      simp_rw [hall, hcard]
    rw [IsBalanced] at hbal
    linarith

/-- For any balanced Boolean `f` and `|ρ| < 1`, `|(T_ρ f)(x)| < 1` strictly at every `x`. -/
theorem abs_noiseOp_lt_one_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ : |ρ| < 1) (x : Fin N → Bool) :
    |noiseOp ρ f x| < 1 := by
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := exists_pos_neg_of_balanced_boolean hbal hB
  have hρ' := abs_lt.mp hρ
  have hK : ∀ y : Fin N → Bool, 0 < noiseKernel ρ x y := by
    intro y
    unfold noiseKernel
    apply Finset.prod_pos
    intro i _
    split_ifs <;> linarith
  have hsumK : ∑ y, noiseKernel ρ x y = 1 := sum_noiseKernel ρ x
  have hbd : IsBounded f := isBounded_of_isBoolean hB
  rw [abs_lt]
  constructor
  · have hpos : 0 < 1 + noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).1
        have : noiseKernel ρ x y + noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 + f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₁]; linarith [hK y₁]
    linarith
  · have hpos : 0 < 1 - noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).2
        have : noiseKernel ρ x y - noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 - f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₂]; linarith [hK y₂]
    linarith

/-- Level-1 Fourier weight `W_1(f) < 1` strictly for every balanced Boolean non-dictator `f`. -/
theorem W1_lt_one_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f) :
    QStab.W1 f < 1 := by
  have hparseval : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = 1 :=
    QStab.sum_fc_sq_of_isBoolean hB
  have hfc0 : QStab.fc f ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]
    exact hbal
  have hW1_eq : QStab.W1 f = ∑ S ∈ (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N))),
      QStab.fc f S ^ 2 := by
    unfold QStab.W1
    symm
    refine Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hW1_le : QStab.W1 f ≤ 1 := by
    rw [hW1_eq, ← hparseval]
    exact Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)
  refine lt_of_le_of_ne hW1_le ?_
  intro hW1_one
  -- All Fourier coefficients with `|S| ≠ 1` must vanish.
  have hzero_nondeg1 : ∀ S : Finset (Fin N), S.card ≠ 1 → QStab.fc f S = 0 := by
    set singletons : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
    have hrest : ∑ S ∈ Finset.univ \ singletons, QStab.fc f S ^ 2 = 0 := by
      have hsplit := Finset.sum_sdiff (s₁ := singletons) (s₂ := Finset.univ)
        (f := fun S => QStab.fc f S ^ 2) (Finset.subset_univ _)
      rw [← hW1_eq, hW1_one, hparseval] at hsplit
      linarith
    intro S hScard
    have hSnot : S ∉ singletons := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      exact hScard (Finset.card_singleton i)
    have hsq0 : QStab.fc f S ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => sq_nonneg _)).mp hrest S
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ S, hSnot⟩)
    exact sq_eq_zero_iff.mp hsq0
  -- Hence `f(x) = ∑ i, a_i * sgn (x i)`.
  have hlin : ∀ x : Fin N → Bool, f x = ∑ i : Fin N, QStab.fc f {i} * QStab.sgn (x i) := by
    intro x
    rw [QStab.fourier_expansion f x]
    set singletons : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
    have hsub : ∑ S : Finset (Fin N), QStab.fc f S * QStab.chi S x =
        ∑ S ∈ singletons, QStab.fc f S * QStab.chi S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      have hcard : S.card ≠ 1 := by
        intro hc
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
        exact hSnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [hzero_nondeg1 S hcard, zero_mul]
    rw [hsub, Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QStab.chi_singleton]
  -- Evaluate at `x* i = decide (0 ≤ fc f {i})` to get `∑ |a_i| = 1`.
  let xstar : Fin N → Bool := fun i => decide (0 ≤ QStab.fc f {i})
  have hfxstar : f xstar = ∑ i : Fin N, |QStab.fc f {i}| := by
    rw [hlin xstar]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [xstar, QStab.sgn]
    by_cases hi : 0 ≤ QStab.fc f {i}
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (lt_of_not_ge hi)]
  have hsum_abs_nn : 0 ≤ ∑ i : Fin N, |QStab.fc f {i}| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsum_abs_one : ∑ i : Fin N, |QStab.fc f {i}| = 1 := by
    rcases hB xstar with h1 | h1
    · linarith
    · linarith
  -- Compare `∑ |a_i| = 1` with `∑ |a_i|^2 = 1`: `∑ |a_i| (1 - |a_i|) = 0`.
  have hsum_sq_one : ∑ i : Fin N, |QStab.fc f {i}| ^ 2 = 1 := by
    unfold QStab.W1 at hW1_one
    simpa only [sq_abs] using hW1_one
  have hterm_nn : ∀ i : Fin N, 0 ≤ |QStab.fc f {i}| * (1 - |QStab.fc f {i}|) := by
    intro i
    have hle1 : |QStab.fc f {i}| ≤ 1 := by
      rw [← hsum_abs_one]
      exact Finset.single_le_sum (f := fun j : Fin N => |QStab.fc f {j}|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hle1)
  have hprod_sum0 : ∑ i : Fin N, |QStab.fc f {i}| * (1 - |QStab.fc f {i}|) = 0 := by
    have hrew : ∀ i : Fin N, |QStab.fc f {i}| * (1 - |QStab.fc f {i}|) =
        |QStab.fc f {i}| - |QStab.fc f {i}| ^ 2 := fun i => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, hsum_abs_one, hsum_sq_one, sub_self]
  have hzero_or_one : ∀ i : Fin N, |QStab.fc f {i}| = 0 ∨ |QStab.fc f {i}| = 1 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp hprod_sum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  -- Some `i₀` must have `|a_{i₀}| = 1`, and all other `j ≠ i₀` must have `a_j = 0`.
  have hex : ∃ i₀ : Fin N, |QStab.fc f {i₀}| = 1 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ i : Fin N, |QStab.fc f {i}| = 0 := fun i => (hzero_or_one i).resolve_right (hall i)
    simp [hall0] at hsum_abs_one
  obtain ⟨i₀, hi₀⟩ := hex
  have hother0 : ∀ j : Fin N, j ≠ i₀ → QStab.fc f {j} = 0 := by
    intro j hj
    have hsum_er : ∑ k ∈ Finset.univ.erase i₀, |QStab.fc f {k}| = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin N => |QStab.fc f {k}|) (Finset.mem_univ i₀)
      linarith
    have habs0 : |QStab.fc f {j}| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg _)).mp hsum_er j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact abs_eq_zero.mp habs0
  have hfdict : QStab.IsDictator f := by
    refine ⟨i₀, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi₀ with h1 | hm1
    · left
      intro x
      rw [hlin x, Finset.sum_eq_single i₀]
      · rw [h1, one_mul]
      · intro j _ hji; rw [hother0 j hji, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · right
      intro x
      rw [hlin x, Finset.sum_eq_single i₀]
      · rw [hm1]; ring
      · intro j _ hji; rw [hother0 j hji, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  exact hnd ((isDictator_iff_qstab f).mpr hfdict)

/-- Strict `L^2` contraction: for every balanced Boolean non-dictator `f` and `0 < ρ < 1`,
`E[(T_ρ f)^2] < ρ^2`. -/
theorem expect_noiseOp_sq_lt_sq_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    expect (fun x => noiseOp ρ f x ^ 2) < ρ ^ 2 := by
  have hparseval_T : expect (fun x => noiseOp ρ f x ^ 2) =
      ∑ S : Finset (Fin N), (ρ ^ S.card) ^ 2 * QStab.fc f S ^ 2 := by
    rw [expect_eq_qstab]
    have hsq : (fun x => noiseOp ρ f x ^ 2) = fun x => QStab.T ρ f x * QStab.T ρ f x := by
      funext x; rw [noiseOp_eq_qstab, sq]
    rw [hsq, QStab.plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [QStab.fc_T]; ring
  have hparseval_f : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = 1 :=
    QStab.sum_fc_sq_of_isBoolean hB
  have hfc0 : QStab.fc f ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]
    exact hbal
  have hW1_lt : QStab.W1 f < 1 := W1_lt_one_of_not_dictator hbal hB hnd
  -- There exists some `S₀` with `S₀.card ≥ 2` and `fc f S₀ ≠ 0`.
  set singletons : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
  have hW1_eq : QStab.W1 f = ∑ S ∈ singletons, QStab.fc f S ^ 2 := by
    unfold QStab.W1
    symm
    refine Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hex_high : ∃ S₀ : Finset (Fin N), 2 ≤ S₀.card ∧ QStab.fc f S₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = ∑ S ∈ singletons, QStab.fc f S ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      rcases Nat.lt_or_ge S.card 2 with hlt | hge
      · interval_cases hc : S.card
        · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
          exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hSnot
      · rw [hall S hge]; norm_num
    rw [hparseval_f, ← hW1_eq] at hsum_eq
    linarith
  obtain ⟨S₀, hS₀_card, hS₀_ne⟩ := hex_high
  rw [hparseval_T]
  calc ∑ S : Finset (Fin N), (ρ ^ S.card) ^ 2 * QStab.fc f S ^ 2
      < ∑ S : Finset (Fin N), ρ ^ 2 * QStab.fc f S ^ 2 := by
        refine Finset.sum_lt_sum (fun S _ => ?_) ⟨S₀, Finset.mem_univ _, ?_⟩
        · rcases Nat.eq_zero_or_pos S.card with hc | hc
          · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
          · have hpow : ρ ^ S.card ≤ ρ := by
              calc ρ ^ S.card ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1.le hc
                _ = ρ := pow_one ρ
            have hpow2 : (ρ ^ S.card) ^ 2 ≤ ρ ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg hρ0.le _) hpow 2
            exact mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
        · have hpow : ρ ^ S₀.card < ρ := by
            calc ρ ^ S₀.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0.le hρ1.le hS₀_card
              _ < ρ ^ 1 := pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (by norm_num)
              _ = ρ := pow_one ρ
          have hpow2 : (ρ ^ S₀.card) ^ 2 < ρ ^ 2 := by
            have hnn : 0 ≤ ρ ^ S₀.card := pow_nonneg hρ0.le _
            nlinarith
          exact mul_lt_mul_of_pos_right hpow2 (sq_pos_of_ne_zero hS₀_ne)
    _ = ρ ^ 2 * ∑ S : Finset (Fin N), QStab.fc f S ^ 2 := by rw [← Finset.mul_sum]
    _ = ρ ^ 2 := by rw [hparseval_f, mul_one]

/-- In particular, for any balanced Boolean non-dictator `f` and `0 < ρ < 1`,
`|T_ρ f|` cannot equal `ρ` everywhere. -/
theorem exists_abs_noiseOp_ne_rho {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ x : Fin N → Bool, |noiseOp ρ f x| ≠ ρ := by
  by_contra hall
  push Not at hall
  have hsq : expect (fun x => noiseOp ρ f x ^ 2) = ρ ^ 2 := by
    have hpt : ∀ x, noiseOp ρ f x ^ 2 = ρ ^ 2 := fun x => by
      rw [← sq_abs, hall x]
    simp_rw [hpt]
    exact expect_const (ρ ^ 2)
  linarith [expect_noiseOp_sq_lt_sq_of_not_dictator hbal hB hnd hρ0 hρ1]

end YuQ9.Bridge


