-- Prove2me | Definitions.hex_96.hex_39.Def_YuHalf_Bridge_Endpoint
-- name    : YuHalf_Bridge_Endpoint
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:32:00.359095+00:00
-- url     : https://prove2.me/theorems/9639ff56-2943-5f41-bd06-dfb054ea4d8c
-- title:
--   YuHalf.Bridge.Endpoint: verbatim lift of upstream YuHalf/Bridge/Endpoint.lean
-- statement:
--   Verbatim lift of upstream browse/YuHalf/Bridge/Endpoint.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 23 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_a7.hex_9c.Def_YuHalf_SpecSanity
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
# `YuHalf.Bridge.Endpoint`: Stage H0 (`|ρ| = 1`) and Full Reduction to `9/10 ≤ ρ < 1`

This file proves:
1. Definitional equalities connecting standalone `YuHalf.Spec` to `QStab.Spec` / `QStab` (all `rfl` on
   `Fin N → Bool`).
2. **Stage H0 (`yuHalfEndpointOne : YuHalf.Spec.YuHalfEndpointOne`)** with zero `sorry`: for every `N ≥ 0`,
   balanced bounded `f`, and `|ρ| = 1`, `0 ≤ deficit ρ f` and `deficit ρ f = 0 ↔ IsBoolean f`.
3. `nine_tenths_lt_R_old : (9 / 10 : ℝ) < QStab.Spec.R_old` (`0.90 < 0.9705814...`).
4. Complete, `sorry`-free reductions from the single positive-correlation Boolean contract
   `HighRhoBooleanPosContract` (`9/10 ≤ ρ < 1`) + `QStab.halfOrderOld_both` + `QStab.hull_ineq`/`hull_strict`
   to all 8 remaining headlines (`H1a–d` and `H2a–d`).
-/

namespace YuHalf.Bridge

open YuHalf.Spec

/-! ## Definitional Bridges `YuHalf.Spec` ↔ `QStab.Spec` -/

theorem expect_eq_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.Spec.expect f := rfl

theorem isBalanced_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.Spec.IsBalanced f := Iff.rfl

theorem isBoolean_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ QStab.IsBoolean f := Iff.rfl

theorem isBounded_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.Spec.IsBounded f := Iff.rfl

theorem isBounded_iff_qstab_internal {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.Spec.IsDictator f := Iff.rfl

theorem noiseOp_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = QStab.Spec.noiseOp ρ f := rfl

theorem D_eq_qstab (t : ℝ) : D t = QStab.Spec.D t := rfl

theorem deficit_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit ρ f = QStab.Spec.deficit ρ f := rfl

theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Sign symmetry of the half-order deficit: `deficit ρ f = deficit |ρ| f` for all `ρ ∈ ℝ`. -/
theorem deficit_abs {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit ρ f = deficit |ρ| f := by
  rw [deficit, deficit, abs_abs, expect_eq_qstab, expect_eq_qstab,
    QStab.spec_expect_eq, QStab.spec_expect_eq]
  congr 1
  simp_rw [D_eq_qstab, noiseOp_eq_qstab, QStab.spec_noiseOp_eq]
  exact QStab.E_D_T_abs f ρ

/-! ## Stage H0: Endpoint Characterization (`|ρ| = 1`) -/

/-- At `ρ = 1`, `noiseOp 1 f = f`. -/
theorem noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  unfold noiseOp noiseKernel
  rw [Finset.sum_eq_single x]
  · have hk1 : (∏ i : Fin N, if x i = x i then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 1 := by
      apply Finset.prod_eq_one
      intro i _; simp
    rw [hk1, one_mul]
  · intro y _ hyx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      apply hyx
      funext j
      exact (not_not.mp (not_exists.mp h j)).symm
    have hk0 : (∏ j : Fin N, if x j = y j then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
    rw [hk0, zero_mul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- **Stage H0 (`YuHalfEndpointOne`):** At `|ρ| = 1`, every balanced bounded `f : {-1,1}^N → [-1,1]`
satisfies `0 ≤ deficit ρ f`, with `deficit ρ f = 0 ↔ IsBoolean f`. -/
theorem yuHalfEndpointOne : YuHalfEndpointOne := by
  intro N f ρ _hbal hbd hρ1
  rw [deficit_abs, hρ1]
  have hD1 : D |(1 : ℝ)| = 1 := by norm_num [D]
  have hcard : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hdef : deficit 1 f = (∑ x : Fin N → Bool, (D (f x) - 1)) / 2 ^ N := by
    unfold deficit expect
    rw [hD1]
    simp_rw [noiseOp_one, Finset.sum_sub_distrib, hcard]
    field_simp
  rw [hdef]
  have hpt_nn : ∀ x : Fin N → Bool, 0 ≤ D (f x) - 1 := fun x => by
    linarith [YuHalf.SpecSanity.one_le_D (f x)]
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => hpt_nn x) h2N.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left h2N.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hpt_nn x)]
  simp only [Finset.mem_univ, true_implies, sub_eq_zero]
  exact ⟨fun h x => (YuHalf.SpecSanity.D_eq_one_iff (hbd x)).mp (h x),
    fun h x => (YuHalf.SpecSanity.D_eq_one_iff (hbd x)).mpr (h x)⟩

/-! ## Overlap Inequality `9/10 < R_old` -/

/-- `9/10 = 0.90 < R_old ≈ 0.97058140`. -/
theorem nine_tenths_lt_R_old : (9 / 10 : ℝ) < QStab.Spec.R_old := by
  unfold QStab.Spec.R_old
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-! ## Core Positive-Correlation Boolean Contract (`9/10 ≤ ρ < 1`) and Headline Combinators -/

/-- Single core analytical contract proved by the Geometric-Mean / Cauchy–Schwarz duality modules:
for every `N ≥ 0`, balanced Boolean `f`, and `ρ ∈ [9/10, 1)`, `0 ≤ deficit ρ f`, and equality holds
only for dictators. -/
def HighRhoBooleanPosContract : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ ρ → ρ < 1 →
      0 ≤ deficit ρ f ∧ (deficit ρ f = 0 → IsDictator f)

/-- Reduction to **H1a (`YuHalfHighRhoBoolean`)**. -/
theorem highRhoBoolean_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBoolean := by
  intro N f ρ hbal hB h90 h1
  rcases h1.lt_or_eq with hlt | heq
  · rw [deficit_abs]
    exact (hGM N f |ρ| hbal hB h90 hlt).1
  · exact (yuHalfEndpointOne N f ρ hbal (isBounded_of_isBoolean hB) heq).1

/-- Reduction to **H1b (`YuHalfHighRhoBooleanEq`)**. -/
theorem highRhoBooleanEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBooleanEq := by
  intro N f ρ hbal hB h90 hlt
  refine ⟨fun hdef => ?_, fun hd => YuHalf.SpecSanity.deficit_dictator hd hlt.le⟩
  rw [deficit_abs] at hdef
  exact (hGM N f |ρ| hbal hB h90 hlt).2 hdef

/-- Reduction to **H1c (`YuHalfHighRhoBounded`)** via `QStab.hull_ineq`. -/
theorem highRhoBounded_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBounded := by
  have hBoolAll := highRhoBoolean_of_pos hGM
  intro N f ρ hbal hbd h90 h1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (YuHalf.SpecSanity.dim_zero_all_cases f hbal h1).1
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hbalE : QStab.E f = 0 := (QStab.spec_isBalanced_iff f).mp hbal
    have hBoolQ : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBoolean g → QStab.E g = 0 →
        QStab.Spec.D |ρ| ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ g x)) := by
      intro g hgB hgbal
      have hgbal' : IsBalanced g := (QStab.spec_isBalanced_iff g).mpr hgbal
      have h := hBoolAll N g ρ hgbal' hgB h90 h1
      rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq] at h
      simp_rw [QStab.spec_noiseOp_eq] at h
      linarith
    have hhull := QStab.hull_ineq h1 hBoolQ hbd hbalE
    rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq]
    simp_rw [QStab.spec_noiseOp_eq]
    linarith

/-- Reduction to **H1d (`YuHalfHighRhoBoundedEq`)** via `QStab.hull_strict`. -/
theorem highRhoBoundedEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBoundedEq := by
  have hBoolAll := highRhoBoolean_of_pos hGM
  have hBoolEq := highRhoBooleanEq_of_pos hGM
  intro N f ρ hbal hbd h90 hlt
  refine ⟨fun hdef => ?_, fun hd => YuHalf.SpecSanity.deficit_dictator hd hlt.le⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ((YuHalf.SpecSanity.dim_zero_all_cases f hbal hlt.le).2.2.1 (by linarith)).mp hdef
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    by_cases hfB : IsBoolean f
    · exact (hBoolEq N f ρ hbal hfB h90 hlt).mp hdef
    · have hbalE : QStab.E f = 0 := (QStab.spec_isBalanced_iff f).mp hbal
      have hρ0 : ρ ≠ 0 := by
        intro hr0; rw [hr0, abs_zero] at h90; norm_num at h90
      have hBoolQ : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBoolean g → QStab.E g = 0 →
          QStab.Spec.D |ρ| ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ g x)) := by
        intro g hgB hgbal
        have hgbal' : IsBalanced g := (QStab.spec_isBalanced_iff g).mpr hgbal
        have h := hBoolAll N g ρ hgbal' hgB h90 hlt.le
        rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq] at h
        simp_rw [QStab.spec_noiseOp_eq] at h
        linarith
      have hstrict := QStab.hull_strict hlt.le hρ0 hBoolQ hbd hbalE hfB
      rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq] at hdef
      simp_rw [QStab.spec_noiseOp_eq] at hdef
      linarith

/-- Reduction to **H2c (`YuHalfFullBounded`)** across all `|ρ| ≤ 1` by combining `[0, R_old]` (`QStab`)
and `[9/10, 1]` (`H1c`). -/
theorem fullBounded_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBounded := by
  have hHigh := highRhoBounded_of_pos hGM
  intro N f ρ hbal hbd h1
  rcases le_or_gt (9 / 10) |ρ| with h90 | hlt90
  · exact hHigh N f ρ hbal hbd h90 h1
  · exact QStab.halfOrderOld_both.1 N f ρ hbal hbd (hlt90.le.trans nine_tenths_lt_R_old.le)

/-- Reduction to **H2a (`YuHalfFullBoolean`)** across all `|ρ| ≤ 1`. -/
theorem fullBoolean_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBoolean := by
  have hFullBd := fullBounded_of_pos hGM
  intro N f ρ hbal hB h1
  exact hFullBd N f ρ hbal (isBounded_of_isBoolean hB) h1

/-- Reduction to **H2d (`YuHalfFullBoundedEq`)** across all `0 < |ρ| < 1` by combining `(0, R_old]` (`QStab`)
and `[9/10, 1)` (`H1d`). -/
theorem fullBoundedEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBoundedEq := by
  have hHighEq := highRhoBoundedEq_of_pos hGM
  intro N f ρ hbal hbd h0 hlt1
  rcases le_or_gt (9 / 10) |ρ| with h90 | hlt90
  · exact hHighEq N f ρ hbal hbd h90 hlt1
  · exact QStab.halfOrderOld_both.2 N f ρ hbal hbd h0 (hlt90.le.trans nine_tenths_lt_R_old.le)

/-- Reduction to **H2b (`YuHalfFullBooleanEq`)** across all `0 < |ρ| < 1`. -/
theorem fullBooleanEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBooleanEq := by
  have hFullBdEq := fullBoundedEq_of_pos hGM
  intro N f ρ hbal hB h0 hlt1
  exact hFullBdEq N f ρ hbal (isBounded_of_isBoolean hB) h0 hlt1

end YuHalf.Bridge


