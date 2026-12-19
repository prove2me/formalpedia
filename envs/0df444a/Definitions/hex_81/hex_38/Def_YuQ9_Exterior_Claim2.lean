-- Prove2me | Definitions.hex_81.hex_38.Def_YuQ9_Exterior_Claim2
-- name    : YuQ9_Exterior_Claim2
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T19:43:02.873538+00:00
-- url     : https://prove2.me/theorems/81381de3-15a5-5618-92e5-6a63d7a34b93
-- title:
--   YuQ9.Exterior.Claim2: verbatim lift of upstream YuQ9/Exterior/Claim2.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Exterior/Claim2.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 3 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_6d.hex_84.Def_YuQ9_Exterior_Claim1
import Definitions.hex_ce.hex_ca.Def_YuQ9_Exterior_Claim2Sound
import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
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
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim2`: Small-Correlation `q = 9` Stability (`ρ ∈ [0, 3/20]`, Proposition 2.2)

Proves **Proposition 2.2 (Claim 2)** of `yu_q9_end_to_end_proof.tex`:
For every balanced monotone Boolean function `g : (Fin N → Bool) → ℝ` and every `ρ ∈ [0, 3/20]`,
`YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ`,
with strict inequality whenever `0 < ρ` and `¬ YuQ9.Spec.IsDictator g`.

Uses `YuQ9.Exterior.Claim1` (Table-2 low-`β` envelope and monotone section Parseval budget)
and `YuQ9.Exterior.Claim2Sound` (`(2 → 8)` Bonami–Beckner hypercontractivity, Hölder, and
kernel-verified `Ball96Ext` bounds).
-/

namespace YuQ9.Exterior

open Finset
open YuQ9.Exterior.Claim1Eval
open YuQ9.Exterior.Claim2Eval

/-! ## 1. Bridge to `YuQ9.Spec` and Boundary Cases (`ρ = 0`, Dictators, `W_1 = 1`) -/

private lemma expect_eq_E {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    YuQ9.Spec.expect f = QStab.E f := by
  unfold YuQ9.Spec.expect QStab.E
  simp

private lemma noiseOp_eq_T {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    YuQ9.Spec.noiseOp ρ f = QStab.T ρ f := rfl

private lemma isBalanced_iff_E_zero {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    YuQ9.Spec.IsBalanced f ↔ QStab.E f = 0 := by
  unfold YuQ9.Spec.IsBalanced QStab.E
  have hpos : (2 : ℝ) ^ Fintype.card (Fin N) ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right hpos⟩

private lemma isDictator_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    YuQ9.Spec.IsDictator f ↔ QStab.IsDictator f := by
  unfold YuQ9.Spec.IsDictator QStab.IsDictator QStab.sgn
  refine exists_congr fun i => or_congr Iff.rfl (forall_congr' fun x => ?_)
  cases x i <;> simp

private lemma nonempty_fin_of_balanced_boolean {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : QStab.E g = 0) (hB : QStab.IsBoolean g) : Nonempty (Fin N) := by
  by_contra h
  have hN0 : N = 0 := by
    by_contra hne
    exact h ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
  subst hN0
  have hE : QStab.E g = g Fin.elim0 := QStab.HC.E_of_isEmpty g Fin.elim0
  rcases hB Fin.elim0 with h1 | h1 <;> linarith

/-- A Boolean function with `W_1(g) = 1` is a signed dictator. -/
theorem isDictator_of_W1_eq_one {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hW1 : QStab.W1 g = 1) :
    QStab.IsDictator g := by
  have hsum : ∑ S : Finset (Fin N), QStab.fc g S ^ 2 = 1 := QStab.sum_fc_sq_of_isBoolean hB
  let singles : Finset (Finset (Fin N)) := Finset.univ.image (fun i : Fin N => ({i} : Finset (Fin N)))
  have hsing_sum : ∑ S ∈ singles, QStab.fc g S ^ 2 = QStab.W1 g := by
    unfold QStab.W1 singles
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact Finset.singleton_injective hij
  have hrest_zero : ∑ S ∈ Finset.univ \ singles, QStab.fc g S ^ 2 = 0 := by
    have hsplit := Finset.sum_sdiff (s₁ := singles) (s₂ := Finset.univ)
      (f := fun S : Finset (Fin N) => QStab.fc g S ^ 2) (Finset.subset_univ _)
    linarith
  have hfc_zero : ∀ S : Finset (Fin N), S ∉ singles → QStab.fc g S = 0 := by
    intro S hS
    have hsq : QStab.fc g S ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => sq_nonneg _)).mp hrest_zero S
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩)
    exact sq_eq_zero_iff.mp hsq
  let a : Fin N → ℝ := fun i => QStab.fc g {i}
  have hg_rad : g = QStab.radSum a := by
    funext x
    rw [QStab.fourier_expansion g x]
    have hsub : ∑ S : Finset (Fin N), QStab.fc g S * QStab.chi S x =
        ∑ S ∈ singles, QStab.fc g S * QStab.chi S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
      rw [hfc_zero S hS, zero_mul]
    rw [hsub]
    unfold QStab.radSum singles a
    rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    refine Finset.sum_congr rfl fun i _ => by rw [QStab.chi_singleton]
  have hpow2 : QStab.pow_sum a 2 = 1 := hW1
  have hg4 : QStab.E (fun x => g x ^ 4) = 1 := by
    have : (fun x => g x ^ 4) = fun _ => (1 : ℝ) := by
      funext x; rcases hB x with h | h <;> rw [h] <;> norm_num
    rw [this, QStab.E_const]
  have hpow4 : QStab.pow_sum a 4 = 1 := by
    have h4 := QStab.E_radSum_pow_four a
    rw [← hg_rad, hg4, hpow2] at h4
    linarith
  have hterm_nn : ∀ i : Fin N, 0 ≤ a i ^ 2 * (1 - a i ^ 2) := fun i => by
    have hle : a i ^ 2 ≤ 1 := by
      calc a i ^ 2 ≤ ∑ j : Fin N, a j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
        _ = 1 := hpow2
    nlinarith [sq_nonneg (a i)]
  have hsum_diff : ∑ i : Fin N, a i ^ 2 * (1 - a i ^ 2) = 0 := by
    have : ∑ i : Fin N, a i ^ 2 * (1 - a i ^ 2) =
        QStab.pow_sum a 2 - QStab.pow_sum a 4 := by
      unfold QStab.pow_sum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hpow2, hpow4, sub_self]
  have hall_01 : ∀ i : Fin N, a i ^ 2 = 0 ∨ a i ^ 2 = 1 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp
      hsum_diff i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hex : ∃ i₀ : Fin N, a i₀ ^ 2 = 1 := by
    by_contra h
    push Not at h
    have hz : ∀ i : Fin N, a i ^ 2 = 0 := fun i => (hall_01 i).resolve_right (h i)
    have h0 : QStab.pow_sum a 2 = 0 := by
      unfold QStab.pow_sum
      exact Finset.sum_eq_zero fun i _ => hz i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hother : ∀ j : Fin N, j ≠ i₀ → a j = 0 := by
    intro j hj
    have hle : a i₀ ^ 2 + a j ^ 2 ≤ 1 := by
      have hpair : ∑ i ∈ ({i₀, j} : Finset (Fin N)), a i ^ 2 ≤ QStab.pow_sum a 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (a i))
      rw [Finset.sum_pair hj.symm, hpow2] at hpair
      exact hpair
    have : a j ^ 2 = 0 := by nlinarith [sq_nonneg (a j)]
    exact sq_eq_zero_iff.mp this
  refine ⟨i₀, ?_⟩
  have hg_single : ∀ x, g x = a i₀ * QStab.sgn (x i₀) := fun x => by
    rw [hg_rad]; unfold QStab.radSum
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hother j hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i₀) h)]
  rcases sq_eq_one_iff.mp hi₀ with h1 | h1
  · left; intro x; rw [hg_single x, h1, one_mul]
  · right; intro x; rw [hg_single x, h1, neg_one_mul]

private lemma E_F9_T_of_isDictator {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hd : QStab.IsDictator g) (ρ : ℝ) :
    QStab.E (fun x => YuQ9.Spec.F9 (QStab.T ρ g x)) = YuQ9.Spec.F9 ρ := by
  obtain ⟨i, hpos | hneg⟩ := hd
  · have hg : g = QStab.chi {i} := funext fun x => by rw [hpos x, QStab.chi_singleton]
    have hT : ∀ x, QStab.T ρ g x = ρ * QStab.sgn (x i) := fun x => by
      rw [hg, QStab.T_chi]; simp [QStab.chi_singleton]
    have hpt : (fun x => YuQ9.Spec.F9 (QStab.T ρ g x)) = fun _ => YuQ9.Spec.F9 ρ := by
      funext x; rw [hT x]; unfold YuQ9.Spec.F9
      rcases QStab.sgn_eq_or (x i) with hs | hs <;> rw [hs] <;> ring
    rw [hpt, QStab.E_const]
  · have hg : g = fun x => (-1 : ℝ) * QStab.chi {i} x := funext fun x => by
      rw [hneg x, QStab.chi_singleton]; ring
    have hT : ∀ x, QStab.T ρ g x = -(ρ * QStab.sgn (x i)) := fun x => by
      rw [hg, QStab.T_smul, QStab.T_chi]; simp [QStab.chi_singleton]
    have hpt : (fun x => YuQ9.Spec.F9 (QStab.T ρ g x)) = fun _ => YuQ9.Spec.F9 ρ := by
      funext x; rw [hT x]; unfold YuQ9.Spec.F9
      rcases QStab.sgn_eq_or (x i) with hs | hs <;> rw [hs] <;> ring
    rw [hpt, QStab.E_const]

/-! ## 2. Odd-Degree Orthogonality and Linear/Cross Moment Bounds -/

private lemma chi_comp_not {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) :
    QStab.chi S (fun i => !x i) = (-1 : ℝ) ^ S.card * QStab.chi S x := by
  unfold QStab.chi
  have h : ∀ i : Fin N, QStab.sgn (!x i) = (-1 : ℝ) * QStab.sgn (x i) := fun i => by
    cases x i <;> simp [QStab.sgn]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const]

/-- An odd function (`F(-x) = -F(x)`) has zero Fourier coefficients on all even-size subsets. -/
private lemma fc_eq_zero_of_odd_of_even_card {N : ℕ} {F : (Fin N → Bool) → ℝ}
    (hodd : ∀ x, F (fun i => !x i) = -F x) {S : Finset (Fin N)} (heven : Even S.card) :
    QStab.fc F S = 0 := by
  unfold QStab.fc
  have h1 : QStab.E (fun x => F x * QStab.chi S x) =
      QStab.E (fun x => F (fun i => !x i) * QStab.chi S (fun i => !x i)) :=
    (QStab.E_comp_not (fun x => F x * QStab.chi S x)).symm
  have h2 : (fun x => F (fun i => !x i) * QStab.chi S (fun i => !x i)) =
      fun x => (-1 : ℝ) * (F x * QStab.chi S x) := by
    funext x
    rw [hodd x, chi_comp_not, heven.neg_one_pow, one_mul]
    ring
  rw [h2, QStab.E_smul] at h1
  linarith

/-- Odd-degree orthogonality bound: if `F` is odd and `h` has no degree `< 2` Fourier support,
then `|E[F · T_ρ h]| ≤ √(E[F²]) · ρ³ · √(E[h²])` for `0 ≤ ρ ≤ 1`. -/
private lemma abs_E_odd_mul_T_le {N : ℕ} {F h : (Fin N → Bool) → ℝ}
    (hodd : ∀ x, F (fun i => !x i) = -F x)
    (hh : ∀ S : Finset (Fin N), S.card < 2 → QStab.fc h S = 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |QStab.E (fun x => F x * QStab.T ρ h x)| ≤
      Real.sqrt (QStab.E (fun x => F x ^ 2)) * ρ ^ 3 * Real.sqrt (QStab.E (fun x => h x ^ 2)) := by
  let S3 : Finset (Finset (Fin N)) := Finset.univ.filter (fun S => 3 ≤ S.card)
  have hpl : QStab.E (fun x => F x * QStab.T ρ h x) =
      ∑ S ∈ S3, QStab.fc F S * QStab.fc (QStab.T ρ h) S := by
    rw [QStab.plancherel]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    have hlt3 : S.card < 3 := by
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
      exact hS
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt3) with hlt2 | hcard2
    · rw [QStab.fc_T, hh S hlt2, mul_zero, mul_zero]
    · rw [fc_eq_zero_of_odd_of_even_card hodd (by rw [hcard2]; exact even_two), zero_mul]
  have hcs : (∑ S ∈ S3, QStab.fc F S * QStab.fc (QStab.T ρ h) S) ^ 2 ≤
      (∑ S ∈ S3, QStab.fc F S ^ 2) * (∑ S ∈ S3, QStab.fc (QStab.T ρ h) S ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S3 (QStab.fc F) (QStab.fc (QStab.T ρ h))
  have hF_sq : ∑ S ∈ S3, QStab.fc F S ^ 2 ≤ QStab.E (fun x => F x ^ 2) := by
    calc ∑ S ∈ S3, QStab.fc F S ^ 2
        ≤ ∑ S : Finset (Fin N), QStab.fc F S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)
      _ = QStab.E (fun x => F x ^ 2) := by
          have := QStab.plancherel F F
          simp only [sq] at this ⊢
          exact this.symm
  have hR_sq : ∑ S ∈ S3, QStab.fc (QStab.T ρ h) S ^ 2 ≤
      ρ ^ 6 * QStab.E (fun x => h x ^ 2) := by
    calc ∑ S ∈ S3, QStab.fc (QStab.T ρ h) S ^ 2
        = ∑ S ∈ S3, (ρ ^ 2) ^ S.card * QStab.fc h S ^ 2 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [QStab.fc_T, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]
      _ ≤ ∑ S ∈ S3, (ρ ^ 2) ^ 3 * QStab.fc h S ^ 2 := by
          refine Finset.sum_le_sum fun S hS => ?_
          have h3 : 3 ≤ S.card := (Finset.mem_filter.mp hS).2
          have hpow : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 3 :=
            pow_le_pow_of_le_one (sq_nonneg ρ) (by nlinarith) h3
          exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = ρ ^ 6 * ∑ S ∈ S3, QStab.fc h S ^ 2 := by
          rw [← Finset.mul_sum]; ring_nf
      _ ≤ ρ ^ 6 * ∑ S : Finset (Fin N), QStab.fc h S ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)) (by positivity)
      _ = ρ ^ 6 * QStab.E (fun x => h x ^ 2) := by
          have := QStab.plancherel h h
          simp only [sq] at this ⊢
          rw [this]
  have hEF : 0 ≤ QStab.E (fun x => F x ^ 2) := QStab.HC.E_nonneg_of fun x => sq_nonneg _
  have hEh : 0 ≤ QStab.E (fun x => h x ^ 2) := QStab.HC.E_nonneg_of fun x => sq_nonneg _
  have hsq : QStab.E (fun x => F x * QStab.T ρ h x) ^ 2 ≤
      (Real.sqrt (QStab.E (fun x => F x ^ 2)) * ρ ^ 3 * Real.sqrt (QStab.E (fun x => h x ^ 2))) ^ 2 := by
    rw [hpl]
    calc (∑ S ∈ S3, QStab.fc F S * QStab.fc (QStab.T ρ h) S) ^ 2
        ≤ (∑ S ∈ S3, QStab.fc F S ^ 2) * (∑ S ∈ S3, QStab.fc (QStab.T ρ h) S ^ 2) := hcs
      _ ≤ QStab.E (fun x => F x ^ 2) * (ρ ^ 6 * QStab.E (fun x => h x ^ 2)) :=
          mul_le_mul hF_sq hR_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) hEF
      _ = (Real.sqrt (QStab.E (fun x => F x ^ 2)) * ρ ^ 3 *
            Real.sqrt (QStab.E (fun x => h x ^ 2))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hEF, Real.sq_sqrt hEh]; ring
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (QStab.E (fun x => F x * QStab.T ρ h x) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (QStab.E (fun x => F x ^ 2)) * ρ ^ 3 *
          Real.sqrt (QStab.E (fun x => h x ^ 2))) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (QStab.E (fun x => F x ^ 2)) * ρ ^ 3 *
          Real.sqrt (QStab.E (fun x => h x ^ 2)) :=
        Real.sqrt_sq (by positivity)

private lemma radSum_odd {N : ℕ} (a : Fin N → ℝ) (x : Fin N → Bool) :
    QStab.radSum a (fun i => !x i) = -QStab.radSum a x := by
  unfold QStab.radSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hxi : x i <;> simp [QStab.sgn, hxi]

private lemma E_radSum_mul_T_eq_zero {N : ℕ} (a : Fin N → ℝ) {h : (Fin N → Bool) → ℝ}
    (hh : ∀ S : Finset (Fin N), S.card < 2 → QStab.fc h S = 0) (ρ : ℝ) :
    QStab.E (fun x => QStab.radSum a x * QStab.T ρ h x) = 0 := by
  have h1 : (fun x => QStab.radSum a x * QStab.T ρ h x) =
      fun x => ∑ i : Fin N, a i * (QStab.T ρ h x * QStab.chi {i} x) := by
    funext x; unfold QStab.radSum; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [QStab.chi_singleton]; ring
  rw [h1, QStab.E_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [QStab.E_smul]
  change a i * QStab.fc (QStab.T ρ h) {i} = 0
  rw [QStab.fc_T, hh {i} (by simp), mul_zero, mul_zero]

private lemma E_sgn_mul_T_eq_zero {N : ℕ} (i₀ : Fin N) {h : (Fin N → Bool) → ℝ}
    (hh : ∀ S : Finset (Fin N), S.card < 2 → QStab.fc h S = 0) (ρ : ℝ) :
    QStab.E (fun x => QStab.sgn (x i₀) * QStab.T ρ h x) = 0 := by
  have h1 : (fun x => QStab.sgn (x i₀) * QStab.T ρ h x) =
      fun x => QStab.T ρ h x * QStab.chi {i₀} x := by
    funext x; rw [QStab.chi_singleton]; ring
  rw [h1]
  change QStab.fc (QStab.T ρ h) {i₀} = 0
  rw [QStab.fc_T, hh {i₀} (by simp), mul_zero]

private lemma sgn_sq (b : Bool) : QStab.sgn b ^ 2 = 1 := by
  cases b <;> simp [QStab.sgn]

/-- Rademacher even-moment bounds for `Y = radSum a` with `pow_sum a 2 = v`. -/
private lemma radSum_even_moments {N : ℕ} {a : Fin N → ℝ} {v : ℝ}
    (hpow : QStab.pow_sum a 2 = v) :
    let Y := QStab.radSum a
    QStab.E (fun x => Y x ^ 2) = v ∧
    QStab.E (fun x => Y x ^ 4) ≤ 3 * v ^ 2 ∧
    QStab.E (fun x => Y x ^ 6) ≤ 15 * v ^ 3 ∧
    QStab.E (fun x => Y x ^ 8) ≤ 105 * v ^ 4 ∧
    QStab.E (fun x => Y x ^ 10) ≤ 945 * v ^ 5 ∧
    QStab.E (fun x => Y x ^ 12) ≤ 10395 * v ^ 6 ∧
    QStab.E (fun x => Y x ^ 14) ≤ 135135 * v ^ 7 := by
  intro Y
  have h2 := QStab.E_radSum_pow_two a
  have h4 := QStab.E_radSum_pow_le a 2
  have h6 := QStab.E_radSum_pow_le a 3
  have h8 := QStab.E_radSum_pow_le a 4
  have h10 := QStab.E_radSum_pow_le a 5
  have h12 := QStab.E_radSum_pow_le a 6
  have h14 := QStab.E_radSum_pow_le a 7
  rw [hpow] at h2 h4 h6 h8 h10 h12 h14
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show Nat.doubleFactorial 3 = 3 by decide] using h4
  · simpa [show Nat.doubleFactorial 5 = 15 by decide] using h6
  · simpa [show Nat.doubleFactorial 7 = 105 by decide] using h8
  · simpa [show Nat.doubleFactorial 9 = 945 by decide] using h10
  · simpa [show Nat.doubleFactorial 11 = 10395 by decide] using h12
  · simpa [show Nat.doubleFactorial 13 = 135135 by decide] using h14

/-- `j = 0`: `E[L^m] ≤ ub_m(β, v)` for `m ∈ {4, 6, 8}` when `L = β x_{i₀} + Y`. -/
private lemma linear_even_moment_bounds {N : ℕ} (i₀ : Fin N)
    {L : (Fin N → Bool) → ℝ} {a : Fin N → ℝ} {β v : ℝ}
    (hL_split : ∀ x, L x = β * QStab.sgn (x i₀) + QStab.radSum a x)
    (hY_indep : ∀ x b, QStab.radSum a (Function.update x i₀ b) = QStab.radSum a x)
    (hpow : QStab.pow_sum a 2 = v) :
    QStab.E (fun x => L x ^ 4) ≤ ub4R β v ∧
    QStab.E (fun x => L x ^ 6) ≤ ub6R β v ∧
    QStab.E (fun x => L x ^ 8) ≤ ub8R β v := by
  set Y := QStab.radSum a
  obtain ⟨hY2, hY4, hY6, hY8, _, _, _⟩ := radSum_even_moments hpow
  have hL_pow_avg : ∀ m : ℕ, QStab.E (fun x => L x ^ m) =
      QStab.E (fun x => ((Y x + β) ^ m + (Y x - β) ^ m) / 2) := fun m => by
    rw [E_eq_avg_update i₀]
    congr 1; funext x
    rw [hL_split, hL_split, Function.update_self, Function.update_self, hY_indep, hY_indep]
    simp only [QStab.sgn, if_true, Bool.false_eq_true, if_false]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hL_pow_avg 4,
      show (fun x => ((Y x + β) ^ 4 + (Y x - β) ^ 4) / 2) =
        fun x => β ^ 4 + 6 * β ^ 2 * Y x ^ 2 + Y x ^ 4 from funext fun x => by ring,
      QStab.E_add, QStab.E_add, QStab.E_const, QStab.E_smul, hY2]
    unfold ub4R; linarith only [hY4]
  · rw [hL_pow_avg 6,
      show (fun x => ((Y x + β) ^ 6 + (Y x - β) ^ 6) / 2) =
        fun x => β ^ 6 + 15 * β ^ 4 * Y x ^ 2 + 15 * β ^ 2 * Y x ^ 4 + Y x ^ 6 from
        funext fun x => by ring,
      QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_const, QStab.E_smul, QStab.E_smul, hY2]
    have h4 : 15 * β ^ 2 * QStab.E (fun x => Y x ^ 4) ≤ 15 * β ^ 2 * (3 * v ^ 2) :=
      mul_le_mul_of_nonneg_left hY4 (by positivity)
    unfold ub6R; linarith only [h4, hY6]
  · rw [hL_pow_avg 8,
      show (fun x => ((Y x + β) ^ 8 + (Y x - β) ^ 8) / 2) =
        fun x => β ^ 8 + 28 * β ^ 6 * Y x ^ 2 + 70 * β ^ 4 * Y x ^ 4 +
          28 * β ^ 2 * Y x ^ 6 + Y x ^ 8 from funext fun x => by ring,
      QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
      QStab.E_const, QStab.E_smul, QStab.E_smul, QStab.E_smul, hY2]
    have h4 : 70 * β ^ 4 * QStab.E (fun x => Y x ^ 4) ≤ 70 * β ^ 4 * (3 * v ^ 2) :=
      mul_le_mul_of_nonneg_left hY4 (by positivity)
    have h6 : 28 * β ^ 2 * QStab.E (fun x => Y x ^ 6) ≤ 28 * β ^ 2 * (15 * v ^ 3) :=
      mul_le_mul_of_nonneg_left hY6 (by positivity)
    unfold ub8R; linarith only [h4, h6, hY8]

/-- `j = 1`: odd-degree orthogonality bounds `|E[L^{m-1} T_ρ h]| ≤ M_m(β, v) · ρ³ √e` for `m ∈ {4, 6, 8}`. -/
private lemma odd_cross_bounds {N : ℕ} (i₀ : Fin N)
    {L h : (Fin N → Bool) → ℝ} {a : Fin N → ℝ} {β v e ρ : ℝ}
    (hβ_nn : 0 ≤ β) (hv_nn : 0 ≤ v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL_split : ∀ x, L x = β * QStab.sgn (x i₀) + QStab.radSum a x)
    (hpow : QStab.pow_sum a 2 = v)
    (hh_supp : ∀ S : Finset (Fin N), S.card < 2 → QStab.fc h S = 0)
    (hEh2 : QStab.E (fun x => h x ^ 2) = e) :
    let R := QStab.T ρ h
    |QStab.E (fun x => L x ^ 3 * R x)| ≤ M4NumR β v * ρ ^ 3 * Real.sqrt e ∧
    |QStab.E (fun x => L x ^ 5 * R x)| ≤ M6NumR β v * ρ ^ 3 * Real.sqrt e ∧
    |QStab.E (fun x => L x ^ 7 * R x)| ≤ M8NumR β v * ρ ^ 3 * Real.sqrt e := by
  intro R
  set Y := QStab.radSum a
  obtain ⟨hY2, hY4, hY6, hY8, hY10, hY12, hY14⟩ := radSum_even_moments hpow
  have hY_odd : ∀ x, Y (fun i => !x i) = -Y x := radSum_odd a
  have hs_odd : ∀ x : Fin N → Bool, QStab.sgn (!x i₀) = -QStab.sgn (x i₀) := fun x => by
    cases x i₀ <;> simp [QStab.sgn]
  have hER_s : QStab.E (fun x => QStab.sgn (x i₀) * R x) = 0 := E_sgn_mul_T_eq_zero i₀ hh_supp ρ
  have hER_Y : QStab.E (fun x => Y x * R x) = 0 := E_radSum_mul_T_eq_zero a hh_supp ρ
  have hF2 : |QStab.E (fun x => (QStab.sgn (x i₀) * (Y x ^ 2 - v)) * R x)| ≤
      Real.sqrt 2 * v * ρ ^ 3 * Real.sqrt e := by
    have hodd : ∀ x : Fin N → Bool, QStab.sgn (!x i₀) * (Y (fun i => !x i) ^ 2 - v) =
        -(QStab.sgn (x i₀) * (Y x ^ 2 - v)) := fun x => by rw [hs_odd, hY_odd]; ring
    have hb := abs_E_odd_mul_T_le (F := fun x => QStab.sgn (x i₀) * (Y x ^ 2 - v)) hodd hh_supp hρ0 hρ1
    rw [hEh2] at hb
    have hsq : QStab.E (fun x => (QStab.sgn (x i₀) * (Y x ^ 2 - v)) ^ 2) ≤ 2 * v ^ 2 := by
      have heq : (fun x => (QStab.sgn (x i₀) * (Y x ^ 2 - v)) ^ 2) =
          fun x => Y x ^ 4 + (-2 * v) * Y x ^ 2 + v ^ 2 := by
        funext x; rw [mul_pow, sgn_sq, one_mul]; ring
      rw [heq, QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_const, hY2]
      linarith only [hY4]
    have hrt : Real.sqrt (QStab.E (fun x => (QStab.sgn (x i₀) * (Y x ^ 2 - v)) ^ 2)) ≤
        Real.sqrt 2 * v := by
      calc _ ≤ Real.sqrt (2 * v ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * v := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hv_nn]
    exact le_trans hb (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrt (by positivity)) (Real.sqrt_nonneg _))
  have hF3 : |QStab.E (fun x => Y x ^ 3 * R x)| ≤
      Real.sqrt 15 * (v * Real.sqrt v) * ρ ^ 3 * Real.sqrt e := by
    have hodd : ∀ x : Fin N → Bool, Y (fun i => !x i) ^ 3 = -(Y x ^ 3) := fun x => by rw [hY_odd]; ring
    have hb := abs_E_odd_mul_T_le (F := fun x => Y x ^ 3) hodd hh_supp hρ0 hρ1
    rw [hEh2] at hb
    have hrt : Real.sqrt (QStab.E (fun x => (Y x ^ 3) ^ 2)) ≤ Real.sqrt 15 * (v * Real.sqrt v) := by
      have hsq : QStab.E (fun x => (Y x ^ 3) ^ 2) ≤ 15 * v ^ 3 := by
        simpa only [show ∀ x, (Y x ^ 3) ^ 2 = Y x ^ 6 from fun x => by ring] using hY6
      calc _ ≤ Real.sqrt (15 * v ^ 3) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 15 * (v * Real.sqrt v) := by
            rw [show (15 : ℝ) * v ^ 3 = 15 * (v ^ 2 * v) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv_nn]
    exact le_trans hb (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrt (by positivity)) (Real.sqrt_nonneg _))
  have hF4 : |QStab.E (fun x => (QStab.sgn (x i₀) * Y x ^ 4) * R x)| ≤
      Real.sqrt 105 * v ^ 2 * ρ ^ 3 * Real.sqrt e := by
    have hodd : ∀ x : Fin N → Bool, QStab.sgn (!x i₀) * Y (fun i => !x i) ^ 4 =
        -(QStab.sgn (x i₀) * Y x ^ 4) := fun x => by rw [hs_odd, hY_odd]; ring
    have hb := abs_E_odd_mul_T_le (F := fun x => QStab.sgn (x i₀) * Y x ^ 4) hodd hh_supp hρ0 hρ1
    rw [hEh2] at hb
    have hrt : Real.sqrt (QStab.E (fun x => (QStab.sgn (x i₀) * Y x ^ 4) ^ 2)) ≤
        Real.sqrt 105 * v ^ 2 := by
      have hsq : QStab.E (fun x => (QStab.sgn (x i₀) * Y x ^ 4) ^ 2) ≤ 105 * v ^ 4 := by
        simpa only [show ∀ x, (QStab.sgn (x i₀) * Y x ^ 4) ^ 2 = Y x ^ 8 from
          fun x => by rw [mul_pow, sgn_sq, one_mul]; ring] using hY8
      calc _ ≤ Real.sqrt (105 * v ^ 4) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 105 * v ^ 2 := by
            rw [show (105 : ℝ) * v ^ 4 = 105 * (v ^ 2) ^ 2 by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg v)]
    exact le_trans hb (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrt (by positivity)) (Real.sqrt_nonneg _))
  have hF5 : |QStab.E (fun x => Y x ^ 5 * R x)| ≤
      Real.sqrt 945 * (v ^ 2 * Real.sqrt v) * ρ ^ 3 * Real.sqrt e := by
    have hodd : ∀ x : Fin N → Bool, Y (fun i => !x i) ^ 5 = -(Y x ^ 5) := fun x => by rw [hY_odd]; ring
    have hb := abs_E_odd_mul_T_le (F := fun x => Y x ^ 5) hodd hh_supp hρ0 hρ1
    rw [hEh2] at hb
    have hrt : Real.sqrt (QStab.E (fun x => (Y x ^ 5) ^ 2)) ≤
        Real.sqrt 945 * (v ^ 2 * Real.sqrt v) := by
      have hsq : QStab.E (fun x => (Y x ^ 5) ^ 2) ≤ 945 * v ^ 5 := by
        simpa only [show ∀ x, (Y x ^ 5) ^ 2 = Y x ^ 10 from fun x => by ring] using hY10
      calc _ ≤ Real.sqrt (945 * v ^ 5) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 945 * (v ^ 2 * Real.sqrt v) := by
            rw [show (945 : ℝ) * v ^ 5 = 945 * ((v ^ 2) ^ 2 * v) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg v)]
    exact le_trans hb (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrt (by positivity)) (Real.sqrt_nonneg _))
  have hF6 : |QStab.E (fun x => (QStab.sgn (x i₀) * Y x ^ 6) * R x)| ≤
      Real.sqrt 10395 * v ^ 3 * ρ ^ 3 * Real.sqrt e := by
    have hodd : ∀ x : Fin N → Bool, QStab.sgn (!x i₀) * Y (fun i => !x i) ^ 6 =
        -(QStab.sgn (x i₀) * Y x ^ 6) := fun x => by rw [hs_odd, hY_odd]; ring
    have hb := abs_E_odd_mul_T_le (F := fun x => QStab.sgn (x i₀) * Y x ^ 6) hodd hh_supp hρ0 hρ1
    rw [hEh2] at hb
    have hrt : Real.sqrt (QStab.E (fun x => (QStab.sgn (x i₀) * Y x ^ 6) ^ 2)) ≤
        Real.sqrt 10395 * v ^ 3 := by
      have hsq : QStab.E (fun x => (QStab.sgn (x i₀) * Y x ^ 6) ^ 2) ≤ 10395 * v ^ 6 := by
        simpa only [show ∀ x, (QStab.sgn (x i₀) * Y x ^ 6) ^ 2 = Y x ^ 12 from
          fun x => by rw [mul_pow, sgn_sq, one_mul]; ring] using hY12
      calc _ ≤ Real.sqrt (10395 * v ^ 6) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 10395 * v ^ 3 := by
            rw [show (10395 : ℝ) * v ^ 6 = 10395 * (v ^ 3) ^ 2 by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq (pow_nonneg hv_nn 3)]
    exact le_trans hb (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrt (by positivity)) (Real.sqrt_nonneg _))
  have hF7 : |QStab.E (fun x => Y x ^ 7 * R x)| ≤
      Real.sqrt 135135 * (v ^ 3 * Real.sqrt v) * ρ ^ 3 * Real.sqrt e := by
    have hodd : ∀ x : Fin N → Bool, Y (fun i => !x i) ^ 7 = -(Y x ^ 7) := fun x => by rw [hY_odd]; ring
    have hb := abs_E_odd_mul_T_le (F := fun x => Y x ^ 7) hodd hh_supp hρ0 hρ1
    rw [hEh2] at hb
    have hrt : Real.sqrt (QStab.E (fun x => (Y x ^ 7) ^ 2)) ≤
        Real.sqrt 135135 * (v ^ 3 * Real.sqrt v) := by
      have hsq : QStab.E (fun x => (Y x ^ 7) ^ 2) ≤ 135135 * v ^ 7 := by
        simpa only [show ∀ x, (Y x ^ 7) ^ 2 = Y x ^ 14 from fun x => by ring] using hY14
      calc _ ≤ Real.sqrt (135135 * v ^ 7) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 135135 * (v ^ 3 * Real.sqrt v) := by
            rw [show (135135 : ℝ) * v ^ 7 = 135135 * ((v ^ 3) ^ 2 * v) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (pow_nonneg hv_nn 3)]
    exact le_trans hb (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrt (by positivity)) (Real.sqrt_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · have hexp : (fun x => L x ^ 3 * R x) =
        fun x => (β ^ 3 + 3 * β * v) * (QStab.sgn (x i₀) * R x) +
                 (3 * β ^ 2) * (Y x * R x) +
                 (3 * β) * ((QStab.sgn (x i₀) * (Y x ^ 2 - v)) * R x) +
                 Y x ^ 3 * R x := by
      funext x; rw [hL_split x]
      rcases QStab.sgn_eq_or (x i₀) with hs | hs <;> rw [hs] <;> ring
    rw [hexp, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_smul,
        hER_s, hER_Y, mul_zero, mul_zero, zero_add, zero_add]
    calc |(3 * β) * QStab.E (fun x => QStab.sgn (x i₀) * (Y x ^ 2 - v) * R x) +
            QStab.E (fun x => Y x ^ 3 * R x)|
        ≤ |(3 * β) * QStab.E (fun x => QStab.sgn (x i₀) * (Y x ^ 2 - v) * R x)| +
            |QStab.E (fun x => Y x ^ 3 * R x)| := abs_add_le _ _
      _ = (3 * β) * |QStab.E (fun x => QStab.sgn (x i₀) * (Y x ^ 2 - v) * R x)| +
            |QStab.E (fun x => Y x ^ 3 * R x)| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (3 * β) * (Real.sqrt 2 * v * ρ ^ 3 * Real.sqrt e) +
            Real.sqrt 15 * (v * Real.sqrt v) * ρ ^ 3 * Real.sqrt e :=
          add_le_add (mul_le_mul_of_nonneg_left hF2 (by positivity)) hF3
      _ = M4NumR β v * ρ ^ 3 * Real.sqrt e := by unfold M4NumR; ring
  · have hexp : (fun x => L x ^ 5 * R x) =
        fun x => (β ^ 5 + 10 * β ^ 3 * v) * (QStab.sgn (x i₀) * R x) +
                 (5 * β ^ 4) * (Y x * R x) +
                 (10 * β ^ 3) * ((QStab.sgn (x i₀) * (Y x ^ 2 - v)) * R x) +
                 (10 * β ^ 2) * (Y x ^ 3 * R x) +
                 (5 * β) * ((QStab.sgn (x i₀) * Y x ^ 4) * R x) +
                 Y x ^ 5 * R x := by
      funext x; rw [hL_split x]
      rcases QStab.sgn_eq_or (x i₀) with hs | hs <;> rw [hs] <;> ring
    rw [hexp, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
        QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul,
        hER_s, hER_Y, mul_zero, mul_zero, zero_add, zero_add]
    set E2 := QStab.E (fun x => QStab.sgn (x i₀) * (Y x ^ 2 - v) * R x)
    set E3 := QStab.E (fun x => Y x ^ 3 * R x)
    set E4 := QStab.E (fun x => QStab.sgn (x i₀) * Y x ^ 4 * R x)
    set E5 := QStab.E (fun x => Y x ^ 5 * R x)
    have ha2 : |(10 * β ^ 3) * E2| = (10 * β ^ 3) * |E2| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha3 : |(10 * β ^ 2) * E3| = (10 * β ^ 2) * |E3| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha4 : |(5 * β) * E4| = (5 * β) * |E4| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb2 := mul_le_mul_of_nonneg_left hF2 (by positivity : 0 ≤ 10 * β ^ 3)
    have hb3 := mul_le_mul_of_nonneg_left hF3 (by positivity : 0 ≤ 10 * β ^ 2)
    have hb4 := mul_le_mul_of_nonneg_left hF4 (by positivity : 0 ≤ 5 * β)
    have htri : |(10 * β ^ 3) * E2 + (10 * β ^ 2) * E3 + (5 * β) * E4 + E5| ≤
        (10 * β ^ 3) * |E2| + (10 * β ^ 2) * |E3| + (5 * β) * |E4| + |E5| := by
      linarith only [abs_add_le ((10 * β ^ 3) * E2 + (10 * β ^ 2) * E3 + (5 * β) * E4) E5,
        abs_add_le ((10 * β ^ 3) * E2 + (10 * β ^ 2) * E3) ((5 * β) * E4),
        abs_add_le ((10 * β ^ 3) * E2) ((10 * β ^ 2) * E3), ha2, ha3, ha4]
    have hgoal : (10 * β ^ 3) * |E2| + (10 * β ^ 2) * |E3| + (5 * β) * |E4| + |E5| ≤
        M6NumR β v * ρ ^ 3 * Real.sqrt e := by
      unfold M6NumR
      linarith only [hb2, hb3, hb4, hF5]
    exact le_trans htri hgoal
  · have hexp : (fun x => L x ^ 7 * R x) =
        fun x => (β ^ 7 + 21 * β ^ 5 * v) * (QStab.sgn (x i₀) * R x) +
                 (7 * β ^ 6) * (Y x * R x) +
                 (21 * β ^ 5) * ((QStab.sgn (x i₀) * (Y x ^ 2 - v)) * R x) +
                 (35 * β ^ 4) * (Y x ^ 3 * R x) +
                 (35 * β ^ 3) * ((QStab.sgn (x i₀) * Y x ^ 4) * R x) +
                 (21 * β ^ 2) * (Y x ^ 5 * R x) +
                 (7 * β) * ((QStab.sgn (x i₀) * Y x ^ 6) * R x) +
                 Y x ^ 7 * R x := by
      funext x; rw [hL_split x]
      rcases QStab.sgn_eq_or (x i₀) with hs | hs <;> rw [hs] <;> ring
    rw [hexp, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
        QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul,
        hER_s, hER_Y, mul_zero, mul_zero, zero_add, zero_add]
    set E2 := QStab.E (fun x => QStab.sgn (x i₀) * (Y x ^ 2 - v) * R x)
    set E3 := QStab.E (fun x => Y x ^ 3 * R x)
    set E4 := QStab.E (fun x => QStab.sgn (x i₀) * Y x ^ 4 * R x)
    set E5 := QStab.E (fun x => Y x ^ 5 * R x)
    set E6 := QStab.E (fun x => QStab.sgn (x i₀) * Y x ^ 6 * R x)
    set E7 := QStab.E (fun x => Y x ^ 7 * R x)
    have ha2 : |(21 * β ^ 5) * E2| = (21 * β ^ 5) * |E2| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha3 : |(35 * β ^ 4) * E3| = (35 * β ^ 4) * |E3| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha4 : |(35 * β ^ 3) * E4| = (35 * β ^ 3) * |E4| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha5 : |(21 * β ^ 2) * E5| = (21 * β ^ 2) * |E5| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha6 : |(7 * β) * E6| = (7 * β) * |E6| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb2 := mul_le_mul_of_nonneg_left hF2 (by positivity : 0 ≤ 21 * β ^ 5)
    have hb3 := mul_le_mul_of_nonneg_left hF3 (by positivity : 0 ≤ 35 * β ^ 4)
    have hb4 := mul_le_mul_of_nonneg_left hF4 (by positivity : 0 ≤ 35 * β ^ 3)
    have hb5 := mul_le_mul_of_nonneg_left hF5 (by positivity : 0 ≤ 21 * β ^ 2)
    have hb6 := mul_le_mul_of_nonneg_left hF6 (by positivity : 0 ≤ 7 * β)
    have htri : |(21 * β ^ 5) * E2 + (35 * β ^ 4) * E3 + (35 * β ^ 3) * E4 +
        (21 * β ^ 2) * E5 + (7 * β) * E6 + E7| ≤
        (21 * β ^ 5) * |E2| + (35 * β ^ 4) * |E3| + (35 * β ^ 3) * |E4| +
        (21 * β ^ 2) * |E5| + (7 * β) * |E6| + |E7| := by
      linarith only [
        abs_add_le ((21 * β ^ 5) * E2 + (35 * β ^ 4) * E3 + (35 * β ^ 3) * E4 + (21 * β ^ 2) * E5 + (7 * β) * E6) E7,
        abs_add_le ((21 * β ^ 5) * E2 + (35 * β ^ 4) * E3 + (35 * β ^ 3) * E4 + (21 * β ^ 2) * E5) ((7 * β) * E6),
        abs_add_le ((21 * β ^ 5) * E2 + (35 * β ^ 4) * E3 + (35 * β ^ 3) * E4) ((21 * β ^ 2) * E5),
        abs_add_le ((21 * β ^ 5) * E2 + (35 * β ^ 4) * E3) ((35 * β ^ 3) * E4),
        abs_add_le ((21 * β ^ 5) * E2) ((35 * β ^ 4) * E3),
        ha2, ha3, ha4, ha5, ha6]
    have hgoal : (21 * β ^ 5) * |E2| + (35 * β ^ 4) * |E3| + (35 * β ^ 3) * |E4| +
        (21 * β ^ 2) * |E5| + (7 * β) * |E6| + |E7| ≤ M8NumR β v * ρ ^ 3 * Real.sqrt e := by
      unfold M8NumR
      linarith only [hb2, hb3, hb4, hb5, hb6, hF7]
    exact le_trans htri hgoal

/-- Combine `j = 0`, `j = 1`, and `j ≥ 2` bounds into `E[(ρ L + R)^m] - ρ^m ≤ contrib_m(ρ) * D`. -/
private lemma moment_deficit_bounds {N : ℕ} {L R : (Fin N → Bool) → ℝ} {ρ e D : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (he0 : 0 < e) (he1 : e ≤ 1)
    (hD_ge : ρ ^ 2 * (1 - ρ ^ 2) * e ≤ D)
    (hEL4_k : QStab.E (fun x => L x ^ 4) - 1 ≤ (K4Cap : ℝ) * e)
    (hEL6_k : QStab.E (fun x => L x ^ 6) - 1 ≤ (K6Cap : ℝ) * e)
    (hEL8_k : QStab.E (fun x => L x ^ 8) - 1 ≤ (K8Cap : ℝ) * e)
    (hEL4_A : QStab.E (fun x => L x ^ 4) ≤ A4R ^ 4)
    (hEL6_A : QStab.E (fun x => L x ^ 6) ≤ A6R ^ 6)
    (hEL8_A : QStab.E (fun x => L x ^ 8) ≤ A8R ^ 8)
    (hL3R : |QStab.E (fun x => L x ^ 3 * R x)| ≤ (M4Cap : ℝ) * ρ ^ 3 * e)
    (hL5R : |QStab.E (fun x => L x ^ 5 * R x)| ≤ (M6Cap : ℝ) * ρ ^ 3 * e)
    (hL7R : |QStab.E (fun x => L x ^ 7 * R x)| ≤ (M8Cap : ℝ) * ρ ^ 3 * e)
    (hER4 : QStab.E (fun x => R x ^ 4) ≤ (3 * ρ ^ 2 * Real.sqrt e) ^ 4)
    (hER6 : QStab.E (fun x => R x ^ 6) ≤ (5 * ρ ^ 2 * Real.sqrt e) ^ 6)
    (hER8 : QStab.E (fun x => R x ^ 8) ≤ (7 * ρ ^ 2 * Real.sqrt e) ^ 8) :
    QStab.E (fun x => (ρ * L x + R x) ^ 4) - ρ ^ 4 ≤ contrib4R ρ * D ∧
    QStab.E (fun x => (ρ * L x + R x) ^ 6) - ρ ^ 6 ≤ contrib6R ρ * D ∧
    QStab.E (fun x => (ρ * L x + R x) ^ 8) - ρ ^ 8 ≤ contrib8R ρ * D := by
  have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hρ2e_le : ρ ^ 2 * e ≤ D / (1 - ρ ^ 2) := (le_div_iff₀ h1mρ2_pos).mpr (by linarith)
  have hsqe_pow : ∀ j : ℕ, 2 ≤ j → Real.sqrt e ^ j ≤ e := fun j hj => by
    have h1 : Real.sqrt e ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt he1
    calc Real.sqrt e ^ j = Real.sqrt e ^ 2 * Real.sqrt e ^ (j - 2) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
      _ = e * Real.sqrt e ^ (j - 2) := by rw [Real.sq_sqrt he0.le]
      _ ≤ e * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (Real.sqrt_nonneg _) h1) he0.le
      _ = e := mul_one e
  have ht3_bound : ∀ {m j binom : ℕ} {A : ℝ},
      Even m → 0 < m → 2 ≤ j → j ≤ m → 0 ≤ A →
      QStab.E (fun x => L x ^ m) ≤ A ^ m →
      QStab.E (fun x => R x ^ m) ≤ (((m - 1 : ℕ) : ℝ) * ρ ^ 2 * Real.sqrt e) ^ m →
      (binom : ℝ) * ρ ^ (m - j) * QStab.E (fun x => L x ^ (m - j) * R x ^ j) ≤
        t3TermR binom A m j ρ * (ρ ^ 2 * e) := by
    intro m j binom A hm_ev hm_pos hj2 hjm hA hELm hERm
    have hhold := abs_E_mul_pow_le hm_ev hm_pos hjm hA (by positivity) hELm hERm
    have hE_le := le_trans (le_abs_self _) hhold
    have hpow_ρ : ρ ^ (m - j) * (ρ ^ 2) ^ j = ρ ^ (m + j - 2) * ρ ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    calc (binom : ℝ) * ρ ^ (m - j) * QStab.E (fun x => L x ^ (m - j) * R x ^ j)
        ≤ (binom : ℝ) * ρ ^ (m - j) * (A ^ (m - j) * (((m - 1 : ℕ) : ℝ) * ρ ^ 2 * Real.sqrt e) ^ j) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = (binom : ℝ) * A ^ (m - j) * (((m - 1 : ℕ) : ℝ) ^ j * (ρ ^ (m - j) * (ρ ^ 2) ^ j)) *
            Real.sqrt e ^ j := by rw [mul_pow, mul_pow]; ring
      _ ≤ (binom : ℝ) * A ^ (m - j) * (((m - 1 : ℕ) : ℝ) ^ j * (ρ ^ (m - j) * (ρ ^ 2) ^ j)) * e :=
          mul_le_mul_of_nonneg_left (hsqe_pow j hj2) (by positivity)
      _ = t3TermR binom A m j ρ * (ρ ^ 2 * e) := by unfold t3TermR; rw [hpow_ρ]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hexp : QStab.E (fun x => (ρ * L x + R x) ^ 4) - ρ ^ 4 =
        ρ ^ 4 * (QStab.E (fun x => L x ^ 4) - 1) +
        4 * ρ ^ 3 * QStab.E (fun x => L x ^ 3 * R x) +
        (6 : ℕ) * ρ ^ (4 - 2) * QStab.E (fun x => L x ^ (4 - 2) * R x ^ 2) +
        (4 : ℕ) * ρ ^ (4 - 3) * QStab.E (fun x => L x ^ (4 - 3) * R x ^ 3) +
        (1 : ℕ) * ρ ^ (4 - 4) * QStab.E (fun x => L x ^ (4 - 4) * R x ^ 4) := by
      have hf : (fun x => (ρ * L x + R x) ^ 4) = fun x =>
          ρ ^ 4 * L x ^ 4 + 4 * ρ ^ 3 * (L x ^ 3 * R x) +
          (6 : ℕ) * ρ ^ (4 - 2) * (L x ^ (4 - 2) * R x ^ 2) +
          (4 : ℕ) * ρ ^ (4 - 3) * (L x ^ (4 - 3) * R x ^ 3) +
          (1 : ℕ) * ρ ^ (4 - 4) * (L x ^ (4 - 4) * R x ^ 4) := by
        funext x; norm_num; ring
      rw [hf, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
          QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul]
      ring
    have hj0 : ρ ^ 4 * (QStab.E (fun x => L x ^ 4) - 1) ≤ (K4Cap : ℝ) * ρ ^ 2 * (ρ ^ 2 * e) := by
      calc _ ≤ ρ ^ 4 * ((K4Cap : ℝ) * e) := mul_le_mul_of_nonneg_left hEL4_k (by positivity)
        _ = (K4Cap : ℝ) * ρ ^ 2 * (ρ ^ 2 * e) := by ring
    have hj1 : 4 * ρ ^ 3 * QStab.E (fun x => L x ^ 3 * R x) ≤
        (4 * (M4Cap : ℝ)) * ρ ^ 4 * (ρ ^ 2 * e) := by
      calc _ ≤ 4 * ρ ^ 3 * ((M4Cap : ℝ) * ρ ^ 3 * e) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hL3R) (by positivity)
        _ = (4 * (M4Cap : ℝ)) * ρ ^ 4 * (ρ ^ 2 * e) := by ring
    have hR4' : QStab.E (fun x => R x ^ 4) ≤ (((4 - 1 : ℕ) : ℝ) * ρ ^ 2 * Real.sqrt e) ^ 4 := by
      simpa using hER4
    have hj2 := ht3_bound (by decide : Even 4) (by decide) (by decide : 2 ≤ 2) (by decide)
      A4R_pos.le hEL4_A hR4' (binom := 6)
    have hj3 := ht3_bound (by decide : Even 4) (by decide) (by decide : 2 ≤ 3) (by decide)
      A4R_pos.le hEL4_A hR4' (binom := 4)
    have hj4 := ht3_bound (by decide : Even 4) (by decide) (by decide : 2 ≤ 4) (by decide)
      A4R_pos.le hEL4_A hR4' (binom := 1)
    have hnum_nn : 0 ≤ (K4Cap : ℝ) * ρ ^ 2 + (4 * (M4Cap : ℝ)) * ρ ^ 4 +
        (t3TermR 6 A4R 4 2 ρ + t3TermR 4 A4R 4 3 ρ + t3TermR 1 A4R 4 4 ρ) := by
      unfold t3TermR; have := A4R_pos.le; positivity
    calc QStab.E (fun x => (ρ * L x + R x) ^ 4) - ρ ^ 4
        ≤ ((K4Cap : ℝ) * ρ ^ 2 + (4 * (M4Cap : ℝ)) * ρ ^ 4 +
            (t3TermR 6 A4R 4 2 ρ + t3TermR 4 A4R 4 3 ρ + t3TermR 1 A4R 4 4 ρ)) * (ρ ^ 2 * e) := by
          rw [hexp]; linarith only [hj0, hj1, hj2, hj3, hj4]
      _ ≤ _ * (D / (1 - ρ ^ 2)) := mul_le_mul_of_nonneg_left hρ2e_le hnum_nn
      _ = contrib4R ρ * D := by unfold contrib4R; ring
  · have hexp : QStab.E (fun x => (ρ * L x + R x) ^ 6) - ρ ^ 6 =
        ρ ^ 6 * (QStab.E (fun x => L x ^ 6) - 1) +
        6 * ρ ^ 5 * QStab.E (fun x => L x ^ 5 * R x) +
        (15 : ℕ) * ρ ^ (6 - 2) * QStab.E (fun x => L x ^ (6 - 2) * R x ^ 2) +
        (20 : ℕ) * ρ ^ (6 - 3) * QStab.E (fun x => L x ^ (6 - 3) * R x ^ 3) +
        (15 : ℕ) * ρ ^ (6 - 4) * QStab.E (fun x => L x ^ (6 - 4) * R x ^ 4) +
        (6 : ℕ) * ρ ^ (6 - 5) * QStab.E (fun x => L x ^ (6 - 5) * R x ^ 5) +
        (1 : ℕ) * ρ ^ (6 - 6) * QStab.E (fun x => L x ^ (6 - 6) * R x ^ 6) := by
      have hf : (fun x => (ρ * L x + R x) ^ 6) = fun x =>
          ρ ^ 6 * L x ^ 6 + 6 * ρ ^ 5 * (L x ^ 5 * R x) +
          (15 : ℕ) * ρ ^ (6 - 2) * (L x ^ (6 - 2) * R x ^ 2) +
          (20 : ℕ) * ρ ^ (6 - 3) * (L x ^ (6 - 3) * R x ^ 3) +
          (15 : ℕ) * ρ ^ (6 - 4) * (L x ^ (6 - 4) * R x ^ 4) +
          (6 : ℕ) * ρ ^ (6 - 5) * (L x ^ (6 - 5) * R x ^ 5) +
          (1 : ℕ) * ρ ^ (6 - 6) * (L x ^ (6 - 6) * R x ^ 6) := by
        funext x; norm_num; ring
      rw [hf, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
          QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul,
          QStab.E_smul]
      ring
    have hj0 : ρ ^ 6 * (QStab.E (fun x => L x ^ 6) - 1) ≤ (K6Cap : ℝ) * ρ ^ 4 * (ρ ^ 2 * e) := by
      calc _ ≤ ρ ^ 6 * ((K6Cap : ℝ) * e) := mul_le_mul_of_nonneg_left hEL6_k (by positivity)
        _ = (K6Cap : ℝ) * ρ ^ 4 * (ρ ^ 2 * e) := by ring
    have hj1 : 6 * ρ ^ 5 * QStab.E (fun x => L x ^ 5 * R x) ≤
        (6 * (M6Cap : ℝ)) * ρ ^ 6 * (ρ ^ 2 * e) := by
      calc _ ≤ 6 * ρ ^ 5 * ((M6Cap : ℝ) * ρ ^ 3 * e) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hL5R) (by positivity)
        _ = (6 * (M6Cap : ℝ)) * ρ ^ 6 * (ρ ^ 2 * e) := by ring
    have hR6' : QStab.E (fun x => R x ^ 6) ≤ (((6 - 1 : ℕ) : ℝ) * ρ ^ 2 * Real.sqrt e) ^ 6 := by
      simpa using hER6
    have hj2 := ht3_bound (by decide : Even 6) (by decide) (by decide : 2 ≤ 2) (by decide)
      A6R_pos.le hEL6_A hR6' (binom := 15)
    have hj3 := ht3_bound (by decide : Even 6) (by decide) (by decide : 2 ≤ 3) (by decide)
      A6R_pos.le hEL6_A hR6' (binom := 20)
    have hj4 := ht3_bound (by decide : Even 6) (by decide) (by decide : 2 ≤ 4) (by decide)
      A6R_pos.le hEL6_A hR6' (binom := 15)
    have hj5 := ht3_bound (by decide : Even 6) (by decide) (by decide : 2 ≤ 5) (by decide)
      A6R_pos.le hEL6_A hR6' (binom := 6)
    have hj6 := ht3_bound (by decide : Even 6) (by decide) (by decide : 2 ≤ 6) (by decide)
      A6R_pos.le hEL6_A hR6' (binom := 1)
    have hnum_nn : 0 ≤ (K6Cap : ℝ) * ρ ^ 4 + (6 * (M6Cap : ℝ)) * ρ ^ 6 +
        (t3TermR 15 A6R 6 2 ρ + t3TermR 20 A6R 6 3 ρ + t3TermR 15 A6R 6 4 ρ +
         t3TermR 6 A6R 6 5 ρ + t3TermR 1 A6R 6 6 ρ) := by
      unfold t3TermR; have := A6R_pos.le; positivity
    calc QStab.E (fun x => (ρ * L x + R x) ^ 6) - ρ ^ 6
        ≤ ((K6Cap : ℝ) * ρ ^ 4 + (6 * (M6Cap : ℝ)) * ρ ^ 6 +
            (t3TermR 15 A6R 6 2 ρ + t3TermR 20 A6R 6 3 ρ + t3TermR 15 A6R 6 4 ρ +
             t3TermR 6 A6R 6 5 ρ + t3TermR 1 A6R 6 6 ρ)) * (ρ ^ 2 * e) := by
          rw [hexp]; linarith only [hj0, hj1, hj2, hj3, hj4, hj5, hj6]
      _ ≤ _ * (D / (1 - ρ ^ 2)) := mul_le_mul_of_nonneg_left hρ2e_le hnum_nn
      _ = contrib6R ρ * D := by unfold contrib6R; ring
  · have hexp : QStab.E (fun x => (ρ * L x + R x) ^ 8) - ρ ^ 8 =
        ρ ^ 8 * (QStab.E (fun x => L x ^ 8) - 1) +
        8 * ρ ^ 7 * QStab.E (fun x => L x ^ 7 * R x) +
        (28 : ℕ) * ρ ^ (8 - 2) * QStab.E (fun x => L x ^ (8 - 2) * R x ^ 2) +
        (56 : ℕ) * ρ ^ (8 - 3) * QStab.E (fun x => L x ^ (8 - 3) * R x ^ 3) +
        (70 : ℕ) * ρ ^ (8 - 4) * QStab.E (fun x => L x ^ (8 - 4) * R x ^ 4) +
        (56 : ℕ) * ρ ^ (8 - 5) * QStab.E (fun x => L x ^ (8 - 5) * R x ^ 5) +
        (28 : ℕ) * ρ ^ (8 - 6) * QStab.E (fun x => L x ^ (8 - 6) * R x ^ 6) +
        (8 : ℕ) * ρ ^ (8 - 7) * QStab.E (fun x => L x ^ (8 - 7) * R x ^ 7) +
        (1 : ℕ) * ρ ^ (8 - 8) * QStab.E (fun x => L x ^ (8 - 8) * R x ^ 8) := by
      have hf : (fun x => (ρ * L x + R x) ^ 8) = fun x =>
          ρ ^ 8 * L x ^ 8 + 8 * ρ ^ 7 * (L x ^ 7 * R x) +
          (28 : ℕ) * ρ ^ (8 - 2) * (L x ^ (8 - 2) * R x ^ 2) +
          (56 : ℕ) * ρ ^ (8 - 3) * (L x ^ (8 - 3) * R x ^ 3) +
          (70 : ℕ) * ρ ^ (8 - 4) * (L x ^ (8 - 4) * R x ^ 4) +
          (56 : ℕ) * ρ ^ (8 - 5) * (L x ^ (8 - 5) * R x ^ 5) +
          (28 : ℕ) * ρ ^ (8 - 6) * (L x ^ (8 - 6) * R x ^ 6) +
          (8 : ℕ) * ρ ^ (8 - 7) * (L x ^ (8 - 7) * R x ^ 7) +
          (1 : ℕ) * ρ ^ (8 - 8) * (L x ^ (8 - 8) * R x ^ 8) := by
        funext x; norm_num; ring
      rw [hf, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
          QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul,
          QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul]
      ring
    have hj0 : ρ ^ 8 * (QStab.E (fun x => L x ^ 8) - 1) ≤ (K8Cap : ℝ) * ρ ^ 6 * (ρ ^ 2 * e) := by
      calc _ ≤ ρ ^ 8 * ((K8Cap : ℝ) * e) := mul_le_mul_of_nonneg_left hEL8_k (by positivity)
        _ = (K8Cap : ℝ) * ρ ^ 6 * (ρ ^ 2 * e) := by ring
    have hj1 : 8 * ρ ^ 7 * QStab.E (fun x => L x ^ 7 * R x) ≤
        (8 * (M8Cap : ℝ)) * ρ ^ 8 * (ρ ^ 2 * e) := by
      calc _ ≤ 8 * ρ ^ 7 * ((M8Cap : ℝ) * ρ ^ 3 * e) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hL7R) (by positivity)
        _ = (8 * (M8Cap : ℝ)) * ρ ^ 8 * (ρ ^ 2 * e) := by ring
    have hR8' : QStab.E (fun x => R x ^ 8) ≤ (((8 - 1 : ℕ) : ℝ) * ρ ^ 2 * Real.sqrt e) ^ 8 := by
      simpa using hER8
    have hj2 := ht3_bound (by decide : Even 8) (by decide) (by decide : 2 ≤ 2) (by decide)
      A8R_pos.le hEL8_A hR8' (binom := 28)
    have hj3 := ht3_bound (by decide : Even 8) (by decide) (by decide : 2 ≤ 3) (by decide)
      A8R_pos.le hEL8_A hR8' (binom := 56)
    have hj4 := ht3_bound (by decide : Even 8) (by decide) (by decide : 2 ≤ 4) (by decide)
      A8R_pos.le hEL8_A hR8' (binom := 70)
    have hj5 := ht3_bound (by decide : Even 8) (by decide) (by decide : 2 ≤ 5) (by decide)
      A8R_pos.le hEL8_A hR8' (binom := 56)
    have hj6 := ht3_bound (by decide : Even 8) (by decide) (by decide : 2 ≤ 6) (by decide)
      A8R_pos.le hEL8_A hR8' (binom := 28)
    have hj7 := ht3_bound (by decide : Even 8) (by decide) (by decide : 2 ≤ 7) (by decide)
      A8R_pos.le hEL8_A hR8' (binom := 8)
    have hj8 := ht3_bound (by decide : Even 8) (by decide) (by decide : 2 ≤ 8) (by decide)
      A8R_pos.le hEL8_A hR8' (binom := 1)
    have hnum_nn : 0 ≤ (K8Cap : ℝ) * ρ ^ 6 + (8 * (M8Cap : ℝ)) * ρ ^ 8 +
        (t3TermR 28 A8R 8 2 ρ + t3TermR 56 A8R 8 3 ρ + t3TermR 70 A8R 8 4 ρ +
         t3TermR 56 A8R 8 5 ρ + t3TermR 28 A8R 8 6 ρ + t3TermR 8 A8R 8 7 ρ +
         t3TermR 1 A8R 8 8 ρ) := by
      unfold t3TermR; have := A8R_pos.le; positivity
    calc QStab.E (fun x => (ρ * L x + R x) ^ 8) - ρ ^ 8
        ≤ ((K8Cap : ℝ) * ρ ^ 6 + (8 * (M8Cap : ℝ)) * ρ ^ 8 +
            (t3TermR 28 A8R 8 2 ρ + t3TermR 56 A8R 8 3 ρ + t3TermR 70 A8R 8 4 ρ +
             t3TermR 56 A8R 8 5 ρ + t3TermR 28 A8R 8 6 ρ + t3TermR 8 A8R 8 7 ρ +
             t3TermR 1 A8R 8 8 ρ)) * (ρ ^ 2 * e) := by
          rw [hexp]; linarith only [hj0, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8]
      _ ≤ _ * (D / (1 - ρ ^ 2)) := mul_le_mul_of_nonneg_left hρ2e_le hnum_nn
      _ = contrib8R ρ * D := by unfold contrib8R; ring

/-! ## 3. Main Proposition 2.2 (Claim 2) -/

/-- **Proposition 2.2 (Claim 2, strict interior case)**:
For every balanced monotone Boolean non-dictator `g : (Fin N → Bool) → ℝ` and every
`ρ ∈ (0, 3/20]`, `E[F_9(T_ρ g)] < F_9(ρ)` strictly. -/
theorem claim2_small_rho_strict (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnd : ¬ YuQ9.Spec.IsDictator g)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rw [expect_eq_E, noiseOp_eq_T]
  have hEg : QStab.E g = 0 := (isBalanced_iff_E_zero g).mp hbal
  have hB' : QStab.IsBoolean g := hB
  have hnd' : ¬ QStab.IsDictator g := fun hd => hnd ((isDictator_iff g).mpr hd)
  have hne : Nonempty (Fin N) := nonempty_fin_of_balanced_boolean hEg hB'
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun i => QStab.fc g {i}) Finset.univ_nonempty
  set β : ℝ := QStab.fc g {i₀}
  set v : ℝ := QStab.W1 g - β ^ 2
  set e : ℝ := 1 - QStab.W1 g
  have hfc_nn : ∀ i : Fin N, 0 ≤ QStab.fc g {i} := fc_singleton_nonneg_of_isMonotone hmono
  have hβ_nn : 0 ≤ β := hfc_nn i₀
  have hfc_abs : ∀ i : Fin N, |QStab.fc g {i}| ≤ β := fun i => by
    rw [abs_of_nonneg (hfc_nn i)]; exact hi₀_max i (Finset.mem_univ i)
  let a : Fin N → ℝ := fun j => if j = i₀ then 0 else QStab.fc g {j}
  let L : (Fin N → Bool) → ℝ := QStab.radSum (fun i => QStab.fc g {i})
  let h : (Fin N → Bool) → ℝ := fun x => g x - L x
  let R : (Fin N → Bool) → ℝ := QStab.T ρ h
  obtain ⟨_, _, _, _, hpow, _, _, hbudget, _⟩ := monotone_section_props hB' hmono i₀
  change QStab.pow_sum a 2 = v at hpow
  change β + v ≤ 1 at hbudget
  have hv_nn : 0 ≤ v := by
    rw [← hpow]; unfold QStab.pow_sum; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1_eq : QStab.W1 g = β ^ 2 + v := by simp only [v]; ring
  have hW1_nn : 0 ≤ QStab.W1 g := by unfold QStab.W1; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1_le1 : QStab.W1 g ≤ 1 := by
    have hsum : ∑ S : Finset (Fin N), QStab.fc g S ^ 2 = 1 := QStab.sum_fc_sq_of_isBoolean hB'
    have hsing : QStab.W1 g = ∑ S ∈ Finset.univ.image (fun i : Fin N => ({i} : Finset (Fin N))),
        QStab.fc g S ^ 2 := by
      unfold QStab.W1; symm
      exact Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
    rw [hsing, ← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hW1_lt1 : QStab.W1 g < 1 :=
    lt_of_le_of_ne hW1_le1 fun heq => hnd' (isDictator_of_W1_eq_one hB' heq)
  have he_pos : 0 < e := by simp only [e]; linarith
  have he_le1 : e ≤ 1 := by simp only [e]; linarith
  have he_bv : e = 1 - β ^ 2 - v := by simp only [e, hW1_eq]; ring
  have hβ_lt1 : β < 1 := by nlinarith only [hβ_nn, hv_nn, hW1_eq, hW1_lt1]
  -- Step 1: Uniform certified bounds `K_m, M_m`.
  have hKM :
      (ub4R β v - 1) / e ≤ (K4Cap : ℝ) ∧
      (ub6R β v - 1) / e ≤ (K6Cap : ℝ) ∧
      (ub8R β v - 1) / e ≤ (K8Cap : ℝ) ∧
      M4NumR β v / Real.sqrt e ≤ (M4Cap : ℝ) ∧
      M6NumR β v / Real.sqrt e ≤ (M6Cap : ℝ) ∧
      M8NumR β v / Real.sqrt e ≤ (M8Cap : ℝ) := by
    rw [he_bv]
    by_cases hhi : (1 / 2 : ℝ) ≤ β
    · exact reg1_bounds hhi hβ_lt1 hv_nn hbudget
    · push Not at hhi
      obtain ⟨k, hk_lo, hk_hi⟩ := exists_fin_interval 10 (by decide)
        (show 0 ≤ 2 * β by linarith) (show 2 * β ≤ 1 by linarith)
      have hb_lo : (k.val : ℝ) / 20 ≤ β := by push_cast at hk_lo ⊢; linarith
      have hb_hi : β ≤ ((k.val + 1 : ℕ) : ℝ) / 20 := by push_cast at hk_hi ⊢; linarith
      have hfc_k : ∀ i : Fin N, |QStab.fc g {i}| ≤ ((k.val + 1 : ℕ) : ℝ) / 20 :=
        fun i => le_trans (hfc_abs i) hb_hi
      have hW1_cap := (claim1_table2_envelope hPSK hB' k hfc_k).le
      rw [hW1_eq] at hW1_cap
      exact reg2_bounds k hb_lo hb_hi hv_nn hbudget hW1_cap
  obtain ⟨hK4, hK6, hK8, hM4, hM6, hM8⟩ := hKM
  -- Step 2: Decomposition `L = β x_{i₀} + Y`, `T_ρ g = ρ L + R`, and Fourier support of `h`.
  have hL_split : ∀ x, L x = β * QStab.sgn (x i₀) + QStab.radSum a x := fun x => by
    unfold L QStab.radSum
    have hsum := Finset.add_sum_erase Finset.univ
      (fun j : Fin N => QStab.fc g {j} * QStab.sgn (x j)) (Finset.mem_univ i₀)
    have hY : ∑ j : Fin N, a j * QStab.sgn (x j) =
        ∑ j ∈ Finset.univ.erase i₀, QStab.fc g {j} * QStab.sgn (x j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [a, if_pos rfl, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
    rw [hY, hsum]
  have hY_indep : ∀ x b, QStab.radSum a (Function.update x i₀ b) = QStab.radSum a x := fun x b => by
    unfold QStab.radSum
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj; simp [a]
    · simp [Function.update_of_ne hj]
  have hfc_L : ∀ S : Finset (Fin N), QStab.fc L S = if S.card = 1 then QStab.fc g S else 0 := by
    intro S
    have h1 : (fun x => L x * QStab.chi S x) =
        fun x => ∑ i : Fin N, QStab.fc g {i} * (QStab.chi {i} x * QStab.chi S x) := by
      funext x; unfold L QStab.radSum; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [QStab.chi_singleton]; ring
    unfold QStab.fc
    rw [h1, QStab.E_sum]
    simp only [QStab.E_smul, QStab.E_chi_mul_chi]
    split_ifs with hc
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      rw [Finset.sum_eq_single i]
      · simp; rfl
      · intro j _ hji; rw [if_neg (fun heq => hji (Finset.singleton_injective heq)), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (fun heq => hc (by rw [← heq]; simp)), mul_zero]
  have hfc_h : ∀ S : Finset (Fin N), QStab.fc h S = if 2 ≤ S.card then QStab.fc g S else 0 := by
    intro S
    have hsub : QStab.fc h S = QStab.fc g S - QStab.fc L S := by
      unfold QStab.fc h
      rw [show (fun x => (g x - L x) * QStab.chi S x) =
          fun x => g x * QStab.chi S x + (-1 : ℝ) * (L x * QStab.chi S x) from funext fun x => by ring,
        QStab.E_add, QStab.E_smul]
      ring
    rw [hsub, hfc_L]
    by_cases h2 : 2 ≤ S.card
    · rw [if_pos h2, if_neg (by omega), sub_zero]
    · rw [if_neg h2]
      have hlt : S.card = 0 ∨ S.card = 1 := by omega
      rcases hlt with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, if_neg (by simp), QStab.fc_empty, hEg, sub_zero]
      · rw [if_pos h1, sub_self]
  have hh_supp : ∀ S : Finset (Fin N), S.card < 2 → QStab.fc h S = 0 := fun S hlt => by
    rw [hfc_h S, if_neg (not_le.mpr hlt)]
  have hEh2 : QStab.E (fun x => h x ^ 2) = e := by
    have hpl := QStab.plancherel h h
    have hplg := QStab.sum_fc_sq_of_isBoolean hB'
    have h1 : QStab.E (fun x => h x ^ 2) = ∑ S : Finset (Fin N), QStab.fc h S ^ 2 := by
      simp only [sq]; exact hpl
    rw [h1]
    have hsplit : ∑ S : Finset (Fin N), QStab.fc g S ^ 2 =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => 2 ≤ S.card), QStab.fc g S ^ 2) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ 2 ≤ S.card), QStab.fc g S ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hge2 : ∑ S : Finset (Fin N), QStab.fc h S ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => 2 ≤ S.card), QStab.fc g S ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by rw [hfc_h S]; split_ifs <;> ring
    have hlt2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ 2 ≤ S.card), QStab.fc g S ^ 2 =
        QStab.W1 g := by
      let singles : Finset (Finset (Fin N)) := Finset.univ.image (fun i : Fin N => ({i} : Finset (Fin N)))
      have hsub : singles ⊆ Finset.univ.filter (fun S : Finset (Fin N) => ¬ 2 ≤ S.card) := by
        intro S hS; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS; simp
      have heq_sum : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ 2 ≤ S.card), QStab.fc g S ^ 2 =
          ∑ S ∈ singles, QStab.fc g S ^ 2 := by
        symm
        refine Finset.sum_subset hsub fun S hS hnot => ?_
        have hlt : S.card < 2 := not_le.mp (Finset.mem_filter.mp hS).2
        have hne1 : S.card ≠ 1 := fun h1 => by
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [h0, QStab.fc_empty, hEg, zero_pow (by norm_num)]
      rw [heq_sum]
      unfold QStab.W1 singles
      rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    rw [hge2]; linarith
  have hTL : ∀ x, QStab.T ρ L x = ρ * L x := fun x => by
    rw [QStab.T_eq_sum_fc, QStab.fourier_expansion L x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hfc_L S]
    split_ifs with h1
    · rw [h1, pow_one]; ring
    · ring
  have hTg : ∀ x, QStab.T ρ g x = ρ * L x + R x := fun x => by
    have hg_eq : g = fun y => L y + h y := funext fun y => by simp only [h]; ring
    conv_lhs => rw [hg_eq]
    rw [QStab.T_add, hTL x]
  -- Step 3: Quadratic deficit `D = ρ² - E[(T_ρ g)²] ≥ ρ² (1 - ρ²) e`.
  set D : ℝ := ρ ^ 2 - QStab.E (fun x => QStab.T ρ g x ^ 2)
  have hD_ge : ρ ^ 2 * (1 - ρ ^ 2) * e ≤ D := by
    have hE2 : QStab.E (fun x => QStab.T ρ g x ^ 2) =
        ∑ S : Finset (Fin N), (ρ ^ 2) ^ S.card * QStab.fc g S ^ 2 := by
      have hpl := QStab.plancherel (QStab.T ρ g) (QStab.T ρ g)
      simp only [sq] at hpl ⊢; rw [hpl]
      refine Finset.sum_congr rfl fun S _ => by rw [QStab.fc_T]; ring
    have hsum1 : ρ ^ 2 = ∑ S : Finset (Fin N), ρ ^ 2 * QStab.fc g S ^ 2 := by
      rw [← Finset.mul_sum, QStab.sum_fc_sq_of_isBoolean hB', mul_one]
    have hD_sum : D = ∑ S : Finset (Fin N), (ρ ^ 2 - (ρ ^ 2) ^ S.card) * QStab.fc g S ^ 2 := by
      simp only [D]; conv_lhs => rw [hsum1, hE2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    have he_sum : e = ∑ S : Finset (Fin N), QStab.fc h S ^ 2 := by
      rw [← hEh2]; have := QStab.plancherel h h; simp only [sq] at this ⊢; exact this
    rw [hD_sum, he_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [hfc_h S]
    split_ifs with h2
    · have hpow_le : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 2 :=
        pow_le_pow_of_le_one (sq_nonneg ρ) (by nlinarith only [hρ0, hρ]) h2
      have hdiff : ρ ^ 2 * (1 - ρ ^ 2) ≤ ρ ^ 2 - (ρ ^ 2) ^ S.card := by
        have hid : ρ ^ 2 * (1 - ρ ^ 2) = ρ ^ 2 - (ρ ^ 2) ^ 2 := by ring
        linarith only [hid, hpow_le]
      exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
    · rw [zero_pow (by norm_num), mul_zero]
      have hlt : S.card = 0 ∨ S.card = 1 := by omega
      rcases hlt with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, QStab.fc_empty, hEg]; norm_num
      · rw [h1, pow_one, sub_self, zero_mul]
  have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith only [hρ0, hρ]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  -- Step 4: Gather `j = 0`, `j = 1`, `j ≥ 2` inputs for `moment_deficit_bounds`.
  obtain ⟨hEL4_ub, hEL6_ub, hEL8_ub⟩ := linear_even_moment_bounds i₀ hL_split hY_indep hpow
  obtain ⟨hL3R_num, hL5R_num, hL7R_num⟩ :=
    odd_cross_bounds i₀ hβ_nn hv_nn hρ0.le (by linarith only [hρ]) hL_split hpow hh_supp hEh2
  have hK4' : ub4R β v - 1 ≤ (K4Cap : ℝ) * e := (div_le_iff₀ he_pos).mp hK4
  have hK6' : ub6R β v - 1 ≤ (K6Cap : ℝ) * e := (div_le_iff₀ he_pos).mp hK6
  have hK8' : ub8R β v - 1 ≤ (K8Cap : ℝ) * e := (div_le_iff₀ he_pos).mp hK8
  have hM_mul : ∀ {X C : ℝ}, X / Real.sqrt e ≤ C → X * ρ ^ 3 * Real.sqrt e ≤ C * ρ ^ 3 * e := by
    intro X C hXC
    have hX : X ≤ C * Real.sqrt e := (div_le_iff₀ (Real.sqrt_pos.mpr he_pos)).mp hXC
    calc X * ρ ^ 3 * Real.sqrt e
        ≤ (C * Real.sqrt e) * ρ ^ 3 * Real.sqrt e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX (by positivity)) (Real.sqrt_nonneg _)
      _ = C * ρ ^ 3 * (Real.sqrt e * Real.sqrt e) := by ring
      _ = C * ρ ^ 3 * e := by rw [Real.mul_self_sqrt he_pos.le]
  have hL_pow2 : QStab.pow_sum (fun i => QStab.fc g {i}) 2 = QStab.W1 g := rfl
  have hEL4_A : QStab.E (fun x => L x ^ 4) ≤ A4R ^ 4 := by
    rw [A4R_pow4]
    have h1 := QStab.E_radSum_pow_le (fun i => QStab.fc g {i}) 2
    rw [hL_pow2] at h1
    have h2 : QStab.E (fun x => L x ^ 4) ≤ 3 * QStab.W1 g ^ 2 := by
      simpa [show Nat.doubleFactorial 3 = 3 by decide] using h1
    have hw2 : QStab.W1 g ^ 2 ≤ 1 := pow_le_one₀ hW1_nn hW1_le1
    linarith only [h2, hw2]
  have hEL6_A : QStab.E (fun x => L x ^ 6) ≤ A6R ^ 6 := by
    rw [A6R_pow6]
    have h1 := QStab.E_radSum_pow_le (fun i => QStab.fc g {i}) 3
    rw [hL_pow2] at h1
    have h2 : QStab.E (fun x => L x ^ 6) ≤ 15 * QStab.W1 g ^ 3 := by
      simpa [show Nat.doubleFactorial 5 = 15 by decide] using h1
    have hw3 : QStab.W1 g ^ 3 ≤ 1 := pow_le_one₀ hW1_nn hW1_le1
    linarith only [h2, hw3]
  have hEL8_A : QStab.E (fun x => L x ^ 8) ≤ A8R ^ 8 := by
    rw [A8R_pow8]
    have h1 := QStab.E_radSum_pow_le (fun i => QStab.fc g {i}) 4
    rw [hL_pow2] at h1
    have h2 : QStab.E (fun x => L x ^ 8) ≤ 105 * QStab.W1 g ^ 4 := by
      simpa [show Nat.doubleFactorial 7 = 105 by decide] using h1
    have hw4 : QStab.W1 g ^ 4 ≤ 1 := pow_le_one₀ hW1_nn hW1_le1
    linarith only [h2, hw4]
  have hER4 : QStab.E (fun x => R x ^ 4) ≤ (3 * ρ ^ 2 * Real.sqrt e) ^ 4 := by
    have hhc := QStab.hypercontractive_four_level (by nlinarith only [hρ0, hρ] : 3 * ρ ^ 2 ≤ 1) 2 h hh_supp
    rw [hEh2] at hhc
    refine le_trans hhc (le_of_eq ?_)
    rw [show (3 * ρ ^ 2 * Real.sqrt e) ^ 4 = (3 * ρ ^ 2) ^ (2 * 2) * (Real.sqrt e ^ 2) ^ 2 by ring,
        Real.sq_sqrt he_pos.le]
  have hER6 : QStab.E (fun x => R x ^ 6) ≤ (5 * ρ ^ 2 * Real.sqrt e) ^ 6 := by
    have hhc := QStab.hypercontractive_six_level (by nlinarith only [hρ0, hρ] : 5 * ρ ^ 2 ≤ 1) 2 h hh_supp
    rw [hEh2] at hhc
    refine le_trans hhc (le_of_eq ?_)
    rw [show (5 * ρ ^ 2 * Real.sqrt e) ^ 6 = (5 * ρ ^ 2) ^ (3 * 2) * (Real.sqrt e ^ 2) ^ 3 by ring,
        Real.sq_sqrt he_pos.le]
  have hER8 : QStab.E (fun x => R x ^ 8) ≤ (7 * ρ ^ 2 * Real.sqrt e) ^ 8 := by
    have hhc := hypercontractive_eight_level (by nlinarith only [hρ0, hρ] : 7 * ρ ^ 2 ≤ 1) 2 h hh_supp
    rw [hEh2] at hhc
    refine le_trans hhc (le_of_eq ?_)
    rw [show (7 * ρ ^ 2 * Real.sqrt e) ^ 8 = (7 * ρ ^ 2) ^ (4 * 2) * (Real.sqrt e ^ 2) ^ 4 by ring,
        Real.sq_sqrt he_pos.le]
  obtain ⟨h4_bound, h6_bound, h8_bound⟩ := moment_deficit_bounds hρ0 (by linarith only [hρ]) he_pos he_le1 hD_ge
    (by linarith only [hEL4_ub, hK4']) (by linarith only [hEL6_ub, hK6']) (by linarith only [hEL8_ub, hK8'])
    hEL4_A hEL6_A hEL8_A
    (le_trans hL3R_num (hM_mul hM4)) (le_trans hL5R_num (hM_mul hM6)) (le_trans hL7R_num (hM_mul hM8))
    hER4 hER6 hER8
  -- Step 5: Assemble `E[F_9(T_ρ g)] - F_9(ρ) ≤ (tot(ρ) - 36) * D < 0`.
  have hF9_diff : QStab.E (fun x => YuQ9.Spec.F9 (QStab.T ρ g x)) - YuQ9.Spec.F9 ρ =
      -36 * D + 126 * (QStab.E (fun x => (ρ * L x + R x) ^ 4) - ρ ^ 4) +
      84 * (QStab.E (fun x => (ρ * L x + R x) ^ 6) - ρ ^ 6) +
      9 * (QStab.E (fun x => (ρ * L x + R x) ^ 8) - ρ ^ 8) := by
    have hfn : ∀ k : ℕ, (fun x => QStab.T ρ g x ^ k) = fun x => (ρ * L x + R x) ^ k :=
      fun k => funext fun x => by rw [hTg x]
    unfold YuQ9.Spec.F9
    rw [QStab.E_add, QStab.E_add, QStab.E_add,
        QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul,
        hfn 4, hfn 6, hfn 8]
    simp only [D]; ring
  have htot_lt := total_lt_36_of_Ioc hρ0 hρ
  have hneg : QStab.E (fun x => YuQ9.Spec.F9 (QStab.T ρ g x)) - YuQ9.Spec.F9 ρ < 0 := by
    calc QStab.E (fun x => YuQ9.Spec.F9 (QStab.T ρ g x)) - YuQ9.Spec.F9 ρ
        ≤ (126 * contrib4R ρ + 84 * contrib6R ρ + 9 * contrib8R ρ - 36) * D := by
          rw [hF9_diff]; linarith only [h4_bound, h6_bound, h8_bound]
      _ < 0 := mul_neg_of_neg_of_pos (by linarith) hD_pos
  linarith

/-- **Proposition 2.2 (Claim 2, full `[0, 3/20]` statement)**:
For every balanced monotone Boolean function `g : (Fin N → Bool) → ℝ` and every `ρ ∈ [0, 3/20]`,
`E[F_9(T_ρ g)] ≤ F_9(ρ)`. -/
theorem claim2_small_rho (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · rw [expect_eq_E, noiseOp_eq_T]
    have hEg : QStab.E g = 0 := (isBalanced_iff_E_zero g).mp hbal
    have hT0 : ∀ x, QStab.T 0 g x = 0 := fun x => by
      rw [QStab.T_eq_sum_fc]
      refine Finset.sum_eq_zero fun S _ => ?_
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [Finset.card_eq_zero.mp h0, QStab.fc_empty, hEg, mul_zero, zero_mul]
      · rw [zero_pow hpos.ne', zero_mul, zero_mul]
    simp [hT0, YuQ9.Spec.F9, QStab.E_const]
  · by_cases hd : YuQ9.Spec.IsDictator g
    · rw [expect_eq_E, noiseOp_eq_T, E_F9_T_of_isDictator ((isDictator_iff g).mp hd) ρ]
    · exact (claim2_small_rho_strict hPSK hbal hB hmono hd hρ_pos hρ).le

end YuQ9.Exterior


