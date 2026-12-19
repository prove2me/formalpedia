-- Prove2me | Definitions.hex_c6.hex_9f.Def_YuQ9_Cert_FourierSoundFiber
-- name    : YuQ9_Cert_FourierSoundFiber
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T16:18:30.807567+00:00
-- url     : https://prove2.me/theorems/c69ffdb6-9a68-56a0-806a-0c36dc3d86c9
-- title:
--   Upstream lift: YuQ9.Cert.FourierSoundFiber
-- statement:
--   Verbatim lift of the upstream file YuQ9.Cert.FourierSoundFiber from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Oriented minority-fiber pair `(aP, aM)` swapping `fibCoeffPos ↔ fibCoeffNeg` when `S.Delta < 0` so the majority fiber `aP` always has `L²`-weight `S.v + S.W1d + |S.Delta|`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_d8.hex_74.Def_YuQ9_Cert_FourierSoundEngines
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Copyright (c) 2026 YuQ9 Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness of the Mode 4 (`w1d_tilt = 4`) minority-fiber `S₄`-Lagrange checker
in `YuQ9.Cert.FourierEval`:
- `checkS4FiberDeltaExcl_sound`
- `checkXtildeVPanelExcl_sound`
- `checkXtildeVExclLoop_sound`
- `checkS4FiberDeltaLinUb_sound`
- `checkXtildeVLinLoop_sound`
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma bsel_tf {α : Type} {c : Bool} {a b : α} (h : c = true) : bsel c a b = a := by
  rw [h]; rfl

private lemma bsel_ff {α : Type} {c : Bool} {a b : α} (h : c = false) : bsel c a b = b := by
  rw [h]; rfl

private lemma B_up_ok_f {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h

private lemma B_lo_ok_f {x : B} (h : x.lowerBall.ok = true) : x.ok = true := by
  rw [(B.lowerBall_spec x).1] at h; exact h

private lemma B_up_ge_f {x : B} {v : ℝ} (h : Bmem x v) (hok : x.upperBall.ok = true) :
    v ≤ x.upperBall.ubOf := by
  rw [(B.upperBall_spec x).2.2]
  exact ((Bin_iff_Icc x v).mp (h (B_up_ok_f hok))).2

private lemma B_lo_le_f {x : B} {v : ℝ} (h : Bmem x v) (hok : x.lowerBall.ok = true) :
    x.lowerBall.lbOf ≤ v := by
  rw [(B.lowerBall_spec x).2.1]
  exact ((Bin_iff_Icc x v).mp (h (B_lo_ok_f hok))).1

private lemma bsel_ok_eq (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by cases c <;> simp [bsel, hx, hy]

private lemma B_add_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.add a b).ok = true := by
  have heq : (B.add a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma B_sub_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.sub a b).ok = true := by
  have heq : (B.sub a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma B_min_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.min a b).ok = true := by
  have heq : (B.min a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma B_scalePow2_ok_of {a : B} (ha : a.ok = true) :
    (B.scalePow2 a 1).ok = true := ha

private lemma combineAsymPair_eMax_eq {wLoB d0B d1B dsB cP mP cM mM eMax : B}
    (hok : (combineAsymPair wLoB d0B d1B dsB cP mP cM mM eMax).ok = true) :
    (combineAsymPair wLoB d0B d1B dsB cP mP cM mM eMax).eMax = eMax := by
  unfold combineAsymPair at hok ⊢
  cases hc : band (band (B.le d0B dsB) (B.le dsB d1B))
      (band (band (B.pos mP) (B.pos mM))
        (band (fPow52ConvexOk cP (B.add wLoB d0B)) (fPow52ConvexOk cM (B.sub wLoB d1B))))
  · rw [bsel_ff hc] at hok; cases hok
  · rw [bsel_tf hc]

private lemma combineAsymPair_excluded_eq {wLoB d0B d1B dsB cP mP cM mM eMax : B} :
    (combineAsymPair wLoB d0B d1B dsB cP mP cM mM eMax).excluded = false := by
  unfold combineAsymPair
  cases hc : band (band (B.le d0B dsB) (B.le dsB d1B))
      (band (band (B.pos mP) (B.pos mM))
        (band (fPow52ConvexOk cP (B.add wLoB d0B)) (fPow52ConvexOk cM (B.sub wLoB d1B))))
  · rw [bsel_ff hc]
  · rw [bsel_tf hc]

private lemma checkS4SideExcl_amax_ok {bLoB vMinB amaxB : B} {spec : S4ModelSpec}
    (h : checkS4SideExcl bLoB vMinB amaxB spec = true) : amaxB.ok = true := by
  unfold checkS4SideExcl at h
  cases hc : band (band (B.pos vMinB) (B.pos amaxB)) (B.nonneg bLoB)
  · rw [bsel_ff hc] at h; cases h
  · exact (B_pos_ok (band_eq_true_iff.mp (band_eq_true_iff.mp hc).1).2).1

private lemma evalS4SideSecant_amax_ok {bLoB bHiB vMinB vMaxB amaxB : B} {spec : S4ModelSpec}
    {s0Q s1Q : QPair} {useCapS1 : Bool}
    (h : (evalS4SideSecant bLoB bHiB vMinB vMaxB amaxB spec s0Q s1Q useCapS1).ok = true) :
    amaxB.ok = true := by
  unfold evalS4SideSecant at h
  cases hc : band (band (B.pos vMinB) (B.le vMinB vMaxB))
      (band (band (B.pos amaxB) (B.nonneg bLoB)) (B.le bLoB bHiB))
  · rw [bsel_ff hc] at h; cases h
  · exact (B_pos_ok (band_eq_true_iff.mp (band_eq_true_iff.mp (band_eq_true_iff.mp hc).2).1).1).1

private lemma B_mul_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.mul a b).ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k := fun _ _ _ => rfl
  have h1 : ∀ k, (B.mulR a b k).ok = k := fun k => by unfold B.mulR; exact hmk _ _ k
  have h2 : ∀ k, (B.mulNonnegR a b k).ok = k := fun k => by
    unfold B.mulNonnegR; exact bsel_ok_eq _ _ _ k (hmk _ _ k) (hf _ _ k)
  unfold B.mul
  rw [bsel_ok_eq _ _ _ (band a.ok b.ok) (h2 _) (h1 _), ha, hb]; rfl

private lemma B_sq_ok_of {a : B} (ha : a.ok = true) :
    (B.sq a).ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k := fun _ _ _ => rfl
  have hsq : ∀ (x : B) (k : Bool), (B.sqR x k).ok = k := fun x k => by
    unfold B.sqR; exact bsel_ok_eq _ _ _ k (hmk _ _ k) (hf _ _ k)
  unfold B.sq; rw [hsq a a.ok]; exact ha

/-- Oriented minority-fiber pair `(aP, aM)` swapping `fibCoeffPos ↔ fibCoeffNeg` when `S.Delta < 0`
so the majority fiber `aP` always has `L²`-weight `S.v + S.W1d + |S.Delta|`. -/
private structure OrientedFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) where
  aP    : ι → ℝ
  aM    : ι → ℝ
  vP    : ℝ
  vM    : ℝ
  hvP   : vP = S.v + S.W1d + |S.Delta|
  hvM   : vM = S.v + S.W1d - |S.Delta|
  hsqP  : ∑ j : ι, aP j ^ 2 = vP
  hsqM  : ∑ j : ι, aM j ^ 2 = vM
  hvP_le : vP ≤ 1 - S.β ^ 2
  hvM_le : vM ≤ 1 - S.β ^ 2
  hsum4 : pow_sum aP 4 + pow_sum aM 4 = pow_sum S.fibCoeffPos 4 + pow_sum S.fibCoeffNeg 4
  hcapP : ∀ j : ι, |aP j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β)
  hcapM : ∀ j : ι, |aM j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β)
  hnpP  : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, aP j ^ 2 →
    Real.sqrt (∑ j : ι, aP j ^ 2) ≤ (1 - S.β) * μ +
      E (fun z => Phi2pt μ Δ τ (radSum aP z / Real.sqrt (∑ j : ι, aP j ^ 2)))
  hnpM  : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, aM j ^ 2 →
    Real.sqrt (∑ j : ι, aM j ^ 2) ≤ (1 - S.β) * μ +
      E (fun z => Phi2pt μ Δ τ (radSum aM z / Real.sqrt (∑ j : ι, aM j ^ 2)))

private lemma fibCoeff_caps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (j : ι) :
    |S.fibCoeffPos j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β) ∧
    |S.fibCoeffNeg j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β) := by
  have ha_le : S.a j ≤ S.β := S.a_le_β j
  have hdh_le_a : |S.dh j| ≤ S.a j := S.hfib_mono j
  have hdh_le_rt : |S.dh j| ≤ Real.sqrt S.W1d := by
    have hsq : S.dh j ^ 2 ≤ S.W1d :=
      Finset.single_le_sum (f := fun i => S.dh i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    calc |S.dh j| = Real.sqrt (S.dh j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt S.W1d := Real.sqrt_le_sqrt hsq
  have ha_abs : |S.a j| = S.a j := abs_of_nonneg (S.a_nonneg j)
  refine ⟨le_min (le_min ?_ ?_) (S.fibCoeffPos_le_one_sub_β j),
          le_min (le_min ?_ ?_) (S.fibCoeffNeg_le_one_sub_β j)⟩
  · unfold FourierSection.fibCoeffPos
    calc |S.a j + S.dh j| ≤ |S.a j| + |S.dh j| := abs_add_le _ _
      _ ≤ S.β + S.β := by linarith
      _ = 2 * S.β := by ring
  · unfold FourierSection.fibCoeffPos
    calc |S.a j + S.dh j| ≤ |S.a j| + |S.dh j| := abs_add_le _ _
      _ ≤ S.β + Real.sqrt S.W1d := by linarith
  · unfold FourierSection.fibCoeffNeg
    calc |S.a j - S.dh j| ≤ |S.a j| + |S.dh j| := abs_sub _ _
      _ ≤ S.β + S.β := by linarith
      _ = 2 * S.β := by ring
  · unfold FourierSection.fibCoeffNeg
    calc |S.a j - S.dh j| ≤ |S.a j| + |S.dh j| := abs_sub _ _
      _ ≤ S.β + Real.sqrt S.W1d := by linarith

private noncomputable def orientFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) : OrientedFiber S :=
  if hD : 0 ≤ S.Delta then
    { aP := S.fibCoeffPos
      aM := S.fibCoeffNeg
      vP := S.vPos
      vM := S.vNeg
      hvP := by unfold FourierSection.vPos; rw [abs_of_nonneg hD]
      hvM := by unfold FourierSection.vNeg; rw [abs_of_nonneg hD]
      hsqP := S.sum_fibCoeffPos_sq
      hsqM := S.sum_fibCoeffNeg_sq
      hvP_le := by have := S.wPos_le_one; unfold FourierSection.wPos FourierSection.vPos at *; linarith
      hvM_le := by have := S.wNeg_le_one; unfold FourierSection.wNeg FourierSection.vNeg at *; linarith
      hsum4 := rfl
      hcapP := fun j => (fibCoeff_caps S j).1
      hcapM := fun j => (fibCoeff_caps S j).2
      hnpP := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffPos j ^ 2 = S.vPos := S.sum_fibCoeffPos_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_pos S hv
      hnpM := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffNeg j ^ 2 = S.vNeg := S.sum_fibCoeffNeg_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_neg S hv }
  else
    let hDn : S.Delta < 0 := lt_of_not_ge hD
    { aP := S.fibCoeffNeg
      aM := S.fibCoeffPos
      vP := S.vNeg
      vM := S.vPos
      hvP := by unfold FourierSection.vNeg; rw [abs_of_neg hDn]; ring
      hvM := by unfold FourierSection.vPos; rw [abs_of_neg hDn]; ring
      hsqP := S.sum_fibCoeffNeg_sq
      hsqM := S.sum_fibCoeffPos_sq
      hvP_le := by have := S.wNeg_le_one; unfold FourierSection.wNeg FourierSection.vNeg at *; linarith
      hvM_le := by have := S.wPos_le_one; unfold FourierSection.wPos FourierSection.vPos at *; linarith
      hsum4 := add_comm _ _
      hcapP := fun j => (fibCoeff_caps S j).2
      hcapM := fun j => (fibCoeff_caps S j).1
      hnpP := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffNeg j ^ 2 = S.vNeg := S.sum_fibCoeffNeg_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_neg S hv
      hnpM := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffPos j ^ 2 = S.vPos := S.sum_fibCoeffPos_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_pos S hv }

private lemma s4_fib_shift_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bHi xb : ℝ} (hBhi : S.β ≤ bHi) (hW1_xb : S.W1d ≤ xb) :
    pow_sum S.fibCoeffPos 4 + pow_sum S.fibCoeffNeg 4 ≤
      2 * S.S4c + (12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb) * S.W1d := by
  rw [S.S4_fib_sum]
  have ha_le : ∀ j : ι, S.a j ^ 2 ≤ bHi ^ 2 := fun j =>
    pow_le_pow_left₀ (S.a_nonneg j) ((S.a_le_β j).trans hBhi) 2
  have hdh_le_a : ∀ j : ι, S.dh j ^ 2 ≤ bHi ^ 2 := fun j => by
    rw [← sq_abs (S.dh j)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((S.hfib_mono j).trans ((S.a_le_β j).trans hBhi)) 2
  have hdh_le_W1 : ∀ j : ι, S.dh j ^ 2 ≤ S.W1d := fun j =>
    Finset.single_le_sum (f := fun i => S.dh i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hcross : ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 ≤ bHi ^ 2 * S.W1d := by
    unfold FourierSection.W1d pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha_le j) (sq_nonneg _)
  have hdh4 : ∑ j : ι, S.dh j ^ 4 ≤ min (bHi ^ 2) xb * S.W1d := by
    unfold FourierSection.W1d pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hmin : S.dh j ^ 2 ≤ min (bHi ^ 2) xb := le_min (hdh_le_a j) ((hdh_le_W1 j).trans hW1_xb)
    calc S.dh j ^ 4 = S.dh j ^ 2 * S.dh j ^ 2 := by ring
      _ ≤ min (bHi ^ 2) xb * S.dh j ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
  linarith

private lemma BUb_s4CothB {bHiB xbB : B} {bHi xb : ℝ}
    (hb : Bmem bHiB bHi) (hxb : Bmem xbB xb) :
    BUb (s4CothB bHiB xbB) (12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb) := by
  unfold s4CothB
  exact BUb_upperBall (BUb_of_Bmem
    (Bmem_add (Bmem_mul (Bmem_natCast 12) (Bmem_sq hb))
      (Bmem_double (Bmem_min (Bmem_sq hb) hxb))))

private lemma fib_amax_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (F : OrientedFiber S)
    {bLo bHi xb : ℝ} (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi) (hW1_xb : S.W1d ≤ xb)
    {amaxB : B} (haUb : min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo) ≤ amaxB.ubOf) :
    (∀ j : ι, |F.aP j| ≤ amaxB.ubOf) ∧ (∀ j : ι, |F.aM j| ≤ amaxB.ubOf) := by
  have hmono : min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β) ≤
      min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo) :=
    min_le_min (min_le_min (by linarith)
      (add_le_add hBhi (Real.sqrt_le_sqrt hW1_xb))) (by linarith)
  exact ⟨fun j => (F.hcapP j).trans (hmono.trans haUb),
         fun j => (F.hcapM j).trans (hmono.trans haUb)⟩

private lemma posPartB_mul_le {aB dB : B} {a d : ℝ}
    (ha : Bmem aB a) (hd : Bmem dB d) (_hd_nn : 0 ≤ d) :
    ∀ x : ℝ, 0 ≤ x → x ≤ d → BUb (B.mul (posPartB aB) dB) (a * x) := by
  intro x hx0 hxd hok
  have ⟨hp_ok, _⟩ := B_mul_ok_parts hok
  have hp_mem : Bmem (posPartB aB) (max a 0) := Bmem_posPartB ha
  have h1 : a * x ≤ max a 0 * d := by
    calc a * x ≤ max a 0 * x := mul_le_mul_of_nonneg_right (le_max_left a 0) hx0
      _ ≤ max a 0 * d := mul_le_mul_of_nonneg_left hxd (le_max_right a 0)
  exact h1.trans ((Bin_iff_Icc _ _).mp (Bmem_mul hp_mem hd hok)).2

private lemma pow_sum_four_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    0 ≤ pow_sum a 4 :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Soundness of ONE `S4FiberDeltaWitness` for **exclusion** (`checkS4FiberDeltaExcl`). -/
theorem checkS4FiberDeltaExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB : B}
    {bLo bHi vLo xa xb : ℝ} {d0Q d1Q : QPair} {wit : S4FiberDeltaWitness}
    (hbLoM : Bmem bLoB bLo) (hbHiM : Bmem bHiB bHi) (hvLoM : Bmem vLoB vLo)
    (hvCapM : Bmem vCapB (1 - bLo ^ 2))
    (hxaM : Bmem xaB xa) (hxbM : Bmem xbB xb)
    (hbLo_nn : 0 ≤ bLo) (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi) (hVlo : vLo ≤ S.v)
    (hxa_nn : 0 ≤ xa)
    (hx_lo : xa ≤ S.W1d + (S.v - vLo)) (hx_hi : S.W1d + (S.v - vLo) ≤ xb)
    (hd0_le : ratReal d0Q ≤ |S.Delta|) (hd1_ge : |S.Delta| ≤ ratReal d1Q)
    (hamax_le : BUb amaxB (min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo)))
    (hcOth_ge : 12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb ≤ cOthB.ubOf)
    (hs4Base_ge : 2 * bHi ^ 2 * vLo ≤ s4BaseB.ubOf)
    (hchk : checkS4FiberDeltaExcl bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB d0Q d1Q wit = true) :
    False := by
  unfold checkS4FiberDeltaExcl at hchk
  set ordOk := band (qNonneg d0Q) (qLe d0Q d1Q)
  cases hord : ordOk
  · rw [bsel_ff hord] at hchk; cases hchk
  · rw [bsel_tf hord] at hchk
    obtain ⟨hd0_nn_b, hd_le_b⟩ := band_eq_true_iff.mp hord
    have hd0_nn : 0 ≤ ratReal d0Q := (qNonneg_sound hd0_nn_b).2
    have hF := orientFiber S
    set x := S.W1d + (S.v - vLo)
    have hx_nn : 0 ≤ x := hxa_nn.trans hx_lo
    have hxb_nn : 0 ≤ xb := hx_nn.trans hx_hi
    have hW1_xb : S.W1d ≤ xb := by linarith
    have hcaps : amaxB.ok = true → (∀ j, |hF.aP j| ≤ amaxB.ubOf) ∧ (∀ j, |hF.aM j| ≤ amaxB.ubOf) :=
      fun ha_ok => fib_amax_le S hF hBlo hBhi hW1_xb (hamax_le ha_ok)
    have hxV := xV_shift_absorption S hBhi hVlo hx_hi
    dsimp only at hxV
    have hsum4_ub : pow_sum hF.aP 4 + pow_sum hF.aM 4 ≤ s4BaseB.ubOf + cOthB.ubOf * x := by
      rw [hF.hsum4]
      have h1 := hxV.2.2
      have hmul : (12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb) * x ≤ cOthB.ubOf * x :=
        mul_le_mul_of_nonneg_right hcOth_ge hx_nn
      linarith
    have hcOth_nn : 0 ≤ cOthB.ubOf :=
      le_trans (by
        have : 0 ≤ min (bHi ^ 2) xb := le_min (sq_nonneg _) hxb_nn
        nlinarith [sq_nonneg bHi]) hcOth_ge
    have hvP_eq : hF.vP = vLo + x + |S.Delta| := by rw [hF.hvP]; dsimp only [x]; ring
    have hvM_eq : hF.vM = vLo + x - |S.Delta| := by rw [hF.hvM]; dsimp only [x]; ring
    have hvP_cap : hF.vP ≤ 1 - bLo ^ 2 :=
      hF.hvP_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
    have hvM_cap : hF.vM ≤ 1 - bLo ^ 2 :=
      hF.hvM_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
    set d0B := qToB d0Q; set d1B := qToB d1Q
    set vMidLo := B.add vLoB xaB
    set vpMin := B.add vMidLo d0B
    set vmMin := B.sub vMidLo d1B
    set vpMax := B.min (B.add (B.add vLoB xbB) d1B) vCapB
    set vmMax := B.min (B.sub (B.add vLoB xbB) d0B) vCapB
    have hd0M : Bmem d0B (ratReal d0Q) := Bmem_qToB d0Q
    have hd1M : Bmem d1B (ratReal d1Q) := Bmem_qToB d1Q
    have hvMidM : Bmem vMidLo (vLo + xa) := Bmem_add hvLoM hxaM
    have hvpMinM : Bmem vpMin (vLo + xa + ratReal d0Q) := Bmem_add hvMidM hd0M
    have hvmMinM : Bmem vmMin (vLo + xa - ratReal d1Q) := Bmem_sub hvMidM hd1M
    have hvpMin_le : vLo + xa + ratReal d0Q ≤ hF.vP := by linarith [hvP_eq]
    have hvmMin_le : vLo + xa - ratReal d1Q ≤ hF.vM := by linarith [hvM_eq]
    have hvpMaxM : Bmem vpMax (min (vLo + xb + ratReal d1Q) (1 - bLo ^ 2)) :=
      Bmem_min (Bmem_add (Bmem_add hvLoM hxbM) hd1M) hvCapM
    have hvmMaxM : Bmem vmMax (min (vLo + xb - ratReal d0Q) (1 - bLo ^ 2)) :=
      Bmem_min (Bmem_sub (Bmem_add hvLoM hxbM) hd0M) hvCapM
    have hvp_le_max : hF.vP ≤ min (vLo + xb + ratReal d1Q) (1 - bLo ^ 2) :=
      le_min (by linarith [hvP_eq]) hvP_cap
    have hvm_le_max : hF.vM ≤ min (vLo + xb - ratReal d0Q) (1 - bLo ^ 2) :=
      le_min (by linarith [hvM_eq]) hvM_cap
    have hlt_cap : B.lt vCapB vpMin = true → False := fun hlt => by
      have := B.lt_sound hlt hvCapM hvpMinM; linarith
    cases wit with
    | overCap => exact hlt_cap hchk
    | exclPos spec =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        exact checkS4SideExcl_sound hF.aP (BLb_mono hBlo (BLb_of_Bmem hbLoM))
          (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
          (hcaps (checkS4SideExcl_amax_ok hchk)).1 hF.hnpP hchk
      · exact hlt_cap ho
    | exclNeg spec =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        exact checkS4SideExcl_sound hF.aM (BLb_mono hBlo (BLb_of_Bmem hbLoM))
          (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
          (hcaps (checkS4SideExcl_amax_ok (band_eq_true_iff.mp hchk).2)).2 hF.hnpM
          (band_eq_true_iff.mp hchk).2
      · exact hlt_cap ho
    | pair pSpec nSpec s0p s1p s0m s1m dsQ pCap mCap useFlat =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
        set om := evalS4SideSecant bLoB bHiB vmMin vmMax amaxB nSpec s0m s1m mCap
        have hP := fun (hp : op.ok = true) =>
          evalS4SideSecant_sound (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
            hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
            (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
            (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
            (hcaps (evalS4SideSecant_amax_ok hp)).1 hF.hnpP hp
        have hM := fun (hm : om.ok = true) =>
          evalS4SideSecant_sound (spec := nSpec) (s0Q := s0m) (s1Q := s1m) (useCapS1 := mCap)
            hF.aM (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
            (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
            (by rw [hF.hsqM]; exact BUb_mono hvm_le_max (BUb_of_Bmem hvmMaxM))
            (hcaps (evalS4SideSecant_amax_ok hm)).2 hF.hnpM hm
        cases hep : band op.ok op.excluded
        · rw [bsel_ff hep] at hchk
          cases hem : band om.ok om.excluded
          · rw [bsel_ff hem] at hchk
            cases hok2 : band op.ok om.ok
            · rw [bsel_ff hok2] at hchk; cases hchk
            · rw [bsel_tf hok2] at hchk
              obtain ⟨hpo, hmo⟩ := band_eq_true_iff.mp hok2
              have hpe : op.excluded = false := by
                cases h : op.excluded
                · rfl
                · rw [hpo, h] at hep; cases hep
              have hme : om.excluded = false := by
                cases h : om.excluded
                · rfl
                · rw [hmo, h] at hem; cases hem
              have hP' := hP hpo
              change if op.excluded = true then False else _ at hP'
              rw [hpe, if_neg (by decide)] at hP'
              have hM' := hM hmo
              change if om.excluded = true then False else _ at hM'
              rw [hme, if_neg (by decide)] at hM'
              dsimp only at hP' hM'
              rw [hF.hsqP] at hP'; rw [hF.hsqM] at hM'
              cases hfl : useFlat
              · rw [bsel_ff hfl] at hchk
                refine checkFtildeExclPair_sound hxaM hxbM hx_lo hx_hi hx_nn hchk ?_
                  (fun _ hex => absurd (combineAsymPair_excluded_eq.symm.trans hex) Bool.false_ne_true)
                intro hpair_ok _ _ _
                have hcb := combineAsymPair_sound hvMidM hd0M hd1M (Bmem_qToB dsQ)
                  (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb)
                  (Bmem_ubOf om.k0Ub) (Bmem_ubOf om.cSecUb)
                  (w := vLo + x) (Δ := |S.Delta|) (by linarith) hd0_le hd1_ge hpair_ok
                have hdiff : vLo + x - (vLo + xa) = x - xa := by ring
                rw [hdiff, ← hvP_eq, ← hvM_eq] at hcb
                have he_eq := combineAsymPair_eMax_eq hpair_ok
                rw [he_eq, B.zero_exact.2.2]
                have hsubP := hP'.2.2.2.2.2.2.2.1
                have hsubM := hM'.2.2.2.2.2.2.2.1
                linarith [hcb.2.2.2, hsum4_ub]
              · rw [bsel_tf hfl] at hchk
                have hlt := B.lt_sound hchk
                  (Bmem_add (Bmem_ubOf s4BaseB) (Bmem_mul (Bmem_ubOf cOthB) hxbM))
                  (Bmem_add (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))
                            (Bmem_mul (Bmem_sq (Bmem_lbOf vmMin)) (Bmem_lbOf om.s0Lb)))
                have hcx : cOthB.ubOf * x ≤ cOthB.ubOf * xb :=
                  mul_le_mul_of_nonneg_left hx_hi hcOth_nn
                linarith [hP'.2.2.2.2.2.1, hM'.2.2.2.2.2.1]
          · obtain ⟨hmo, hme⟩ := band_eq_true_iff.mp hem
            have hM' := hM hmo
            change if om.excluded = true then False else _ at hM'
            rw [hme, if_pos rfl] at hM'; exact hM'
        · obtain ⟨hpo, hpe⟩ := band_eq_true_iff.mp hep
          have hP' := hP hpo
          change if op.excluded = true then False else _ at hP'
          rw [hpe, if_pos rfl] at hP'; exact hP'
      · exact hlt_cap ho
    | posOnly pSpec s0p s1p pCap useFlat =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
        cases hpo : op.ok
        · rw [bsel_ff hpo] at hchk; cases hchk
        · rw [bsel_tf hpo] at hchk
          have hP := evalS4SideSecant_sound (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
            hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
            (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
            (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
            (hcaps (evalS4SideSecant_amax_ok hpo)).1 hF.hnpP hpo
          change if op.excluded = true then False else _ at hP
          cases hpe : op.excluded
          · rw [bsel_ff hpe] at hchk
            rw [hpe, if_neg (by decide)] at hP
            dsimp only at hP
            rw [hF.hsqP] at hP
            have hm_nn : 0 ≤ pow_sum hF.aM 4 := pow_sum_four_nonneg _
            cases hfl : useFlat
            · rw [bsel_ff hfl] at hchk
              refine checkFtildeExclPair_sound hxaM hxbM hx_lo hx_hi hx_nn hchk ?_
                (fun _ hex => by cases hex)
              intro hokp _ _ _
              have hs1 := evalSingleSideAt_sound hP.2.2.2.2.1 hvpMinM
                (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb) hvpMin_le
                (pow_sum_four_nonneg hF.aP) hP.2.2.2.2.2.2.2.1 hokp
              have hfp_nn := evalSingleSideAt_slope_nonneg hokp
              have hdiff : x - xa ≤ hF.vP - (vLo + xa + ratReal d0Q) := by linarith [hvP_eq]
              have hmul : (evalSingleSideAt vpMin op.k0Ub op.cSecUb).2.1.lbOf * (x - xa) ≤
                  (evalSingleSideAt vpMin op.k0Ub op.cSecUb).2.1.lbOf *
                    (hF.vP - (vLo + xa + ratReal d0Q)) :=
                mul_le_mul_of_nonneg_left hdiff hfp_nn
              have he0 : B.zero.ubOf = 0 := B.zero_exact.2.2
              dsimp only at hs1 ⊢
              rw [he0]
              linarith [hs1.2.2, hsum4_ub]
            · rw [bsel_tf hfl] at hchk
              have hlt := B.lt_sound hchk
                (Bmem_add (Bmem_ubOf s4BaseB) (Bmem_mul (Bmem_ubOf cOthB) hxbM))
                (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))
              have hcx : cOthB.ubOf * x ≤ cOthB.ubOf * xb :=
                mul_le_mul_of_nonneg_left hx_hi hcOth_nn
              linarith [hP.2.2.2.2.2.1]
          · rw [hpe, if_pos rfl] at hP; exact hP
      · exact hlt_cap ho

private lemma checkS4FiberDeltaCoverExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB dMaxB : B}
    {bLo bHi vLo xa xb : ℝ}
    (hbLoM : Bmem bLoB bLo) (hbHiM : Bmem bHiB bHi) (hvLoM : Bmem vLoB vLo)
    (hvCapM : Bmem vCapB (1 - bLo ^ 2)) (hxaM : Bmem xaB xa) (hxbM : Bmem xbB xb)
    (hbLo_nn : 0 ≤ bLo) (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi) (hVlo : vLo ≤ S.v)
    (hxa_nn : 0 ≤ xa)
    (hx_lo : xa ≤ S.W1d + (S.v - vLo)) (hx_hi : S.W1d + (S.v - vLo) ≤ xb)
    (hamax_le : BUb amaxB (min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo)))
    (hcOth_ge : 12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb ≤ cOthB.ubOf)
    (hs4Base_ge : 2 * bHi ^ 2 * vLo ≤ s4BaseB.ubOf)
    (hdMax : BUb dMaxB |S.Delta|) :
    ∀ (l : List S4FiberDeltaPanel) (dPrevQ : QPair),
      ratReal dPrevQ ≤ |S.Delta| → (l ≠ [] ∨ ratReal dPrevQ < |S.Delta|) →
      checkS4FiberDeltaCoverExcl bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB dMaxB
        dPrevQ l = true → False := by
  intro l
  induction l with
  | nil =>
    intro dPrevQ _ hne hc
    unfold checkS4FiberDeltaCoverExcl at hc
    rcases hne with hn | hlt
    · exact hn rfl
    · have := B_le_ub_lb hc hdMax (BLb_of_Bmem (Bmem_qToB dPrevQ)); linarith
  | cons p rest ih =>
    intro dPrevQ hdPrev _ hc
    unfold checkS4FiberDeltaCoverExcl at hc
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    rcases le_or_gt |S.Delta| (ratReal p.dHi) with hle | hgt
    · exact checkS4FiberDeltaExcl_sound S hbLoM hbHiM hvLoM hvCapM hxaM hxbM
        hbLo_nn hBlo hBhi hVlo hxa_nn hx_lo hx_hi hdPrev hle hamax_le hcOth_ge hs4Base_ge h1
    · exact ih p.dHi hgt.le (Or.inr hgt) h2

/-- Soundness of ONE `x̃_V`-panel **exclusion** (`checkXtildeVPanelExcl`). -/
theorem checkXtildeVPanelExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ xaQ xbQ : QPair}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (_hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hx_lo : ratReal xaQ ≤ S.W1d + (S.v - ratReal vLoQ))
    (hx_hi : S.W1d + (S.v - ratReal vLoQ) ≤ ratReal xbQ)
    {dPanels : List S4FiberDeltaPanel}
    (hchk : checkXtildeVPanelExcl bLoQ bHiQ vLoQ vHiQ xaQ xbQ dPanels = true) :
    False := by
  unfold checkXtildeVPanelExcl at hchk
  cases hord : band (qNonneg xaQ) (qLe xaQ xbQ)
  · rw [bsel_ff hord] at hchk; cases hchk
  · rw [bsel_tf hord] at hchk
    obtain ⟨hxa_nn_b, hle_b⟩ := band_eq_true_iff.mp hord
    have hxa_nn : 0 ≤ ratReal xaQ := (qNonneg_sound hxa_nn_b).2
    have hxb_ok : qOk xbQ = true := (qLe_sound hle_b).2.1
    have hxb_nn : 0 ≤ ratReal xbQ := hxa_nn.trans (qLe_sound hle_b).2.2
    have hvLoM : Bmem (qToB vLoQ) (ratReal vLoQ) := Bmem_qToB vLoQ
    have hbLoM : Bmem (qToB bLoQ) (ratReal bLoQ) := Bmem_qToB bLoQ
    have hbHiM : Bmem (qToB bHiQ) (ratReal bHiQ) := Bmem_qToB bHiQ
    have hxaM : Bmem (qToB xaQ) (ratReal xaQ) := Bmem_qToB xaQ
    have hxbM : Bmem (qToB xbQ) (ratReal xbQ) := Bmem_qToB xbQ
    have hvCapM : Bmem (B.sub B.one (B.sq (qToB bLoQ))) (1 - ratReal bLoQ ^ 2) :=
      Bmem_sub Bmem_one (Bmem_sq hbLoM)
    have hbudget := S.abs_Delta_le_budget
    have hcap_le : ratReal vLoQ + ratReal xaQ + |S.Delta| ≤ 1 - ratReal bLoQ ^ 2 := by
      have hsq : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hbLo_nn hBlo 2
      linarith
    cases hov : B.lt (B.sub B.one (B.sq (qToB bLoQ))) (B.add (qToB vLoQ) (qToB xaQ))
    · rw [bsel_ff hov] at hchk
      set dMaxB := bestUb (B.scalePow2 (B.sqrtNonneg (B.mul (qToB vHiQ) (qToB xbQ))) 1)
        (B.sub (B.sub B.one (B.sq (qToB bLoQ))) (B.add (qToB vLoQ) (qToB xaQ)))
      have hW1_le : S.W1d ≤ ratReal xbQ := by linarith
      have hdMax : BUb dMaxB |S.Delta| := by
        have h1 : |S.Delta| ≤ 2 * Real.sqrt (ratReal vHiQ * ratReal xbQ) :=
          S.abs_Delta_le_two_sqrt.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul hVhi hW1_le (w1d_nonneg S)
              (hvLo_nn.trans (hVlo.trans hVhi)))) zero_le_two)
        have h2 : |S.Delta| ≤ (1 - ratReal bLoQ ^ 2) - (ratReal vLoQ + ratReal xaQ) := by linarith
        exact BUb_bestUb
          (BUb_mono h1 (BUb_of_Bmem (Bmem_double (Bmem_sqrtNN
            (Bmem_mul (Bmem_qToB vHiQ) hxbM)))))
          (BUb_mono h2 (BUb_of_Bmem (Bmem_sub hvCapM (Bmem_add hvLoM hxaM))))
      cases hneg : B.negPred dMaxB
      · rw [bsel_ff hneg] at hchk
        have hbl_ok' : (qToB bLoQ).ok = true := (qToB_ok_iff bLoQ).mpr hbLo_ok
        have hbh_ok' : (qToB bHiQ).ok = true := (qToB_ok_iff bHiQ).mpr hbHi_ok
        have hvl_ok' : (qToB vLoQ).ok = true := (qToB_ok_iff vLoQ).mpr hvLo_ok
        have hxb_ok' : (qToB xbQ).ok = true := (qToB_ok_iff xbQ).mpr hxb_ok
        have hcOth_ok : (s4CothB (qToB bHiQ) (qToB xbQ)).ok = true := by
          unfold s4CothB; rw [(B.upperBall_spec _).1]
          exact B_add_ok_of (B_mul_ok_of rfl (B_sq_ok_of hbh_ok'))
            (B_scalePow2_ok_of (B_min_ok_of (B_sq_ok_of hbh_ok') hxb_ok'))
        have hs4B_ok : (B.scalePow2 (B.mul (B.sq (qToB bHiQ)) (qToB vLoQ)) 1).upperBall.ok = true := by
          rw [(B.upperBall_spec _).1]
          exact B_scalePow2_ok_of (B_mul_ok_of (B_sq_ok_of hbh_ok') hvl_ok')
        have hcOth_ge := BUb_s4CothB hbHiM hxbM hcOth_ok
        have hs4B_ge : 2 * ratReal bHiQ ^ 2 * ratReal vLoQ ≤
            (B.scalePow2 (B.mul (B.sq (qToB bHiQ)) (qToB vLoQ)) 1).upperBall.ubOf := by
          have hm := Bmem_double (Bmem_mul (Bmem_sq hbHiM) hvLoM)
          rw [show 2 * (ratReal bHiQ ^ 2 * ratReal vLoQ) = 2 * ratReal bHiQ ^ 2 * ratReal vLoQ by ring] at hm
          exact B_up_ge_f hm hs4B_ok
        have hamax_le : BUb (B.min (B.min (B.scalePow2 (qToB bHiQ) 1)
            (B.add (qToB bHiQ) (B.sqrtNonneg (qToB xbQ)))) (B.sub B.one (qToB bLoQ))).upperBall
            (min (min (2 * ratReal bHiQ) (ratReal bHiQ + Real.sqrt (ratReal xbQ))) (1 - ratReal bLoQ)) :=
          BUb_upperBall (BUb_of_Bmem (Bmem_min (Bmem_min (Bmem_double hbHiM)
            (Bmem_add hbHiM (Bmem_sqrtNN hxbM))) (Bmem_sub Bmem_one hbLoM)))
        cases hdp : dPanels with
        | nil => rw [hdp] at hchk; cases hchk
        | cons dp restD =>
          rw [hdp] at hchk
          exact checkS4FiberDeltaCoverExcl_sound S hbLoM hbHiM hvLoM hvCapM hxaM hxbM
            hbLo_nn hBlo hBhi hVlo hxa_nn hx_lo hx_hi hamax_le hcOth_ge hs4B_ge hdMax
            (dp :: restD) qZero (by rw [ratReal_zero]; exact abs_nonneg _)
            (Or.inl (List.cons_ne_nil _ _)) hchk
      · have hlt := B_negPred_ok hneg
        linarith [hdMax hlt.1, abs_nonneg S.Delta]
    · have := B.lt_sound hov hvCapM (Bmem_add hvLoM hxaM); linarith [abs_nonneg S.Delta]

/-- Soundness of the `x̃_V`-exclusion loop (`checkXtildeVExclLoop`). -/
theorem checkXtildeVExclLoop_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    {xEndQ : QPair} (hx_end : S.W1d + (S.v - ratReal vLoQ) ≤ ratReal xEndQ) :
    ∀ (panels : List XtildeVExclPanel) (xPrevQ : QPair),
      ratReal xPrevQ ≤ S.W1d + (S.v - ratReal vLoQ) →
      (panels ≠ [] ∨ ratReal xPrevQ < S.W1d + (S.v - ratReal vLoQ)) →
      checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ xPrevQ xEndQ panels = true → False := by
  intro panels
  induction panels with
  | nil =>
    intro xPrevQ _ hne hc
    unfold checkXtildeVExclLoop at hc
    rcases hne with hn | hlt
    · exact hn rfl
    · have := (qLe_sound hc).2.2; linarith
  | cons p rest ih =>
    intro xPrevQ hlo _ hc
    unfold checkXtildeVExclLoop at hc
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    obtain ⟨_, hpan⟩ := band_eq_true_iff.mp h1
    rcases le_or_gt (S.W1d + (S.v - ratReal vLoQ)) (ratReal p.xHi) with hle | hgt
    · exact checkXtildeVPanelExcl_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
        hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi hlo hle hpan
    · exact ih p.xHi hgt.le (Or.inr hgt) h2

/-- Soundness of ONE `S4FiberDeltaWitness` for the **coupled affine bound** (`checkS4FiberDeltaLinUb`). -/
theorem checkS4FiberDeltaLinUb_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB : B}
    {xaQ xbQ dvMaxQ mQ gVLocQ d0Q d1Q : QPair}
    {bLo bHi vLo d0Base gBLoc uLim : ℝ}
    (hbLoM : Bmem bLoB bLo) (hbHiM : Bmem bHiB bHi) (hvLoM : Bmem vLoB vLo)
    (hvCapM : Bmem vCapB (1 - bLo ^ 2))
    (hxaM : Bmem xaB (ratReal xaQ)) (hxbM : Bmem xbB (ratReal xbQ))
    (hxa_ok : qOk xaQ = true) (hxb_ok : qOk xbQ = true) (hdv_ok : qOk dvMaxQ = true)
    (hxa_nn : 0 ≤ ratReal xaQ)
    (hbLo_nn : 0 ≤ bLo) (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi)
    (hVlo : vLo ≤ S.v) (hdv_hi : S.v - vLo ≤ ratReal dvMaxQ)
    (hx_lo : ratReal xaQ ≤ S.W1d + (S.v - vLo))
    (hx_hi : S.W1d + (S.v - vLo) ≤ ratReal xbQ)
    (hd0_le : ratReal d0Q ≤ |S.Delta|) (hd1_ge : |S.Delta| ≤ ratReal d1Q)
    (hamax_le : BUb amaxB (min (min (2 * bHi) (bHi + Real.sqrt (ratReal xbQ))) (1 - bLo)))
    (hcOth_ge : 12 * bHi ^ 2 + 2 * min (bHi ^ 2) (ratReal xbQ) ≤ cOthB.ubOf)
    (hd0B : BLb d0BaseB d0Base) (hd0_le_S4 : d0Base ≤ 2 * S.S4c)
    (hgBL : Bmem gBLocB gBLoc) (huLim : BLb uLimB uLim)
    (wit : S4FiberDeltaWitness)
    (hchk : checkS4FiberDeltaLinUb bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB
      xaQ xbQ dvMaxQ mQ gVLocQ d0Q d1Q wit = true) :
    ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * (S.v - vLo) ≤ uLim := by
  unfold checkS4FiberDeltaLinUb at hchk
  set ordOk := band (qNonneg d0Q) (qLe d0Q d1Q)
  cases hord : ordOk
  · rw [bsel_ff hord] at hchk; cases hchk
  · rw [bsel_tf hord] at hchk
    set x := S.W1d + (S.v - vLo)
    set dv := S.v - vLo
    have hdv_nn : 0 ≤ dv := sub_nonneg.mpr hVlo
    have hW1_eq : S.W1d = x - dv := by dsimp only [x, dv]; ring
    have hdv_min : dv ≤ min (ratReal dvMaxQ) x :=
      le_min hdv_hi (by linarith [w1d_nonneg S])
    have hx_nn : 0 ≤ x := hxa_nn.trans hx_lo
    have hW1_xb : S.W1d ≤ ratReal xbQ := by linarith
    have hdB_nn : 0 ≤ S.β - bLo := sub_nonneg.mpr hBlo
    have hdB_le : S.β - bLo ≤ bHi - bLo := by linarith
    set mB := qToB mQ; set gVB := qToB gVLocQ
    set flatShift := B.mul (posPartB gBLocB) (B.sub bHiB bLoB)
    set flatUb := poly5MaxUb xaQ xbQ dvMaxQ
      (B.add (B.sub (B.mul mB xaB) d0BaseB) flatShift) mB (B.sub gVB mB)
    cases hflB : B.le flatUb uLimB
    · rw [bsel_ff hflB] at hchk
      have hF := orientFiber S
      have hcaps : amaxB.ok = true → (∀ j, |hF.aP j| ≤ amaxB.ubOf) ∧ (∀ j, |hF.aM j| ≤ amaxB.ubOf) :=
        fun ha_ok => fib_amax_le S hF hBlo hBhi hW1_xb (hamax_le ha_ok)
      have hfib_le : pow_sum hF.aP 4 + pow_sum hF.aM 4 ≤
          2 * S.S4c + cOthB.ubOf * S.W1d := by
        rw [hF.hsum4]
        have h1 := s4_fib_shift_le S hBhi hW1_xb
        have h2 : (12 * bHi ^ 2 + 2 * min (bHi ^ 2) (ratReal xbQ)) * S.W1d ≤ cOthB.ubOf * S.W1d :=
          mul_le_mul_of_nonneg_right hcOth_ge (w1d_nonneg S)
        linarith
      have checkPair_sound : ∀ (l0B swB muTiltB : B) (l0R swR muR : ℝ),
          BLb l0B l0R → BLb swB swR → BLb muTiltB muR →
          l0R + swR * (x - ratReal xaQ) + muR * (S.β - bLo) ≤
            pow_sum hF.aP 4 + pow_sum hF.aM 4 →
          B.le (poly5MaxUb xaQ xbQ dvMaxQ
            (B.add (B.sub (B.mul (B.add mB cOthB) xaB) l0B)
              (B.mul (posPartB (B.sub gBLocB muTiltB)) (B.sub bHiB bLoB))).upperBall
            (B.sub (B.add mB cOthB) swB).upperBall
            (B.sub gVB (B.add mB cOthB)).upperBall) uLimB = true →
          ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * dv ≤ uLim := by
        intro l0B swB muTiltB l0R swR muR hl0 hsw hmu hlow hleB
        set c0B := (B.add (B.sub (B.mul (B.add mB cOthB) xaB) l0B)
          (B.mul (posPartB (B.sub gBLocB muTiltB)) (B.sub bHiB bLoB))).upperBall
        set cxB := (B.sub (B.add mB cOthB) swB).upperBall
        set cyB := (B.sub gVB (B.add mB cOthB)).upperBall
        have hmC : Bmem (B.add mB cOthB) (ratReal mQ + cOthB.ubOf) :=
          Bmem_add (Bmem_qToB mQ) (Bmem_ubOf cOthB)
        have hshift : BUb (B.mul (posPartB (B.sub gBLocB muTiltB)) (B.sub bHiB bLoB))
            ((gBLoc - muR) * (S.β - bLo)) := fun hok => by
          obtain ⟨hp_ok, _⟩ := B_mul_ok_parts hok
          have ha_ok : (B.sub gBLocB muTiltB).ok = true := by
            unfold posPartB at hp_ok
            exact (B_max_ok_parts hp_ok).1
          have hmu_ok : muTiltB.ok = true := (B_sub_ok_parts ha_ok).2
          have hsub : BUb (B.sub gBLocB muTiltB) (gBLoc - muR) :=
            BUb_sub (BUb_of_Bmem hgBL) hmu
          have hpt : gBLoc - muR ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf := by
            have hmem : gBLoc - muR ≤ (B.sub gBLocB muTiltB).ubOf := hsub ha_ok
            have hmax : max (B.sub gBLocB muTiltB).ubOf 0 ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf :=
              ((Bin_iff_Icc _ _).mp
                (Bmem_max (Bmem_ubOf (B.sub gBLocB muTiltB)) Bmem_zero hp_ok)).2
            exact hmem.trans ((le_max_left _ _).trans hmax)
          have hp_nn : 0 ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf :=
            (le_max_right (B.sub gBLocB muTiltB).ubOf 0).trans
              ((Bin_iff_Icc _ _).mp
                (Bmem_max (Bmem_ubOf (B.sub gBLocB muTiltB)) Bmem_zero hp_ok)).2
          have hmul1 : (gBLoc - muR) * (S.β - bLo) ≤
              (posPartB (B.sub gBLocB muTiltB)).ubOf * (bHi - bLo) :=
            calc (gBLoc - muR) * (S.β - bLo)
                ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf * (S.β - bLo) :=
                  mul_le_mul_of_nonneg_right hpt hdB_nn
              _ ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf * (bHi - bLo) :=
                  mul_le_mul_of_nonneg_left hdB_le hp_nn
          exact hmul1.trans ((Bin_iff_Icc _ _).mp
            (Bmem_mul (Bmem_ubOf (posPartB (B.sub gBLocB muTiltB)))
              (Bmem_sub hbHiM hbLoM) hok)).2
        have hc0 : BUb c0B ((ratReal mQ + cOthB.ubOf) * ratReal xaQ - l0R +
            (gBLoc - muR) * (S.β - bLo)) :=
          BUb_upperBall (BUb_add (BUb_sub (BUb_of_Bmem (Bmem_mul hmC hxaM)) hl0) hshift)
        have hcx : BUb cxB ((ratReal mQ + cOthB.ubOf) - swR) :=
          BUb_upperBall (BUb_sub (BUb_of_Bmem hmC) hsw)
        have hcy : BUb cyB (ratReal gVLocQ - (ratReal mQ + cOthB.ubOf)) :=
          BUb_upperBall (BUb_of_Bmem (Bmem_sub (Bmem_qToB gVLocQ) hmC))
        have hpoly := BUb_poly5MaxUb hxa_ok hxb_ok hdv_ok hxa_nn hc0 hcx hcy
          hx_lo hx_hi hdv_nn hdv_min
        have hobj : ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * dv ≤
            ((ratReal mQ + cOthB.ubOf) * ratReal xaQ - l0R + (gBLoc - muR) * (S.β - bLo)) +
            ((ratReal mQ + cOthB.ubOf) - swR) * (x - ratReal xaQ) +
            (ratReal gVLocQ - (ratReal mQ + cOthB.ubOf)) * dv := by
          have : (ratReal mQ + cOthB.ubOf) * S.W1d = (ratReal mQ + cOthB.ubOf) * (x - dv) := by
            rw [hW1_eq]
          linarith
        exact hobj.trans (B_le_ub_lb hleB hpoly huLim)
      have hvP_eq : hF.vP = vLo + x + |S.Delta| := by rw [hF.hvP]; dsimp only [x]; ring
      have hvM_eq : hF.vM = vLo + x - |S.Delta| := by rw [hF.hvM]; dsimp only [x]; ring
      have hvP_cap : hF.vP ≤ 1 - bLo ^ 2 :=
        hF.hvP_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
      have hvM_cap : hF.vM ≤ 1 - bLo ^ 2 :=
        hF.hvM_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
      set d0B := qToB d0Q; set d1B := qToB d1Q
      set vMidLo := B.add vLoB xaB
      set vpMin := B.add vMidLo d0B; set vmMin := B.sub vMidLo d1B
      set vpMax := B.min (B.add (B.add vLoB xbB) d1B) vCapB
      set vmMax := B.min (B.sub (B.add vLoB xbB) d0B) vCapB
      have hd0M : Bmem d0B (ratReal d0Q) := Bmem_qToB d0Q
      have hd1M : Bmem d1B (ratReal d1Q) := Bmem_qToB d1Q
      have hvMidM : Bmem vMidLo (vLo + ratReal xaQ) := Bmem_add hvLoM hxaM
      have hvpMinM : Bmem vpMin (vLo + ratReal xaQ + ratReal d0Q) := Bmem_add hvMidM hd0M
      have hvmMinM : Bmem vmMin (vLo + ratReal xaQ - ratReal d1Q) := Bmem_sub hvMidM hd1M
      have hvpMin_le : vLo + ratReal xaQ + ratReal d0Q ≤ hF.vP := by linarith [hvP_eq]
      have hvmMin_le : vLo + ratReal xaQ - ratReal d1Q ≤ hF.vM := by linarith [hvM_eq]
      have hvpMaxM : Bmem vpMax (min (vLo + ratReal xbQ + ratReal d1Q) (1 - bLo ^ 2)) :=
        Bmem_min (Bmem_add (Bmem_add hvLoM hxbM) hd1M) hvCapM
      have hvmMaxM : Bmem vmMax (min (vLo + ratReal xbQ - ratReal d0Q) (1 - bLo ^ 2)) :=
        Bmem_min (Bmem_sub (Bmem_add hvLoM hxbM) hd0M) hvCapM
      have hvp_le_max : hF.vP ≤ min (vLo + ratReal xbQ + ratReal d1Q) (1 - bLo ^ 2) :=
        le_min (by linarith [hvP_eq]) hvP_cap
      have hvm_le_max : hF.vM ≤ min (vLo + ratReal xbQ - ratReal d0Q) (1 - bLo ^ 2) :=
        le_min (by linarith [hvM_eq]) hvM_cap
      have hlt_cap : B.lt vCapB vpMin = true → False := fun hlt => by
        have := B.lt_sound hlt hvCapM hvpMinM; linarith
      cases wit with
      | overCap => exact (hlt_cap hchk).elim
      | exclPos spec =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          exact (checkS4SideExcl_sound hF.aP (BLb_mono hBlo (BLb_of_Bmem hbLoM))
            (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
            (hcaps (checkS4SideExcl_amax_ok hchk)).1 hF.hnpP hchk).elim
        · exact (hlt_cap ho).elim
      | exclNeg spec =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          exact (checkS4SideExcl_sound hF.aM (BLb_mono hBlo (BLb_of_Bmem hbLoM))
            (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
            (hcaps (checkS4SideExcl_amax_ok (band_eq_true_iff.mp hchk).2)).2 hF.hnpM
            (band_eq_true_iff.mp hchk).2).elim
        · exact (hlt_cap ho).elim
      | pair pSpec nSpec s0p s1p s0m s1m dsQ pCap mCap useFlat =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
          set om := evalS4SideSecant bLoB bHiB vmMin vmMax amaxB nSpec s0m s1m mCap
          have hP := fun (hp : op.ok = true) =>
            evalS4SideSecant_sound (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
              hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
              (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
              (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
              (hcaps (evalS4SideSecant_amax_ok hp)).1 hF.hnpP hp
          have hM := fun (hm : om.ok = true) =>
            evalS4SideSecant_sound (spec := nSpec) (s0Q := s0m) (s1Q := s1m) (useCapS1 := mCap)
              hF.aM (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
              (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
              (by rw [hF.hsqM]; exact BUb_mono hvm_le_max (BUb_of_Bmem hvmMaxM))
              (hcaps (evalS4SideSecant_amax_ok hm)).2 hF.hnpM hm
          cases hep : band op.ok op.excluded
          · rw [bsel_ff hep] at hchk
            cases hem : band om.ok om.excluded
            · rw [bsel_ff hem] at hchk
              cases hok2 : band op.ok om.ok
              · rw [bsel_ff hok2] at hchk; cases hchk
              · rw [bsel_tf hok2] at hchk
                obtain ⟨hpo, hmo⟩ := band_eq_true_iff.mp hok2
                have hpe : op.excluded = false := by
                  cases h : op.excluded
                  · rfl
                  · rw [hpo, h] at hep; cases hep
                have hme : om.excluded = false := by
                  cases h : om.excluded
                  · rfl
                  · rw [hmo, h] at hem; cases hem
                have hP' := hP hpo
                change if op.excluded = true then False else _ at hP'
                rw [hpe, if_neg (by decide)] at hP'
                have hM' := hM hmo
                change if om.excluded = true then False else _ at hM'
                rw [hme, if_neg (by decide)] at hM'
                dsimp only at hP' hM'
                rw [hF.hsqP] at hP'; rw [hF.hsqM] at hM'
                cases hfl : useFlat
                · rw [bsel_ff hfl] at hchk
                  obtain ⟨hpair_ok, hchk2⟩ := band_eq_true_iff.mp hchk
                  have hcb := combineAsymPair_sound hvMidM hd0M hd1M (Bmem_qToB dsQ)
                    (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb)
                    (Bmem_ubOf om.k0Ub) (Bmem_ubOf om.cSecUb)
                    (w := vLo + x) (Δ := |S.Delta|) (by linarith) hd0_le hd1_ge hpair_ok
                  have hdiff : vLo + x - (vLo + ratReal xaQ) = x - ratReal xaQ := by ring
                  rw [hdiff, ← hvP_eq, ← hvM_eq] at hcb
                  set pair := combineAsymPair vMidLo d0B d1B (qToB dsQ)
                    op.k0Ub op.cSecUb om.k0Ub om.cSecUb B.zero
                  set muSum := (B.add op.muTiltLb om.muTiltLb).lowerBall
                  have hlow : pair.l0Lb.lbOf + pair.swLb.lbOf * (x - ratReal xaQ) +
                      (op.muTiltLb.lbOf + om.muTiltLb.lbOf) * (S.β - bLo) ≤
                      pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                    linarith [hcb.2.2.2, hP'.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.1]
                  exact checkPair_sound pair.l0Lb pair.swLb muSum
                    pair.l0Lb.lbOf pair.swLb.lbOf (op.muTiltLb.lbOf + om.muTiltLb.lbOf)
                    (BLb_of_Bmem (Bmem_lbOf pair.l0Lb)) (BLb_of_Bmem (Bmem_lbOf pair.swLb))
                    (BLb_lowerBall (BLb_of_Bmem (Bmem_add (Bmem_lbOf op.muTiltLb) (Bmem_lbOf om.muTiltLb))))
                    hlow hchk2
                · rw [bsel_tf hfl] at hchk
                  set flatLo := (B.add (B.mul (B.sq vpMin) op.s0Lb)
                    (B.mul (B.sq vmMin) om.s0Lb)).lowerBall
                  have hlow : (vpMin.lbOf ^ 2 * op.s0Lb.lbOf + vmMin.lbOf ^ 2 * om.s0Lb.lbOf) +
                      0 * (x - ratReal xaQ) + 0 * (S.β - bLo) ≤
                      pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                    linarith [hP'.2.2.2.2.2.1, hM'.2.2.2.2.2.1]
                  exact checkPair_sound flatLo B.zero B.zero
                    (vpMin.lbOf ^ 2 * op.s0Lb.lbOf + vmMin.lbOf ^ 2 * om.s0Lb.lbOf) 0 0
                    (BLb_lowerBall (BLb_of_Bmem (Bmem_add
                      (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))
                      (Bmem_mul (Bmem_sq (Bmem_lbOf vmMin)) (Bmem_lbOf om.s0Lb)))))
                    (BLb_of_Bmem Bmem_zero) (BLb_of_Bmem Bmem_zero) hlow hchk
            · obtain ⟨hmo, hme⟩ := band_eq_true_iff.mp hem
              have hM' := hM hmo
              change if om.excluded = true then False else _ at hM'
              rw [hme, if_pos rfl] at hM'; exact hM'.elim
          · obtain ⟨hpo, hpe⟩ := band_eq_true_iff.mp hep
            have hP' := hP hpo
            change if op.excluded = true then False else _ at hP'
            rw [hpe, if_pos rfl] at hP'; exact hP'.elim
        · exact (hlt_cap ho).elim
      | posOnly pSpec s0p s1p pCap useFlat =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
          cases hpo : op.ok
          · rw [bsel_ff hpo] at hchk; cases hchk
          · rw [bsel_tf hpo] at hchk
            have hP := evalS4SideSecant_sound (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
              hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
              (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
              (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
              (hcaps (evalS4SideSecant_amax_ok hpo)).1 hF.hnpP hpo
            change if op.excluded = true then False else _ at hP
            cases hpe : op.excluded
            · rw [bsel_ff hpe] at hchk
              rw [hpe, if_neg (by decide)] at hP
              dsimp only at hP
              rw [hF.hsqP] at hP
              have hm_nn : 0 ≤ pow_sum hF.aM 4 := pow_sum_four_nonneg _
              cases hfl : useFlat
              · rw [bsel_ff hfl] at hchk
                obtain ⟨hokp, hchk2⟩ := band_eq_true_iff.mp hchk
                have hp_nn : 0 ≤ pow_sum hF.aP 4 - op.muTiltLb.lbOf * (S.β - bLo) :=
                  sub_nonneg.mpr hP.2.2.2.2.2.2.2.2
                have hp_ge : fPow52 op.k0Ub.ubOf hF.vP / op.cSecUb.ubOf ≤
                    pow_sum hF.aP 4 - op.muTiltLb.lbOf * (S.β - bLo) := by
                  linarith [hP.2.2.2.2.2.2.1]
                have hs1 := evalSingleSideAt_sound hP.2.2.2.2.1 hvpMinM
                  (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb) hvpMin_le hp_nn hp_ge hokp
                have hfp_nn := evalSingleSideAt_slope_nonneg hokp
                have hdiff : x - ratReal xaQ ≤ hF.vP - (vLo + ratReal xaQ + ratReal d0Q) := by
                  linarith [hvP_eq]
                set res := evalSingleSideAt vpMin op.k0Ub op.cSecUb
                have hmul : res.2.1.lbOf * (x - ratReal xaQ) ≤
                    res.2.1.lbOf * (hF.vP - (vLo + ratReal xaQ + ratReal d0Q)) :=
                  mul_le_mul_of_nonneg_left hdiff hfp_nn
                have hlow : res.1.lbOf + res.2.1.lbOf * (x - ratReal xaQ) +
                    op.muTiltLb.lbOf * (S.β - bLo) ≤ pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                  dsimp only [res] at hs1 hmul ⊢; linarith [hs1.2.2]
                exact checkPair_sound res.1 res.2.1 op.muTiltLb
                  res.1.lbOf res.2.1.lbOf op.muTiltLb.lbOf
                  (BLb_of_Bmem (Bmem_lbOf res.1)) (BLb_of_Bmem (Bmem_lbOf res.2.1))
                  (BLb_of_Bmem (Bmem_lbOf op.muTiltLb)) hlow hchk2
              · rw [bsel_tf hfl] at hchk
                have hlow : vpMin.lbOf ^ 2 * op.s0Lb.lbOf + 0 * (x - ratReal xaQ) +
                    0 * (S.β - bLo) ≤ pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                  linarith [hP.2.2.2.2.2.1]
                exact checkPair_sound (B.mul (B.sq vpMin) op.s0Lb).lowerBall B.zero B.zero
                  (vpMin.lbOf ^ 2 * op.s0Lb.lbOf) 0 0
                  (BLb_lowerBall (BLb_of_Bmem (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))))
                  (BLb_of_Bmem Bmem_zero) (BLb_of_Bmem Bmem_zero) hlow hchk
            · rw [hpe, if_pos rfl] at hP; exact hP.elim
        · exact (hlt_cap ho).elim
    · -- Early `flatUb ≤ uLimB` branch:
      have hshift : BUb flatShift (gBLoc * (S.β - bLo)) :=
        posPartB_mul_le hgBL (Bmem_sub hbHiM hbLoM) (by linarith) (S.β - bLo) hdB_nn hdB_le
      have hc0 : BUb (B.add (B.sub (B.mul mB xaB) d0BaseB) flatShift)
          (ratReal mQ * ratReal xaQ - d0Base + gBLoc * (S.β - bLo)) :=
        BUb_add (BUb_sub (BUb_of_Bmem (Bmem_mul (Bmem_qToB mQ) hxaM)) hd0B) hshift
      have hpoly := BUb_poly5MaxUb hxa_ok hxb_ok hdv_ok hxa_nn hc0
        (BUb_of_Bmem (Bmem_qToB mQ)) (BUb_of_Bmem (Bmem_sub (Bmem_qToB gVLocQ) (Bmem_qToB mQ)))
        hx_lo hx_hi hdv_nn hdv_min
      have hobj : ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * dv ≤
          (ratReal mQ * ratReal xaQ - d0Base + gBLoc * (S.β - bLo)) +
            ratReal mQ * (x - ratReal xaQ) + (ratReal gVLocQ - ratReal mQ) * dv := by
        rw [hW1_eq]; linarith
      exact hobj.trans (B_le_ub_lb hflB hpoly huLim)

/-- Soundness of the `x̃_V`-panel coupled linear loop (`checkXtildeVLinLoop`). -/
theorem checkXtildeVLinLoop_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ mQ gVLocQ : QPair}
    {d0BaseB gBLocB uLimB : B} {d0Base gBLoc uLim : ℝ}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hd0B : BLb d0BaseB d0Base) (hd0_le_S4 : d0Base ≤ 2 * S.S4c)
    (hgBL : Bmem gBLocB gBLoc) (huLim : BLb uLimB uLim)
    {xEndQ : QPair} (hx_end : S.W1d + (S.v - ratReal vLoQ) ≤ ratReal xEndQ) :
    ∀ (panels : List XtildeVLinPanel) (xPrevQ : QPair),
      qOk xPrevQ = true → 0 ≤ ratReal xPrevQ →
      ratReal xPrevQ ≤ S.W1d + (S.v - ratReal vLoQ) →
      (panels ≠ [] ∨ ratReal xPrevQ < S.W1d + (S.v - ratReal vLoQ)) →
      checkXtildeVLinLoop bLoQ bHiQ vLoQ vHiQ mQ gVLocQ d0BaseB gBLocB uLimB xPrevQ xEndQ panels = true →
      ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - ratReal bLoQ) +
        ratReal gVLocQ * (S.v - ratReal vLoQ) ≤ uLim := by
  intro panels
  induction panels with
  | nil =>
    intro xPrevQ _ _ _ hne hc
    exfalso; unfold checkXtildeVLinLoop at hc
    rcases hne with hn | hlt
    · exact hn rfl
    · have := (qLe_sound hc).2.2; linarith
  | cons p rest ih =>
    intro xPrevQ hprev_ok hprev_nn hlo _ hc
    unfold checkXtildeVLinLoop at hc
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    obtain ⟨hord_b, hpan⟩ := band_eq_true_iff.mp h1
    have hxb_ok : qOk p.xHi = true := (qLe_sound hord_b).2.1
    have hord_r : ratReal xPrevQ ≤ ratReal p.xHi := (qLe_sound hord_b).2.2
    have hxb_nn : 0 ≤ ratReal p.xHi := hprev_nn.trans hord_r
    rcases le_or_gt (S.W1d + (S.v - ratReal vLoQ)) (ratReal p.xHi) with hle | hgt
    · set bLo := qToB bLoQ; set bHi := qToB bHiQ
      set vLo := qToB vLoQ; set vHi := qToB vHiQ
      set dvMaxQ := qSub vHiQ vLoQ
      have hdv_ok : qOk dvMaxQ = true := qOk_sub hvHi_ok hvLo_ok
      have hdv_hi : S.v - ratReal vLoQ ≤ ratReal dvMaxQ := by
        dsimp only [dvMaxQ]; rw [ratReal_sub hvHi_ok hvLo_ok]; linarith
      have hvCapM : Bmem (B.sub B.one (B.sq bLo)) (1 - ratReal bLoQ ^ 2) :=
        Bmem_sub Bmem_one (Bmem_sq (Bmem_qToB bLoQ))
      have hbudget := S.abs_Delta_le_budget
      have hcap_le : ratReal vLoQ + ratReal xPrevQ + |S.Delta| ≤ 1 - ratReal bLoQ ^ 2 := by
        have hsq : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hbLo_nn hBlo 2
        linarith
      cases hov : B.lt (B.sub B.one (B.sq bLo)) (B.add vLo (qToB xPrevQ))
      · rw [bsel_ff hov] at hpan
        set dMaxB := bestUb (B.scalePow2 (B.sqrtNonneg (B.mul vHi (qToB p.xHi))) 1)
          (B.sub (B.sub B.one (B.sq bLo)) (B.add vLo (qToB xPrevQ)))
        have hW1_le : S.W1d ≤ ratReal p.xHi := by linarith
        have hdMax : BUb dMaxB |S.Delta| := by
          have h1 : |S.Delta| ≤ 2 * Real.sqrt (ratReal vHiQ * ratReal p.xHi) :=
            S.abs_Delta_le_two_sqrt.trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul hVhi hW1_le (w1d_nonneg S)
                (hvLo_nn.trans (hVlo.trans hVhi)))) zero_le_two)
          have h2 : |S.Delta| ≤ (1 - ratReal bLoQ ^ 2) - (ratReal vLoQ + ratReal xPrevQ) := by linarith
          exact BUb_bestUb
            (BUb_mono h1 (BUb_of_Bmem (Bmem_double (Bmem_sqrtNN
              (Bmem_mul (Bmem_qToB vHiQ) (Bmem_qToB p.xHi))))))
            (BUb_mono h2 (BUb_of_Bmem (Bmem_sub hvCapM (Bmem_add (Bmem_qToB vLoQ) (Bmem_qToB xPrevQ)))))
        cases hneg : B.negPred dMaxB
        · rw [bsel_ff hneg] at hpan
          have hbl_ok' : bLo.ok = true := (qToB_ok_iff bLoQ).mpr hbLo_ok
          have hbh_ok' : bHi.ok = true := (qToB_ok_iff bHiQ).mpr hbHi_ok
          have hxb_ok' : (qToB p.xHi).ok = true := (qToB_ok_iff p.xHi).mpr hxb_ok
          have hcOth_ok : (s4CothB bHi (qToB p.xHi)).ok = true := by
            unfold s4CothB; rw [(B.upperBall_spec _).1]
            exact B_add_ok_of (B_mul_ok_of rfl (B_sq_ok_of hbh_ok'))
              (B_scalePow2_ok_of (B_min_ok_of (B_sq_ok_of hbh_ok') hxb_ok'))
          have hcOth_ge := BUb_s4CothB (Bmem_qToB bHiQ) (Bmem_qToB p.xHi) hcOth_ok
          have hamax_le : BUb (B.min (B.min (B.scalePow2 bHi 1)
              (B.add bHi (B.sqrtNonneg (qToB p.xHi)))) (B.sub B.one bLo)).upperBall
              (min (min (2 * ratReal bHiQ) (ratReal bHiQ + Real.sqrt (ratReal p.xHi))) (1 - ratReal bLoQ)) :=
            BUb_upperBall (BUb_of_Bmem (Bmem_min (Bmem_min (Bmem_double (Bmem_qToB bHiQ))
              (Bmem_add (Bmem_qToB bHiQ) (Bmem_sqrtNN (Bmem_qToB p.xHi))))
              (Bmem_sub Bmem_one (Bmem_qToB bLoQ))))
          cases hdp : p.dPanels with
          | nil => rw [hdp] at hpan; cases hpan
          | cons dp restD =>
            rw [hdp] at hpan
            have walkD : ∀ (l : List S4FiberDeltaPanel) (dPrevQ : QPair),
                ratReal dPrevQ ≤ |S.Delta| → (l ≠ [] ∨ ratReal dPrevQ < |S.Delta|) →
                checkS4FiberDeltaCoverLin bLo bHi vLo (B.sub B.one (B.sq bLo))
                  (B.min (B.min (B.scalePow2 bHi 1) (B.add bHi (B.sqrtNonneg (qToB p.xHi))))
                    (B.sub B.one bLo)).upperBall
                  (s4CothB bHi (qToB p.xHi)) (qToB xPrevQ) (qToB p.xHi) d0BaseB gBLocB uLimB dMaxB
                  xPrevQ p.xHi dvMaxQ mQ gVLocQ dPrevQ l = true →
                ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - ratReal bLoQ) +
                  ratReal gVLocQ * (S.v - ratReal vLoQ) ≤ uLim := by
              intro l
              induction l with
              | nil =>
                intro dPrevQ _ hne hc
                exfalso; unfold checkS4FiberDeltaCoverLin at hc
                rcases hne with hn | hlt
                · exact hn rfl
                · have := B_le_ub_lb hc hdMax (BLb_of_Bmem (Bmem_qToB dPrevQ)); linarith
              | cons q0 rq ihd =>
                intro dPrevQ hdPrev _ hc
                unfold checkS4FiberDeltaCoverLin at hc
                obtain ⟨h1d, h2d⟩ := band_eq_true_iff.mp hc
                rcases le_or_gt |S.Delta| (ratReal q0.dHi) with hleD | hgtD
                · exact checkS4FiberDeltaLinUb_sound S (Bmem_qToB bLoQ) (Bmem_qToB bHiQ)
                    (Bmem_qToB vLoQ) hvCapM (Bmem_qToB xPrevQ) (Bmem_qToB p.xHi)
                    hprev_ok hxb_ok hdv_ok hprev_nn hbLo_nn hBlo hBhi hVlo hdv_hi
                    hlo hle hdPrev hleD hamax_le hcOth_ge hd0B hd0_le_S4 hgBL huLim q0.wit h1d
                · exact ihd q0.dHi hgtD.le (Or.inr hgtD) h2d
            exact walkD (dp :: restD) qZero (by rw [ratReal_zero]; exact abs_nonneg _)
              (Or.inl (List.cons_ne_nil _ _)) hpan
        · exfalso; have hlt := B_negPred_ok hneg
          linarith [hdMax hlt.1, abs_nonneg S.Delta]
      · exfalso; have := B.lt_sound hov hvCapM (Bmem_add (Bmem_qToB vLoQ) (Bmem_qToB xPrevQ))
        linarith [abs_nonneg S.Delta]
    · exact ih p.xHi hxb_ok hxb_nn hgt.le (Or.inr hgt) h2

end YuQ9.Cert.FourierSound


