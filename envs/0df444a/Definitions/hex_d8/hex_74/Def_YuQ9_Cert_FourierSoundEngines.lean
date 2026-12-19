-- Prove2me | Definitions.hex_d8.hex_74.Def_YuQ9_Cert_FourierSoundEngines
-- name    : YuQ9_Cert_FourierSoundEngines
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T15:46:19.760345+00:00
-- url     : https://prove2.me/theorems/d874b086-c61c-5250-b613-3a974e8c6d5a
-- title:
--   Upstream lift: YuQ9.Cert.FourierSoundEngines
-- statement:
--   Verbatim lift of the upstream file YuQ9.Cert.FourierSoundEngines from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Helper turning `evalSideBound` on both sides + combiner into `PairLinOut` bound for `O : OrientedFtilde`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_fb.hex_bf.Def_YuQ9_Cert_FourierSoundSide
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

Soundness of the mid- and top-level `FourierEval` witness engines:
1. `Ftilde` pair linear checker (`checkFtildeExclPair`, `evalFtildePoly5Ub`, `checkMbigSlicesExcl`,
   `evalMbigSlicesPoly5`, `checkFtildeDeltaExcl`, `checkFtildeDeltaLinUb`, `checkXtildePanelExcl`,
   `checkXtildeExclLoop`, `checkXtildeLinLoop`).
2. Mode 4 `S4Lagrange` minority-fiber checkers (`checkS4FiberDeltaExcl`, `checkS4FiberDeltaLinUb`,
   `checkXtildeVPanelExcl`, `checkXtildeVExclLoop`, `checkXtildeVLinLoop`).
3. Sub-cell exclusion & envelope evaluators (`checkCellExcl`, `evalD0Flat`, `evalW1dCell`,
   `evalCoupledCell`).
4. 2D grid partition soundness (`checkRetiltCell`, `lastCutEq`, `checkCutRow`, `checkCutGrid`,
   `checkExclRow`, `checkExclGrid`), exporting **`checkFourierCut_sound_section`** and
   **`checkFourierExcl_sound_section`**.
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma bsel_t {α : Type} {c : Bool} {a b : α} (h : c = true) : bsel c a b = a := by
  rw [h]; rfl

private lemma bsel_f {α : Type} {c : Bool} {a b : α} (h : c = false) : bsel c a b = b := by
  rw [h]; rfl

private lemma B_up_ok {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h

private lemma B_lo_ok {x : B} (h : x.lowerBall.ok = true) : x.ok = true := by
  rw [(B.lowerBall_spec x).1] at h; exact h

private lemma B_up_ge {x : B} {v : ℝ} (h : Bmem x v) (hok : x.upperBall.ok = true) :
    v ≤ x.upperBall.ubOf := by
  rw [(B.upperBall_spec x).2.2]
  exact ((Bin_iff_Icc x v).mp (h (B_up_ok hok))).2

private lemma B_lo_le {x : B} {v : ℝ} (h : Bmem x v) (hok : x.lowerBall.ok = true) :
    x.lowerBall.lbOf ≤ v := by
  rw [(B.lowerBall_spec x).2.1]
  exact ((Bin_iff_Icc x v).mp (h (B_lo_ok hok))).1

private lemma maxUb_ok_left' {a b : B} (h : (maxUb a b).ok = true) : a.ok = true := by
  unfold maxUb at h
  exact (B_max_ok_parts (B_up_ok h)).1

private lemma maxUb_ok_right' {a b : B} (h : (maxUb a b).ok = true) : b.ok = true := by
  unfold maxUb at h
  exact (B_max_ok_parts (B_up_ok h)).2

private lemma maxUb_ok_of' {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (maxUb a b).ok = true := by
  unfold maxUb
  rw [(B.upperBall_spec _).1]
  have : (B.max a b).ok = band a.ok b.ok := rfl
  rw [this, ha, hb]; rfl

private lemma maxUb_ge_left' {a b : B} (h : (maxUb a b).ok = true) : a.ubOf ≤ (maxUb a b).ubOf := by
  unfold maxUb at h ⊢
  exact (le_max_left a.ubOf b.ubOf).trans (B_up_ge (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b)) h)

private lemma maxUb_ge_right' {a b : B} (h : (maxUb a b).ok = true) : b.ubOf ≤ (maxUb a b).ubOf := by
  unfold maxUb at h ⊢
  exact (le_max_right a.ubOf b.ubOf).trans (B_up_ge (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b)) h)

private lemma B_add_ok_of' {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.add a b).ok = true := by
  have heq : (B.add a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma combineSymPair_eMax_eq {wLoB d0B d1B cAUb mUb eUb : B}
    (hok : (combineSymPair wLoB d0B d1B cAUb mUb eUb).ok = true) :
    (combineSymPair wLoB d0B d1B cAUb mUb eUb).eMax = eUb := by
  unfold combineSymPair at hok ⊢
  cases hc : band (band (B.nonneg d0B) (B.le d0B d1B))
      (band (B.pos mUb) (fPow52ConvexOk cAUb (B.sub wLoB d1B)))
  · rw [bsel_f hc] at hok; cases hok
  · rw [bsel_t hc]

private lemma combineSymPair_excluded_eq {wLoB d0B d1B cAUb mUb eUb : B} :
    (combineSymPair wLoB d0B d1B cAUb mUb eUb).excluded = false := by
  unfold combineSymPair
  cases hc : band (band (B.nonneg d0B) (B.le d0B d1B))
      (band (B.pos mUb) (fPow52ConvexOk cAUb (B.sub wLoB d1B)))
  · rw [bsel_f hc]
  · rw [bsel_t hc]

private lemma B_nonneg_false_lbOf_le_zero {a : B} (hok : a.ok = true)
    (hf : B.nonneg a = false) : a.lbOf ≤ 0 := by
  have hdef : B.nonneg a = band a.ok (bsel (Nat.blt a.M (Nat.add B.cO a.R)) false true) := rfl
  rw [hdef, hok] at hf
  have hblt : a.M.blt (B.cO + a.R) = true := by
    cases h : a.M.blt (B.cO + a.R)
    · rw [show a.M.blt (B.cO.add a.R) = false from h] at hf; cases hf
    · rfl
  have hlt : a.M < B.cO + a.R := (Nat.blt_eq).mp hblt
  have hcO : (B.cO : ℝ) = (2 : ℝ) ^ (192 : ℕ) := by
    have : B.cO = 2 ^ 192 := by decide
    rw [this, Nat.cast_pow]; norm_num
  have hlt' : (a.M : ℝ) < (2 : ℝ) ^ (192 : ℕ) + (a.R : ℝ) := by
    have h := Nat.cast_lt (α := ℝ).mpr hlt
    push_cast at h; rwa [hcO] at h
  unfold B.lbOf B.mid B.rad
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (96 : ℕ) by positivity,
    div_le_div_of_nonneg_right (show (a.M : ℝ) - (2 : ℝ) ^ (192 : ℕ) ≤ (a.R : ℝ) by linarith)
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (96 : ℕ) by positivity)]

private lemma rectPair_alg {l0 lp lm sw fpp fpm ep em eMax w wLo d0 d1 Δ xP xM w1d p4 m4 : ℝ}
    (hl0 : l0 ≤ lp + lm) (hsw : sw ≤ fpp + fpm) (hwlo : wLo ≤ w)
    (hd0 : d0 ≤ Δ) (hd1 : Δ ≤ d1) (hfpp : 0 ≤ fpp) (hfpm : 0 ≤ fpm)
    (hp : lp + fpp * (w + Δ - (wLo + d0)) ≤ p4 + ep * xP)
    (hm : lm + fpm * (w - Δ - (wLo - d1)) ≤ m4 + em * xM)
    (he : ep * xP + em * xM ≤ eMax * w1d) :
    l0 + sw * (w - wLo) - eMax * w1d ≤ p4 + m4 := by
  have h1 : w - wLo ≤ w + Δ - (wLo + d0) := by linarith
  have h2 : w - wLo ≤ w - Δ - (wLo - d1) := by linarith
  have h3 : sw * (w - wLo) ≤ (fpp + fpm) * (w - wLo) :=
    mul_le_mul_of_nonneg_right hsw (sub_nonneg.mpr hwlo)
  have h4 : fpp * (w - wLo) ≤ fpp * (w + Δ - (wLo + d0)) :=
    mul_le_mul_of_nonneg_left h1 hfpp
  have h5 : fpm * (w - wLo) ≤ fpm * (w - Δ - (wLo - d1)) :=
    mul_le_mul_of_nonneg_left h2 hfpm
  linarith

lemma poly5MaxUb_c0_ok {xaQ xbQ dwMaxQ : QPair} {c0B cxB cyB : B}
    (h : (poly5MaxUb xaQ xbQ dwMaxQ c0B cxB cyB).ok = true) : c0B.ok = true := by
  unfold poly5MaxUb at h
  have h1 : (maxUb (maxUb
      (B.add (B.add c0B (B.mul cxB (B.sub (qToB xaQ) (qToB xaQ)))) (B.mul cyB (qToB qZero)))
      (B.add (B.add c0B (B.mul cxB (B.sub (qToB xbQ) (qToB xaQ)))) (B.mul cyB (qToB qZero))))
      (maxUb
      (B.add (B.add c0B (B.mul cxB (B.sub (qToB xaQ) (qToB xaQ)))) (B.mul cyB (qToB (qMin xaQ dwMaxQ))))
      (B.add (B.add c0B (B.mul cxB (B.sub (qToB xbQ) (qToB xaQ)))) (B.mul cyB (qToB (qMin xbQ dwMaxQ)))))).ok = true := by
    cases hc : band (qLt xaQ dwMaxQ) (qLt dwMaxQ xbQ)
    · rw [bsel_f hc] at h; exact h
    · rw [bsel_t hc] at h; exact maxUb_ok_left' h
  exact (B_add_ok_parts (B_add_ok_parts (maxUb_ok_left' (maxUb_ok_left' h1))).1).1

lemma Bmem_sqrtNN {a : B} {x : ℝ} (h : Bmem a x) :
    Bmem (B.sqrtNonneg a) (Real.sqrt x) :=
  Bmem_sqrtNonneg h

/-! ## 1. Parseval & Coordinate Bounds for `FourierSection` -/

lemma w1d_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι) :
    0 ≤ S.W1d := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma w1d_le_beta_mul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) : S.W1d ≤ S.β * (1 - S.β) := by
  have hparseval : ∑ T : Finset ι, fc S.d T ^ 2 = S.β := by
    have h := plancherel S.d S.d
    have hsq : (fun z => S.d z * S.d z) = fun z => S.d z ^ 2 := funext fun z => by ring
    rw [hsq, S.E_d_sq] at h
    simpa [sq] using h.symm
  have hdisj : Disjoint ({∅} : Finset (Finset ι))
      ((Finset.univ : Finset ι).image fun j => ({j} : Finset ι)) := by
    rw [Finset.disjoint_singleton_left]; simp [Finset.singleton_ne_empty]
  have hW1 : S.W1d = ∑ T ∈ (Finset.univ : Finset ι).image (fun j => ({j} : Finset ι)),
      fc S.d T ^ 2 := by
    unfold FourierSection.W1d FourierSection.dh pow_sum
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  have hsum_le : fc S.d ∅ ^ 2 + S.W1d ≤ ∑ T : Finset ι, fc S.d T ^ 2 := by
    rw [hW1, show fc S.d ∅ ^ 2 = ∑ T ∈ ({∅} : Finset (Finset ι)), fc S.d T ^ 2 by simp,
      ← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hfc0 : fc S.d ∅ = S.β := by
    unfold fc FourierSection.β; simp [chi_empty]
  rw [hfc0, hparseval] at hsum_le; linarith

lemma b1mb_le_maxQ {bLoQ bHiQ : QPair} (hbl : qOk bLoQ = true) (hbh : qOk bHiQ = true)
    {β : ℝ} (hlo : ratReal bLoQ ≤ β) (hhi : β ≤ ratReal bHiQ) :
    qOk (b1mbMaxQ bLoQ bHiQ) = true ∧ β * (1 - β) ≤ ratReal (b1mbMaxQ bLoQ bHiQ) := by
  have hq12_ok : qOk (1, 2) = true := by decide
  have hq12_eq : ratReal (1, 2) = 1 / 2 := by unfold ratReal; norm_num
  have hq14_eq : ratReal (1, 4) = 1 / 4 := by unfold ratReal; norm_num
  cases hc : band (qLe bLoQ (1, 2)) (qLe (1, 2) bHiQ)
  · have hbm : b1mbMaxQ bLoQ bHiQ = qMax (qMul bLoQ (qSub qOne bLoQ)) (qMul bHiQ (qSub qOne bHiQ)) := by
      unfold b1mbMaxQ; rw [bsel_f hc]
    rw [hbm]
    have hml_ok := qOk_mul hbl (qOk_sub qOk_one hbl)
    have hmh_ok := qOk_mul hbh (qOk_sub qOk_one hbh)
    refine ⟨qOk_max hml_ok hmh_ok, ?_⟩
    rw [ratReal_max hml_ok hmh_ok, ratReal_mul, ratReal_sub qOk_one hbl, ratReal_one,
        ratReal_mul, ratReal_sub qOk_one hbh, ratReal_one]
    have hnot : ratReal bLoQ > 1 / 2 ∨ ratReal bHiQ < 1 / 2 := by
      cases h1 : qLe bLoQ (1, 2)
      · left; have h := qLe_false_gt hbl hq12_ok h1; rwa [hq12_eq] at h
      · right
        have h2 : qLe (1, 2) bHiQ = false := by
          cases h2' : qLe (1, 2) bHiQ
          · rfl
          · rw [h1, h2'] at hc; cases hc
        have h := qLe_false_gt hq12_ok hbh h2; rwa [hq12_eq] at h
    rcases hnot with h1 | h2
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  · have hbm : b1mbMaxQ bLoQ bHiQ = (1, 4) := by unfold b1mbMaxQ; rw [bsel_t hc]
    rw [hbm]; refine ⟨by decide, ?_⟩
    rw [hq14_eq]; nlinarith [sq_nonneg (β - 1 / 2)]

lemma trivXtildeMaxQ_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair}
    (hb_ok : qOk bLoQ = true) (hbh_ok : qOk bHiQ = true)
    (hv_ok : qOk vLoQ = true) (hvh_ok : qOk vHiQ = true)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (_hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ) :
    qOk (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) = true ∧
    S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤
      ratReal (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) := by
  have ⟨hm_ok, hm_le⟩ := b1mb_le_maxQ hb_ok hbh_ok hBlo hBhi
  have hw1 := w1d_le_beta_mul_one_sub S
  have h1 : S.β ^ 2 + S.v + S.W1d ≤ 1 := by
    have hp := S.wPos_le_one; have hn := S.wNeg_le_one
    unfold FourierSection.wPos at hp; unfold FourierSection.wNeg at hn; linarith
  have hβ_sq : S.β ^ 2 ≤ ratReal bHiQ ^ 2 := pow_le_pow_left₀ S.β_nonneg hBhi 2
  unfold trivXtildeMaxQ
  have hdw_ok := qOk_add (qOk_sub (qOk_sq hbh_ok) (qOk_sq hb_ok)) (qOk_sub hvh_ok hv_ok)
  have hc1_ok := qOk_add hm_ok hdw_ok
  have hc2_ok := qOk_sub qOk_one (qOk_add (qOk_sq hb_ok) hv_ok)
  have hc3_ok := qOk_add (qOk_sub hbh_ok (qOk_sq hb_ok)) (qOk_sub hvh_ok hv_ok)
  refine ⟨qOk_min hc1_ok (qOk_min hc2_ok hc3_ok), ?_⟩
  rw [ratReal_min hc1_ok (qOk_min hc2_ok hc3_ok), ratReal_min hc2_ok hc3_ok,
      ratReal_add hm_ok hdw_ok, ratReal_add (qOk_sub (qOk_sq hbh_ok) (qOk_sq hb_ok)) (qOk_sub hvh_ok hv_ok),
      ratReal_sub (qOk_sq hbh_ok) (qOk_sq hb_ok), ratReal_sq, ratReal_sq,
      ratReal_sub qOk_one (qOk_add (qOk_sq hb_ok) hv_ok), ratReal_one,
      ratReal_add (qOk_sq hb_ok) hv_ok, ratReal_sq,
      ratReal_add (qOk_sub hbh_ok (qOk_sq hb_ok)) (qOk_sub hvh_ok hv_ok),
      ratReal_sub hbh_ok (qOk_sq hb_ok), ratReal_sq,
      ratReal_sub hvh_ok hv_ok]
  refine le_min (by linarith) (le_min (by linarith) (by
    have hwb : S.W1d + S.β ^ 2 ≤ S.β := by linarith [show S.β * (1 - S.β) = S.β - S.β ^ 2 by ring]
    linarith))

lemma trivXtildeVMaxQ_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair}
    (hb_ok : qOk bLoQ = true) (hbh_ok : qOk bHiQ = true)
    (hv_ok : qOk vLoQ = true) (hvh_ok : qOk vHiQ = true)
    (hb_nn : 0 ≤ ratReal bLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (_hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ) :
    qOk (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) = true ∧
    S.W1d + (S.v - ratReal vLoQ) ≤ ratReal (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) := by
  have ⟨hm_ok, hm_le⟩ := b1mb_le_maxQ hb_ok hbh_ok hBlo hBhi
  have hw1 := w1d_le_beta_mul_one_sub S
  have h1 : S.β ^ 2 + S.v + S.W1d ≤ 1 := by
    have hp := S.wPos_le_one; have hn := S.wNeg_le_one
    unfold FourierSection.wPos at hp; unfold FourierSection.wNeg at hn; linarith
  have hb2 : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hb_nn hBlo 2
  unfold trivXtildeVMaxQ
  have hc1_ok := qOk_add hm_ok (qOk_sub hvh_ok hv_ok)
  have hc2_ok := qOk_sub qOk_one (qOk_add (qOk_sq hb_ok) hv_ok)
  refine ⟨qOk_min hc1_ok hc2_ok, ?_⟩
  rw [ratReal_min hc1_ok hc2_ok, ratReal_add hm_ok (qOk_sub hvh_ok hv_ok),
      ratReal_sub hvh_ok hv_ok, ratReal_sub qOk_one (qOk_add (qOk_sq hb_ok) hv_ok),
      ratReal_one, ratReal_add (qOk_sq hb_ok) hv_ok, ratReal_sq]
  exact le_min (by linarith) (by linarith)

private lemma S4_Ftilde_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    pow_sum S.coeffPos 4 + pow_sum S.coeffNeg 4 ≤
      2 * B_hi ^ 4 + 2 * S.S4c + 14 * B_hi ^ 2 * S.W1d := by
  rw [S.S4_Ftilde_sum]
  have hβ4 : S.β ^ 4 ≤ B_hi ^ 4 := pow_le_pow_left₀ S.β_nonneg hBhi 4
  have ha2 : ∀ j : ι, S.a j ^ 2 ≤ B_hi ^ 2 := fun j =>
    pow_le_pow_left₀ (S.a_nonneg j) ((S.a_le_β j).trans hBhi) 2
  have hd2 : ∀ j : ι, S.dh j ^ 2 ≤ B_hi ^ 2 := fun j => by
    rw [← sq_abs (S.dh j)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((S.hfib_mono j).trans ((S.a_le_β j).trans hBhi)) 2
  have hcross : ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 ≤ B_hi ^ 2 * S.W1d := by
    unfold FourierSection.W1d pow_sum; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha2 j) (sq_nonneg _)
  have hd4 : ∑ j : ι, S.dh j ^ 4 ≤ B_hi ^ 2 * S.W1d := by
    unfold FourierSection.W1d pow_sum; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      calc S.dh j ^ 4 = S.dh j ^ 2 * S.dh j ^ 2 := by ring
        _ ≤ B_hi ^ 2 * S.dh j ^ 2 := mul_le_mul_of_nonneg_right (hd2 j) (sq_nonneg _)
  linarith

private lemma S4c_le_sq_mul_v {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    S.S4c ≤ B_hi ^ 2 * S.v := by
  unfold FourierSection.S4c FourierSection.v pow_sum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    have ha : S.a j ^ 2 ≤ B_hi ^ 2 := pow_le_pow_left₀ (S.a_nonneg j) ((S.a_le_β j).trans hBhi) 2
    calc S.a j ^ 4 = S.a j ^ 2 * S.a j ^ 2 := by ring
      _ ≤ B_hi ^ 2 * S.a j ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)

private lemma coeff_abs_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    (∀ o : Option ι, |S.coeffPos o| ≤ min (2 * B_hi) (B_hi + Real.sqrt S.W1d)) ∧
    (∀ o : Option ι, |S.coeffNeg o| ≤ min (2 * B_hi) (B_hi + Real.sqrt S.W1d)) := by
  have hB0 : 0 ≤ B_hi := S.β_nonneg.trans hBhi
  constructor <;> intro o <;> cases o with
  | none =>
    simp only [FourierSection.coeffPos, FourierSection.coeffNeg, abs_neg, abs_of_nonneg S.β_nonneg]
    exact le_min (by linarith) (by linarith [Real.sqrt_nonneg S.W1d])
  | some j =>
    have hdh : |S.dh j| ≤ S.a j := S.hfib_mono j
    have ha : S.a j ≤ B_hi := (S.a_le_β j).trans hBhi
    have hd_sq : S.dh j ^ 2 ≤ S.W1d :=
      Finset.single_le_sum (f := fun i => S.dh i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hd_rt : |S.dh j| ≤ Real.sqrt S.W1d := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd_sq
    simp only [FourierSection.coeffPos, FourierSection.coeffNeg]
    refine le_min ?_ ?_
    all_goals first
      | (calc |S.a j + S.dh j| ≤ |S.a j| + |S.dh j| := abs_add_le _ _
            _ = S.a j + |S.dh j| := by rw [abs_of_nonneg (S.a_nonneg j)]
            _ ≤ _ := by linarith)
      | (calc |S.a j - S.dh j| ≤ |S.a j| + |S.dh j| := abs_sub _ _
            _ = S.a j + |S.dh j| := by rw [abs_of_nonneg (S.a_nonneg j)]
            _ ≤ _ := by linarith)

/-! ## 2. Oriented `Ftilde` Pair Package (Unifies `S.Delta ≥ 0` and `S.Delta < 0`!) -/

private structure OrientedFtilde (ι : Type*) [Fintype ι] [DecidableEq ι] (bHi : ℝ) where
  FP : (Option ι → Bool) → ℝ
  FM : (Option ι → Bool) → ℝ
  cP : Option ι → ℝ
  cM : Option ι → ℝ
  w  : ℝ
  Δ  : ℝ
  xP : ℝ
  xM : ℝ
  w1d : ℝ
  hΔ_nn : 0 ≤ Δ
  hFP : ∀ y, |FP y| ≤ 1
  hFM : ∀ y, |FM y| ≤ 1
  hcorrP : E (fun y => FP y * radSum cP y) = ∑ o : Option ι, cP o ^ 2
  hcorrM : E (fun y => FM y * radSum cM y) = ∑ o : Option ι, cM o ^ 2
  hwP : ∑ o : Option ι, cP o ^ 2 = w + Δ
  hwM : ∑ o : Option ι, cM o ^ 2 = w - Δ
  hwP_le1 : w + Δ ≤ 1
  hwM_le1 : w - Δ ≤ 1
  hcapP : ∀ o, |cP o| ≤ min (2 * bHi) (bHi + Real.sqrt w1d)
  hcapM : ∀ o, |cM o| ≤ min (2 * bHi) (bHi + Real.sqrt w1d)
  hxP_eq : xP = ∑ o : Option ι, YuQ9.Fourier.posPart (|cP o| - bHi) ^ 2
  hxM_eq : xM = ∑ o : Option ι, YuQ9.Fourier.posPart (|cM o| - bHi) ^ 2
  hxP_nn : 0 ≤ xP
  hxM_nn : 0 ≤ xM
  hx_sum : xP + xM ≤ w1d
  hS4_sum : pow_sum cP 4 + pow_sum cM 4 = pow_sum (fun _ : Unit => (0 : ℝ)) 4 + (pow_sum cP 4 + pow_sum cM 4)

private noncomputable def orientFtilde {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bHi : ℝ} (hBhi : S.β ≤ bHi) :
    { O : OrientedFtilde ι bHi //
      O.w = S.β ^ 2 + S.v + S.W1d ∧ O.Δ = |S.Delta| ∧ O.w1d = S.W1d ∧
      pow_sum O.cP 4 + pow_sum O.cM 4 = pow_sum S.coeffPos 4 + pow_sum S.coeffNeg 4 ∧
      (∀ o, O.cP o = S.coeffPos o ∨ O.cP o = S.coeffNeg o) ∧
      (∀ o, O.cM o = S.coeffPos o ∨ O.cM o = S.coeffNeg o) } := by
  have hcaps := coeff_abs_cap S hBhi
  have hFP_b : ∀ y, |S.FtildePos y| ≤ 1 := fun y => by
    rcases S.FtildePos_boolean y with h | h <;> simp [h]
  have hFM_b : ∀ y, |S.FtildeNeg y| ≤ 1 := fun y => by
    rcases S.FtildeNeg_boolean y with h | h <;> simp [h]
  have hcorrP : E (fun y => S.FtildePos y * radSum S.coeffPos y) = ∑ o : Option ι, S.coeffPos o ^ 2 := by
    rw [S.E_FtildePos_mul_radSum, ← S.sum_coeffPos_sq]; rfl
  have hcorrM : E (fun y => S.FtildeNeg y * radSum S.coeffNeg y) = ∑ o : Option ι, S.coeffNeg o ^ 2 := by
    rw [S.E_FtildeNeg_mul_radSum, ← S.sum_coeffNeg_sq]; rfl
  have hsumP : ∑ o : Option ι, S.coeffPos o ^ 2 = S.β ^ 2 + S.v + S.W1d + S.Delta := by
    change pow_sum S.coeffPos 2 = _; rw [S.sum_coeffPos_sq]; rfl
  have hsumM : ∑ o : Option ι, S.coeffNeg o ^ 2 = S.β ^ 2 + S.v + S.W1d - S.Delta := by
    change pow_sum S.coeffNeg 2 = _; rw [S.sum_coeffNeg_sq]; rfl
  have hxp_eq : ∑ o : Option ι, YuQ9.Fourier.posPart (|S.coeffPos o| - bHi) ^ 2 = xExcessPos S bHi :=
    xExcess_coeffPos_eq S hBhi
  have hxm_eq : ∑ o : Option ι, YuQ9.Fourier.posPart (|S.coeffNeg o| - bHi) ^ 2 = xExcessNeg S bHi :=
    xExcess_coeffNeg_eq S hBhi
  have hxs_le : xExcessPos S bHi + xExcessNeg S bHi ≤ S.W1d := xExcess_add_le_W1d S hBhi
  by_cases hD : 0 ≤ S.Delta
  · refine ⟨⟨S.FtildePos, S.FtildeNeg, S.coeffPos, S.coeffNeg, S.β ^ 2 + S.v + S.W1d,
      S.Delta, xExcessPos S bHi, xExcessNeg S bHi, S.W1d,
      hD, hFP_b, hFM_b, hcorrP, hcorrM, hsumP, hsumM,
      S.wPos_le_one, S.wNeg_le_one, hcaps.1, hcaps.2,
      hxp_eq.symm, hxm_eq.symm, xExcessPos_nonneg S bHi, xExcessNeg_nonneg S bHi,
      hxs_le, by simp [pow_sum]⟩,
      rfl, (abs_of_nonneg hD).symm, rfl, rfl, fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩
  · have hDn : S.Delta < 0 := lt_of_not_ge hD
    refine ⟨⟨S.FtildeNeg, S.FtildePos, S.coeffNeg, S.coeffPos, S.β ^ 2 + S.v + S.W1d,
      -S.Delta, xExcessNeg S bHi, xExcessPos S bHi, S.W1d,
      by linarith, hFM_b, hFP_b, hcorrM, hcorrP,
      by rw [hsumM]; ring, by rw [hsumP]; ring,
      by have := S.wNeg_le_one; unfold FourierSection.wNeg at this; linarith,
      by have := S.wPos_le_one; unfold FourierSection.wPos at this; linarith,
      hcaps.2, hcaps.1, hxm_eq.symm, hxp_eq.symm, xExcessNeg_nonneg S bHi, xExcessPos_nonneg S bHi,
      by linarith, by simp [pow_sum]⟩,
      rfl, (abs_of_neg hDn).symm, rfl, add_comm _ _, fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩

lemma checkFtildeExclPair_sound {xaB xbB c14B s4BaseB : B} {p : PairLinOut}
    {xa xb x : ℝ} (hxa : Bmem xaB xa) (hxb : Bmem xbB xb)
    (hx_lo : xa ≤ x) (hx_hi : x ≤ xb) (hx_nn : 0 ≤ x)
    (hchk : checkFtildeExclPair xaB xbB c14B s4BaseB p = true)
    (hpl : p.ok = true → p.excluded = false → c14B.ok = true → s4BaseB.ok = true →
      p.l0Lb.lbOf + p.swLb.lbOf * (x - xa) - p.eMax.ubOf * x ≤ s4BaseB.ubOf + c14B.ubOf * x)
    (hpex : p.ok = true → p.excluded = true → False) :
    False := by
  unfold checkFtildeExclPair at hchk
  cases hpo : p.ok
  · rw [bsel_f hpo] at hchk; cases hchk
  · rw [bsel_t hpo] at hchk
    cases hpex_b : p.excluded
    · rw [bsel_f hpex_b] at hchk
      set cLinB := B.add p.eMax c14B
      set gXaB := B.sub (B.sub p.l0Lb (B.mul cLinB xaB)) s4BaseB
      set gSlB := B.sub p.swLb cLinB
      have hgXa_ok : gXaB.ok = true := by
        cases hn : B.nonneg gSlB
        · have hchk' : B.pos (B.add gXaB (B.mul gSlB (B.sub xbB xaB))) = true := by
            have := bsel_f (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
            simpa [gXaB, gSlB, cLinB, this] using hchk
          exact (B_add_ok_parts (B_pos_ok hchk').1).1
        · have hchk' : B.pos gXaB = true := by
            have := bsel_t (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
            simpa [gXaB, gSlB, cLinB, this] using hchk
          exact (B_pos_ok hchk').1
      have hs4_ok : s4BaseB.ok = true := (B_sub_ok_parts hgXa_ok).2
      have hcLin_ok : cLinB.ok = true :=
        (B_mul_ok_parts (B_sub_ok_parts (B_sub_ok_parts hgXa_ok).1).2).1
      have hc14_ok : c14B.ok = true := (B_add_ok_parts hcLin_ok).2
      have hbd := hpl hpo hpex_b hc14_ok hs4_ok
      have hcLin_ge : p.eMax.ubOf + c14B.ubOf ≤ cLinB.ubOf :=
        ((Bin_iff_Icc _ _).mp (Bmem_add (Bmem_ubOf p.eMax) (Bmem_ubOf c14B) hcLin_ok)).2
      have hgXa_m : Bmem gXaB (p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf) :=
        Bmem_sub (Bmem_sub (Bmem_lbOf p.l0Lb) (Bmem_mul (Bmem_ubOf cLinB) hxa)) (Bmem_ubOf s4BaseB)
      have hgSl_m : Bmem gSlB (p.swLb.lbOf - cLinB.ubOf) :=
        Bmem_sub (Bmem_lbOf p.swLb) (Bmem_ubOf cLinB)
      have hre : p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf +
          (p.swLb.lbOf - cLinB.ubOf) * (x - xa) ≤ 0 := by
        have hm : (p.eMax.ubOf + c14B.ubOf) * x ≤ cLinB.ubOf * x :=
          mul_le_mul_of_nonneg_right hcLin_ge hx_nn
        linarith
      have hdx_nn : 0 ≤ x - xa := sub_nonneg.mpr hx_lo
      cases hn : B.nonneg gSlB
      · have hchk' : B.pos (B.add gXaB (B.mul gSlB (B.sub xbB xaB))) = true := by
          have := bsel_f (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
          simpa [gXaB, gSlB, cLinB, this] using hchk
        rcases le_or_gt (p.swLb.lbOf - cLinB.ubOf) 0 with hle | hgt
        · have hpos : 0 < (p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf) +
              (p.swLb.lbOf - cLinB.ubOf) * (xb - xa) :=
            B.pos_sound hchk' (Bmem_add hgXa_m (Bmem_mul hgSl_m (Bmem_sub hxb hxa)))
          have : (p.swLb.lbOf - cLinB.ubOf) * (xb - xa) ≤ (p.swLb.lbOf - cLinB.ubOf) * (x - xa) :=
            mul_le_mul_of_nonpos_left (by linarith) hle
          linarith
        · have hok_sl : gSlB.ok = true :=
            (B_mul_ok_parts (B_add_ok_parts (B_pos_ok hchk').1).2).1
          have hgSl_lb_neg : gSlB.lbOf ≤ 0 := B_nonneg_false_lbOf_le_zero hok_sl hn
          have hpos_m : 0 < (p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf) +
              gSlB.lbOf * (xb - xa) :=
            B.pos_sound hchk' (Bmem_add hgXa_m (Bmem_mul (Bmem_lbOf gSlB) (Bmem_sub hxb hxa)))
          have hneg_t : gSlB.lbOf * (xb - xa) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hgSl_lb_neg (sub_nonneg.mpr (hx_lo.trans hx_hi))
          have hgt_t : 0 ≤ (p.swLb.lbOf - cLinB.ubOf) * (x - xa) := mul_nonneg hgt.le hdx_nn
          linarith
      · have hchk' : B.pos gXaB = true := by
          have := bsel_t (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
          simpa [gXaB, gSlB, cLinB, this] using hchk
        have hpos_a := B.pos_sound hchk' hgXa_m
        have hge : 0 ≤ p.swLb.lbOf - cLinB.ubOf := B.nonneg_sound hn hgSl_m
        have : 0 ≤ (p.swLb.lbOf - cLinB.ubOf) * (x - xa) := mul_nonneg hge hdx_nn
        linarith
    · exact hpex hpo hpex_b

private lemma evalFtildePoly5Ub_sound {xaQ xbQ dwMaxQ mQ gLocQ : QPair}
    {twoBHi4B c14B : B} {p : PairLinOut}
    (hxa_ok : qOk xaQ = true) (hxb_ok : qOk xbQ = true) (hdw_ok : qOk dwMaxQ = true)
    (hxa_nn : 0 ≤ ratReal xaQ)
    {w1d dw x s4c : ℝ}
    (hx_eq : x = w1d + dw) (hx_lo : ratReal xaQ ≤ x) (hx_hi : x ≤ ratReal xbQ)
    (hdw0 : 0 ≤ dw) (hdw_hi : dw ≤ min (ratReal dwMaxQ) x)
    (hw1d_nn : 0 ≤ w1d)
    (hpair : p.ok = true → twoBHi4B.ok = true → c14B.ok = true →
      p.l0Lb.lbOf - twoBHi4B.ubOf + p.swLb.lbOf * (x - ratReal xaQ) -
        (c14B.ubOf + p.eMax.ubOf) * w1d ≤ 2 * s4c) :
    BUb (evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B p)
      (ratReal mQ * w1d - 2 * s4c + ratReal gLocQ * dw) := by
  unfold evalFtildePoly5Ub
  refine BUb_bsel (fun hpo => fun hok => ?_) (fun _ => BUb_badB _)
  set cwB := (B.add c14B p.eMax).upperBall
  set dBaseB := B.sub p.l0Lb twoBHi4B
  set c0B := (B.sub (B.mul (B.add (qToB mQ) cwB) (qToB xaQ)) dBaseB).upperBall
  set cxB := (B.sub (B.add (qToB mQ) cwB) p.swLb).upperBall
  set cyB := (B.sub (qToB gLocQ) (B.add (qToB mQ) cwB)).upperBall
  have hc0_ok : c0B.ok = true := poly5MaxUb_c0_ok hok
  have hcw_ok : cwB.ok = true := (B_add_ok_parts (B_mul_ok_parts (B_sub_ok_parts (B_up_ok hc0_ok)).1).1).2
  have hc14_ok : c14B.ok = true := (B_add_ok_parts (B_up_ok hcw_ok)).1
  have h2b4_ok : twoBHi4B.ok = true := (B_sub_ok_parts (B_sub_ok_parts (B_up_ok hc0_ok)).2).2
  have hcw_ge : c14B.ubOf + p.eMax.ubOf ≤ cwB.ubOf :=
    B_up_ge (Bmem_add (Bmem_ubOf c14B) (Bmem_ubOf p.eMax)) hcw_ok
  have hc0 : BUb c0B ((ratReal mQ + cwB.ubOf) * ratReal xaQ - (p.l0Lb.lbOf - twoBHi4B.ubOf)) :=
    BUb_upperBall (BUb_of_Bmem (Bmem_sub
      (Bmem_mul (Bmem_add (Bmem_qToB mQ) (Bmem_ubOf cwB)) (Bmem_qToB xaQ))
      (Bmem_sub (Bmem_lbOf p.l0Lb) (Bmem_ubOf twoBHi4B))))
  have hcx : BUb cxB ((ratReal mQ + cwB.ubOf) - p.swLb.lbOf) :=
    BUb_upperBall (BUb_of_Bmem (Bmem_sub (Bmem_add (Bmem_qToB mQ) (Bmem_ubOf cwB)) (Bmem_lbOf p.swLb)))
  have hcy : BUb cyB (ratReal gLocQ - (ratReal mQ + cwB.ubOf)) :=
    BUb_upperBall (BUb_of_Bmem (Bmem_sub (Bmem_qToB gLocQ) (Bmem_add (Bmem_qToB mQ) (Bmem_ubOf cwB))))
  have hpoly := BUb_poly5MaxUb hxa_ok hxb_ok hdw_ok hxa_nn hc0 hcx hcy hx_lo hx_hi hdw0 hdw_hi hok
  have hbd := hpair hpo h2b4_ok hc14_ok
  have hmono_w : (c14B.ubOf + p.eMax.ubOf) * w1d ≤ cwB.ubOf * w1d :=
    mul_le_mul_of_nonneg_right hcw_ge hw1d_nn
  have hw : w1d = x - dw := by linarith
  have halg : ratReal mQ * w1d - 2 * s4c + ratReal gLocQ * dw ≤
      ((ratReal mQ + cwB.ubOf) * ratReal xaQ - (p.l0Lb.lbOf - twoBHi4B.ubOf)) +
      ((ratReal mQ + cwB.ubOf) - p.swLb.lbOf) * (x - ratReal xaQ) +
      (ratReal gLocQ - (ratReal mQ + cwB.ubOf)) * dw := by
    have hbd' := hbd.trans (by linarith : 2 * s4c ≤ 2 * s4c)
    rw [hw] at hbd' hmono_w ⊢
    linarith
  exact halg.trans hpoly

/-- Helper turning `evalSideBound` on both sides + combiner into `PairLinOut` bound for `O : OrientedFtilde`. -/
private lemma oriented_asym_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {bHiB wLoB wHiB mRawHiB xpHiB xmHiB d0B d1B dsB : B}
    {wLo wHi d0 d1 ds : ℝ} (O : OrientedFtilde ι bHiB.ubOf)
    {pCert mCert : SideCert}
    (hwLo : Bmem wLoB wLo) (hwHi : Bmem wHiB wHi)
    (hd0 : Bmem d0B d0) (hd1 : Bmem d1B d1) (hds : Bmem dsB ds)
    (hw_lo : wLo ≤ O.w) (hw_hi : O.w ≤ wHi)
    (hD0 : d0 ≤ O.Δ) (hD1 : O.Δ ≤ d1)
    (hmRawP : ∀ o, BUb mRawHiB |O.cP o|) (hmRawM : ∀ o, BUb mRawHiB |O.cM o|)
    (hxp : BUb xpHiB O.xP) (hxm : BUb xmHiB O.xM) :
    let sp := evalSideBound (B.add wLoB d0B) (B.add wHiB d1B) bHiB mRawHiB xpHiB pCert
    let sm := evalSideBound (B.sub wLoB d1B) (B.sub wHiB d0B) bHiB mRawHiB xmHiB mCert
    let pair := bsel (band sp.ok sm.ok)
      (combineAsymPair wLoB d0B d1B dsB sp.cAUb sp.mUb sm.cAUb sm.mUb (maxUb sp.eUb sm.eUb))
      ⟨badB, badB, badB, false, false⟩
    pair.ok = true → pair.excluded = false ∧ 0 ≤ pair.eMax.ubOf ∧
      pair.l0Lb.lbOf + pair.swLb.lbOf * (O.w - wLo) - pair.eMax.ubOf * O.w1d ≤
        pow_sum O.cP 4 + pow_sum O.cM 4 := by
  intro sp sm pair hok
  cases hsm : band sp.ok sm.ok
  · have : pair.ok = false := by dsimp [pair]; rw [bsel_f hsm]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · dsimp [pair] at hok ⊢; rw [bsel_t hsm] at hok ⊢
    obtain ⟨hsp_ok, hsm_ok⟩ := band_eq_true_iff.mp hsm
    have hP := evalSideBound_sound O.FP O.cP pCert O.hFP O.hcorrP
      (BLb_mono (by rw [O.hwP]; linarith) (BLb_of_Bmem (Bmem_add hwLo hd0)))
      (BUb_mono (by rw [O.hwP]; linarith) (BUb_of_Bmem (Bmem_add hwHi hd1)))
      (by rw [O.hwP]; exact O.hwP_le1) hmRawP (fun o => (O.hcapP o).trans (min_le_left _ _))
      (by rw [← O.hxP_eq]; exact hxp) hsp_ok
    have hM := evalSideBound_sound O.FM O.cM mCert O.hFM O.hcorrM
      (BLb_mono (by rw [O.hwM]; linarith) (BLb_of_Bmem (Bmem_sub hwLo hd1)))
      (BUb_mono (by rw [O.hwM]; linarith) (BUb_of_Bmem (Bmem_sub hwHi hd0)))
      (by rw [O.hwM]; exact O.hwM_le1) hmRawM (fun o => (O.hcapM o).trans (min_le_left _ _))
      (by rw [← O.hxM_eq]; exact hxm) hsm_ok
    have hasym := combineAsymPair_sound hwLo hd0 hd1 hds
      (Bmem_ubOf sp.cAUb) (Bmem_ubOf sp.mUb) (Bmem_ubOf sm.cAUb) (Bmem_ubOf sm.mUb)
      hw_lo hD0 hD1 hok
    have he_eq : (combineAsymPair wLoB d0B d1B dsB sp.cAUb sp.mUb sm.cAUb sm.mUb
        (maxUb sp.eUb sm.eUb)).eMax = maxUb sp.eUb sm.eUb := by
      unfold combineAsymPair at hok ⊢
      cases hc : band (band (B.le d0B dsB) (B.le dsB d1B))
          (band (band (B.pos sp.mUb) (B.pos sm.mUb))
            (band (fPow52ConvexOk sp.cAUb (B.add wLoB d0B))
                  (fPow52ConvexOk sm.cAUb (B.sub wLoB d1B))))
      · rw [bsel_f hc] at hok; cases hok
      · rw [bsel_t hc]
    have he_ok : (maxUb sp.eUb sm.eUb).ok = true := by
      rw [← he_eq]; exact hasym.2.2.1
    have hcp : sp.eUb.ubOf * O.xP + sm.eUb.ubOf * O.xM ≤ (maxUb sp.eUb sm.eUb).ubOf * O.w1d := by
      have hp := maxUb_ge_left' he_ok
      have hm := maxUb_ge_right' he_ok
      have hmax_nn : 0 ≤ (maxUb sp.eUb sm.eUb).ubOf := hP.2.2.2.2.1.trans hp
      calc sp.eUb.ubOf * O.xP + sm.eUb.ubOf * O.xM
          ≤ (maxUb sp.eUb sm.eUb).ubOf * O.xP + (maxUb sp.eUb sm.eUb).ubOf * O.xM :=
            add_le_add (mul_le_mul_of_nonneg_right hp O.hxP_nn)
              (mul_le_mul_of_nonneg_right hm O.hxM_nn)
        _ = (maxUb sp.eUb sm.eUb).ubOf * (O.xP + O.xM) := by ring
        _ ≤ (maxUb sp.eUb sm.eUb).ubOf * O.w1d := mul_le_mul_of_nonneg_left O.hx_sum hmax_nn
    have hcomb_eq_ex : (combineAsymPair wLoB d0B d1B dsB sp.cAUb sp.mUb sm.cAUb sm.mUb
        (maxUb sp.eUb sm.eUb)).excluded = false := by
      unfold combineAsymPair
      cases hc : band (band (B.le d0B dsB) (B.le dsB d1B))
          (band (band (B.pos sp.mUb) (B.pos sm.mUb))
            (band (fPow52ConvexOk sp.cAUb (B.add wLoB d0B))
                  (fPow52ConvexOk sm.cAUb (B.sub wLoB d1B))))
      · rw [bsel_f hc]
      · rw [bsel_t hc]
    have hP' := hP.2.2.2.2.2; rw [O.hwP, ← O.hxP_eq] at hP'
    have hM' := hM.2.2.2.2.2; rw [O.hwM, ← O.hxM_eq] at hM'
    refine ⟨hcomb_eq_ex, ?_, ?_⟩
    · rw [he_eq]; exact hP.2.2.2.2.1.trans (maxUb_ge_left' he_ok)
    · rw [he_eq]; linarith [hasym.2.2.2]

private lemma checkMbigSlicesExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB d0B d1B : B}
    {xbQ : QPair} {wLo wHi d0 d1 xa xb x : ℝ} (O : OrientedFtilde ι bHiB.ubOf)
    (hwLo : Bmem wLoB wLo) (hwHi : Bmem wHiB wHi)
    (hxa : Bmem xaB xa) (hxb : Bmem xbB xb)
    (hd0 : Bmem d0B d0) (hd1 : Bmem d1B d1)
    (hx_eq : O.w - wLo = x - xa) (hw_lo : wLo ≤ O.w) (hw_hi : O.w ≤ wHi)
    (hD0 : d0 ≤ O.Δ) (hD1 : O.Δ ≤ d1)
    (hx_lo : xa ≤ x) (hx_hi : x ≤ xb) (hx_nn : 0 ≤ x)
    (hw1d_le : O.w1d ≤ x)
    (hmRawP : ∀ o, BUb mRawHiB |O.cP o|) (hmRawM : ∀ o, BUb mRawHiB |O.cM o|)
    (hS4_le : c14B.ok = true → s4BaseB.ok = true →
      pow_sum O.cP 4 + pow_sum O.cM 4 ≤ s4BaseB.ubOf + c14B.ubOf * x)
    (hxb_ok : qOk xbQ = true) (hxb_eq : ratReal xbQ = xb)
    (hxp_le_xb : O.xP ≤ xb)
    (slices : List (QPair × SideCert × SideCert × QPair)) :
    ∀ {tLoQ : QPair}, qOk tLoQ = true →
      ratReal tLoQ ≤ O.xP →
      slices ≠ [] ∨ ratReal tLoQ < O.xP →
      checkMbigSlicesExcl wLoB wHiB bHiB mRawHiB xaB xbB c14B s4BaseB d0B d1B xbQ tLoQ slices = true →
      False := by
  induction slices with
  | nil =>
    intro tLoQ _ _ hne hchk
    unfold checkMbigSlicesExcl at hchk
    have hle : ratReal xbQ ≤ ratReal tLoQ := (qLe_sound hchk).2.2
    rcases hne with hn | hlt
    · exact hn rfl
    · linarith
  | cons sl rest ih =>
    intro tLoQ htlo_ok htl _ hchk
    rcases sl with ⟨tHiQ, pCert, mCert, dsQ⟩
    unfold checkMbigSlicesExcl at hchk
    obtain ⟨hcur, hnxt⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hord, hpair_ok⟩ := band_eq_true_iff.mp hcur
    obtain ⟨h1, _⟩ := band_eq_true_iff.mp hord
    have ⟨_, hthi_ok, _⟩ := qLe_sound h1
    rcases le_or_gt O.xP (ratReal tHiQ) with hle | hgt
    · have hxm_le : O.xM ≤ ratReal (qSub xbQ tLoQ) := by
        rw [ratReal_sub hxb_ok htlo_ok, hxb_eq]
        have : O.xP + O.xM ≤ xb := O.hx_sum.trans (hw1d_le.trans hx_hi)
        linarith
      exact checkFtildeExclPair_sound hxa hxb hx_lo hx_hi hx_nn hpair_ok
        (fun hok _ hc14_ok hs4_ok => by
          have ho := oriented_asym_le O hwLo hwHi hd0 hd1 (Bmem_qToB dsQ)
            hw_lo hw_hi hD0 hD1 hmRawP hmRawM
            (BUb_mono hle (BUb_of_Bmem (Bmem_qToB tHiQ)))
            (BUb_mono hxm_le (BUb_of_Bmem (Bmem_qToB (qSub xbQ tLoQ)))) hok
          have he_mul := mul_le_mul_of_nonneg_left hw1d_le ho.2.1
          rw [← hx_eq]
          linarith [ho.2.2, hS4_le hc14_ok hs4_ok])
        (fun hok hex => by
          have ho := oriented_asym_le O hwLo hwHi hd0 hd1 (Bmem_qToB dsQ)
            hw_lo hw_hi hD0 hD1 hmRawP hmRawM
            (BUb_mono hle (BUb_of_Bmem (Bmem_qToB tHiQ)))
            (BUb_mono hxm_le (BUb_of_Bmem (Bmem_qToB (qSub xbQ tLoQ)))) hok
          exact absurd (ho.1.symm.trans hex) Bool.false_ne_true)
    · exact ih hthi_ok hgt.le (Or.inr hgt) hnxt

private lemma evalMbigSlicesPoly5_mono {wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B : B}
    {xaQ xbQ dwMaxQ mQ gLocQ : QPair}
    (slices : List (QPair × SideCert × SideCert × QPair)) :
    ∀ (tLoQ : QPair) (acc : B),
      (evalMbigSlicesPoly5 wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B
        xaQ xbQ dwMaxQ mQ gLocQ tLoQ acc slices).2 = true →
      acc.ok = true →
      (evalMbigSlicesPoly5 wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B
        xaQ xbQ dwMaxQ mQ gLocQ tLoQ acc slices).1.ok = true ∧
      acc.ubOf ≤ (evalMbigSlicesPoly5 wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B
        xaQ xbQ dwMaxQ mQ gLocQ tLoQ acc slices).1.ubOf := by
  induction slices with
  | nil =>
    intro tLoQ acc _ ha
    exact ⟨ha, le_rfl⟩
  | cons sl rest ih =>
    intro tLoQ acc hok ha
    rcases sl with ⟨tHiQ, pCert, mCert, dsQ⟩
    unfold evalMbigSlicesPoly5 at hok ⊢
    cases hokC : band (band (qLe tLoQ tHiQ) (qLe tHiQ xbQ)) _
    · rw [bsel_f hokC] at hok; cases hok
    · rw [bsel_t hokC] at hok ⊢
      have hu_ok := (band_eq_true_iff.mp hokC).2
      have hmax_ok : (maxUb acc _).ok = true := maxUb_ok_of' ha hu_ok
      have hr := ih tHiQ _ hok hmax_ok
      exact ⟨hr.1, (maxUb_ge_left' hmax_ok).trans hr.2⟩

private lemma evalMbigSlicesPoly5_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B : B}
    {xaQ xbQ dwMaxQ mQ gLocQ : QPair}
    {wLo wHi d0 d1 dw x s4c : ℝ} (O : OrientedFtilde ι bHiB.ubOf)
    (hwLo : Bmem wLoB wLo) (hwHi : Bmem wHiB wHi)
    (hd0 : Bmem d0B d0) (hd1 : Bmem d1B d1)
    (hxa_ok : qOk xaQ = true) (hxb_ok : qOk xbQ = true) (hdw_ok : qOk dwMaxQ = true)
    (hxa_nn : 0 ≤ ratReal xaQ)
    (hx_eq : x = O.w1d + dw) (hw_eq : O.w - wLo = x - ratReal xaQ)
    (hw_lo : wLo ≤ O.w) (hw_hi : O.w ≤ wHi)
    (hD0 : d0 ≤ O.Δ) (hD1 : O.Δ ≤ d1)
    (hx_lo : ratReal xaQ ≤ x) (hx_hi : x ≤ ratReal xbQ)
    (hdw0 : 0 ≤ dw) (hdw_hi : dw ≤ min (ratReal dwMaxQ) x)
    (hw1d_nn : 0 ≤ O.w1d)
    (hmRawP : ∀ o, BUb mRawHiB |O.cP o|) (hmRawM : ∀ o, BUb mRawHiB |O.cM o|)
    (hS4_le : twoBHi4B.ok = true → c14B.ok = true →
      pow_sum O.cP 4 + pow_sum O.cM 4 ≤
        twoBHi4B.ubOf + 2 * s4c + c14B.ubOf * O.w1d)
    (hxp_le : O.xP ≤ ratReal xbQ)
    (slices : List (QPair × SideCert × SideCert × QPair)) :
    ∀ {tLoQ : QPair} (acc : B), qOk tLoQ = true → acc.ok = true →
      ratReal tLoQ ≤ O.xP → slices ≠ [] ∨ ratReal tLoQ < O.xP →
      let res := evalMbigSlicesPoly5 wLoB wHiB bHiB mRawHiB twoBHi4B c14B d0B d1B
        xaQ xbQ dwMaxQ mQ gLocQ tLoQ acc slices
      res.2 = true → res.1.ok = true ∧
        ratReal mQ * O.w1d - 2 * s4c + ratReal gLocQ * dw ≤ res.1.ubOf := by
  induction slices with
  | nil =>
    intro tLoQ acc _ _ htl hne res hok
    exfalso
    unfold res evalMbigSlicesPoly5 at hok
    have hle : ratReal xbQ ≤ ratReal tLoQ := (qLe_sound hok).2.2
    rcases hne with hn | hlt
    · exact (hn rfl).elim
    · linarith
  | cons sl rest ih =>
    intro tLoQ acc htlo_ok ha_ok htl _ res hok
    rcases sl with ⟨tHiQ, pCert, mCert, dsQ⟩
    unfold res evalMbigSlicesPoly5 at hok ⊢
    cases hokC : band (band (qLe tLoQ tHiQ) (qLe tHiQ xbQ)) _
    · rw [bsel_f hokC] at hok; cases hok
    · rw [bsel_t hokC] at hok ⊢
      obtain ⟨hord, hu_ok⟩ := band_eq_true_iff.mp hokC
      obtain ⟨h1, _⟩ := band_eq_true_iff.mp hord
      have ⟨_, hthi_ok, _⟩ := qLe_sound h1
      have hmax_ok : (maxUb acc _).ok = true := maxUb_ok_of' ha_ok hu_ok
      rcases le_or_gt O.xP (ratReal tHiQ) with hle | hgt
      · have hxm_le : O.xM ≤ ratReal (qSub xbQ tLoQ) := by
          rw [ratReal_sub hxb_ok htlo_ok]
          have : O.xP + O.xM ≤ ratReal xbQ := O.hx_sum.trans (by linarith)
          linarith
        have hu_le := evalFtildePoly5Ub_sound (s4c := s4c) hxa_ok hxb_ok hdw_ok hxa_nn hx_eq hx_lo hx_hi
          hdw0 hdw_hi hw1d_nn (fun hpo h2_ok hc_ok => by
            have ho := oriented_asym_le O hwLo hwHi hd0 hd1 (Bmem_qToB dsQ)
              hw_lo hw_hi hD0 hD1 hmRawP hmRawM
              (BUb_mono hle (BUb_of_Bmem (Bmem_qToB tHiQ)))
              (BUb_mono hxm_le (BUb_of_Bmem (Bmem_qToB (qSub xbQ tLoQ)))) hpo
            rw [← hw_eq]; linarith [ho.2.2, hS4_le h2_ok hc_ok]) hu_ok
        have hmon := evalMbigSlicesPoly5_mono rest tHiQ _ hok hmax_ok
        exact ⟨hmon.1, hu_le.trans ((maxUb_ge_right' hmax_ok).trans hmon.2)⟩
      · exact ih _ hthi_ok hmax_ok hgt.le (Or.inr hgt) hok

/-- Soundness of ONE `FtildeDeltaWitness` for `x̃`-panel **exclusion**. -/
private theorem checkFtildeDeltaExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bHiQ xaQ xbQ d0Q d1Q : QPair}
    {bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB : B}
    {wLo wHi x : ℝ} (_hBlo_b : Bmem bHiB (ratReal bHiQ))
    (_hBhi : S.β ≤ ratReal bHiQ) (hbHi_ub : S.β ≤ bHiB.ubOf)
    (hwLo : Bmem wLoB wLo) (hwHi : Bmem wHiB wHi)
    (hxa : Bmem xaB (ratReal xaQ)) (hxb : Bmem xbB (ratReal xbQ))
    (hxb_ok : qOk xbQ = true)
    (hS_w : wLo = (S.β ^ 2 + S.v + S.W1d) - (x - ratReal xaQ))
    (hx_lo : ratReal xaQ ≤ x) (hx_hi : x ≤ ratReal xbQ) (hx_nn : 0 ≤ x)
    (hw1d_le : S.W1d ≤ x)
    (hw_lo : wLo ≤ S.β ^ 2 + S.v + S.W1d) (hw_hi : S.β ^ 2 + S.v + S.W1d ≤ wHi)
    (hD0 : ratReal d0Q ≤ |S.Delta|) (hD1 : |S.Delta| ≤ ratReal d1Q)
    (hmRaw : ∀ o : Option ι,
      BUb mRawHiB |S.coeffPos o| ∧ BUb mRawHiB |S.coeffNeg o|)
    (hS4_base : BUb s4BaseB (2 * bHiB.ubOf ^ 4 + 2 * S.S4c))
    (hc14_le : BUb c14B (14 * bHiB.ubOf ^ 2))
    (wit : FtildeDeltaWitness)
    (hchk : checkFtildeDeltaExcl bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB xbQ d0Q d1Q wit = true) :
    False := by
  unfold checkFtildeDeltaExcl at hchk
  cases hord : band (qNonneg d0Q) (qLe d0Q d1Q)
  · rw [bsel_f hord] at hchk; cases hchk
  · rw [bsel_t hord] at hchk
    obtain ⟨O, hOw, hOΔ, hOw1d, hOS4, hcP_or, hcM_or⟩ := orientFtilde S hbHi_ub
    have hx_eq : O.w - wLo = x - ratReal xaQ := by rw [hOw]; linarith
    have hw_lo' : wLo ≤ O.w := by rw [hOw]; exact hw_lo
    have hw_hi' : O.w ≤ wHi := by rw [hOw]; exact hw_hi
    have hD0' : ratReal d0Q ≤ O.Δ := by rw [hOΔ]; exact hD0
    have hD1' : O.Δ ≤ ratReal d1Q := by rw [hOΔ]; exact hD1
    have hw1d_nn : 0 ≤ O.w1d := by rw [hOw1d]; exact w1d_nonneg S
    have hw1d_le' : O.w1d ≤ x := by rw [hOw1d]; exact hw1d_le
    have hS4_le : c14B.ok = true → s4BaseB.ok = true →
        pow_sum O.cP 4 + pow_sum O.cM 4 ≤ s4BaseB.ubOf + c14B.ubOf * x := fun hc14_ok hs4_ok => by
      rw [hOS4]
      have h1 := S4_Ftilde_upper S hbHi_ub
      have h14 := hc14_le hc14_ok
      have hs4 := hS4_base hs4_ok
      have h2 : 14 * bHiB.ubOf ^ 2 * S.W1d ≤ c14B.ubOf * x :=
        mul_le_mul h14 hw1d_le (w1d_nonneg S) ((by positivity : 0 ≤ 14 * bHiB.ubOf ^ 2).trans h14)
      linarith
    have hmRawP : ∀ o, BUb mRawHiB |O.cP o| := fun o => by
      rcases hcP_or o with h | h <;> rw [h]
      · exact (hmRaw o).1
      · exact (hmRaw o).2
    have hmRawM : ∀ o, BUb mRawHiB |O.cM o| := fun o => by
      rcases hcM_or o with h | h <;> rw [h]
      · exact (hmRaw o).1
      · exact (hmRaw o).2
    have hxp_xb : O.xP ≤ ratReal xbQ := by linarith [O.hxM_nn, O.hx_sum]
    have hxm_xb : O.xM ≤ ratReal xbQ := by linarith [O.hxP_nn, O.hx_sum]
    cases wit with
    | overOne =>
      dsimp only at hchk
      have hgt := B.lt_sound hchk Bmem_one (Bmem_add hwLo (Bmem_qToB d0Q))
      linarith [O.hwP_le1]
    | symPair side =>
      dsimp only at hchk
      set s := evalSideBound (B.sub wLoB (qToB d1Q)) (B.add wHiB (qToB d1Q)) bHiB mRawHiB xbB side
      cases hsok : s.ok
      · have hpair_f : (bsel s.ok (combineSymPair wLoB (qToB d0Q) (qToB d1Q) s.cAUb s.mUb s.eUb)
            ⟨badB, badB, badB, false, false⟩).ok = false := by rw [bsel_f hsok]
        exact checkFtildeExclPair_sound hxa hxb hx_lo hx_hi hx_nn hchk
          (fun h => absurd (hpair_f.symm.trans h) Bool.false_ne_true)
          (fun h => absurd (hpair_f.symm.trans h) Bool.false_ne_true)
      · exact checkFtildeExclPair_sound hxa hxb hx_lo hx_hi hx_nn hchk
          (fun hok _ hc14_ok hs4_ok => by
            rw [bsel_t hsok] at hok ⊢
            have hP := evalSideBound_sound O.FP O.cP side O.hFP O.hcorrP
              (BLb_mono (by rw [O.hwP]; linarith [O.hΔ_nn]) (BLb_of_Bmem (Bmem_sub hwLo (Bmem_qToB d1Q))))
              (BUb_mono (by rw [O.hwP]; linarith) (BUb_of_Bmem (Bmem_add hwHi (Bmem_qToB d1Q))))
              (by rw [O.hwP]; exact O.hwP_le1) hmRawP (fun o => (O.hcapP o).trans (min_le_left _ _))
              (by rw [← O.hxP_eq]; exact BUb_mono hxp_xb (BUb_of_Bmem hxb)) hsok
            have hM := evalSideBound_sound O.FM O.cM side O.hFM O.hcorrM
              (BLb_mono (by rw [O.hwM]; linarith) (BLb_of_Bmem (Bmem_sub hwLo (Bmem_qToB d1Q))))
              (BUb_mono (by rw [O.hwM]; linarith [O.hΔ_nn]) (BUb_of_Bmem (Bmem_add hwHi (Bmem_qToB d1Q))))
              (by rw [O.hwM]; exact O.hwM_le1) hmRawM (fun o => (O.hcapM o).trans (min_le_left _ _))
              (by rw [← O.hxM_eq]; exact BUb_mono hxm_xb (BUb_of_Bmem hxb)) hsok
            have hsym := combineSymPair_sound hwLo (Bmem_qToB d0Q) (Bmem_qToB d1Q)
              (Bmem_ubOf s.cAUb) (Bmem_ubOf s.mUb) hw_lo'
              (by rwa [abs_of_nonneg O.hΔ_nn]) (by rwa [abs_of_nonneg O.hΔ_nn]) hok
            have hP' := hP.2.2.2.2.2; rw [O.hwP, ← O.hxP_eq] at hP'
            have hM' := hM.2.2.2.2.2; rw [O.hwM, ← O.hxM_eq] at hM'
            have he_eq := combineSymPair_eMax_eq hok
            rw [he_eq, ← hx_eq, add_div] at *
            have hsum_e : s.eUb.ubOf * O.xP + s.eUb.ubOf * O.xM ≤ s.eUb.ubOf * x := by
              have h1 := O.hx_sum.trans hw1d_le'
              have h2 := mul_le_mul_of_nonneg_left h1 hP.2.2.2.2.1
              linarith
            linarith [hsym.2.2.2, hS4_le hc14_ok hs4_ok])
          (fun _ hex => by
            rw [bsel_t hsok] at hex
            exact absurd (combineSymPair_excluded_eq.symm.trans hex) Bool.false_ne_true)
    | asymPair pSide nSide dsQ =>
      dsimp only at hchk
      exact checkFtildeExclPair_sound hxa hxb hx_lo hx_hi hx_nn hchk
        (fun hok _ hc14_ok hs4_ok => by
          have ho := oriented_asym_le O hwLo hwHi (Bmem_qToB d0Q) (Bmem_qToB d1Q) (Bmem_qToB dsQ)
            hw_lo' hw_hi' hD0' hD1' hmRawP hmRawM
            (BUb_mono hxp_xb (BUb_of_Bmem hxb)) (BUb_mono hxm_xb (BUb_of_Bmem hxb)) hok
          have he_mul := mul_le_mul_of_nonneg_left hw1d_le' ho.2.1
          rw [← hx_eq]; linarith [ho.2.2, hS4_le hc14_ok hs4_ok])
        (fun hok hex => by
          have ho := oriented_asym_le O hwLo hwHi (Bmem_qToB d0Q) (Bmem_qToB d1Q) (Bmem_qToB dsQ)
            hw_lo' hw_hi' hD0' hD1' hmRawP hmRawM
            (BUb_mono hxp_xb (BUb_of_Bmem hxb)) (BUb_mono hxm_xb (BUb_of_Bmem hxb)) hok
          exact absurd (ho.1.symm.trans hex) Bool.false_ne_true)
    | rectPair pSide nSide =>
      dsimp only at hchk
      set wpB := B.add wLoB (qToB d0Q)
      set wmB := B.sub wLoB (qToB d1Q)
      set sp := evalSideBound wpB (B.add wHiB (qToB d1Q)) bHiB mRawHiB xbB pSide
      set sm := evalSideBound wmB (B.sub wHiB (qToB d0Q)) bHiB mRawHiB xbB nSide
      cases hsok : band sp.ok sm.ok
      · rw [bsel_f hsok] at hchk; cases hchk
      · rw [bsel_t hsok] at hchk
        obtain ⟨hsp_ok, hsm_ok⟩ := band_eq_true_iff.mp hsok
        have hP := evalSideBound_sound O.FP O.cP pSide O.hFP O.hcorrP
          (BLb_mono (by rw [O.hwP]; linarith) (BLb_of_Bmem (Bmem_add hwLo (Bmem_qToB d0Q))))
          (BUb_mono (by rw [O.hwP]; linarith) (BUb_of_Bmem (Bmem_add hwHi (Bmem_qToB d1Q))))
          (by rw [O.hwP]; exact O.hwP_le1) hmRawP (fun o => (O.hcapP o).trans (min_le_left _ _))
          (by rw [← O.hxP_eq]; exact BUb_mono hxp_xb (BUb_of_Bmem hxb)) hsp_ok
        have hM := evalSideBound_sound O.FM O.cM nSide O.hFM O.hcorrM
          (BLb_mono (by rw [O.hwM]; linarith) (BLb_of_Bmem (Bmem_sub hwLo (Bmem_qToB d1Q))))
          (BUb_mono (by rw [O.hwM]; linarith) (BUb_of_Bmem (Bmem_sub hwHi (Bmem_qToB d0Q))))
          (by rw [O.hwM]; exact O.hwM_le1) hmRawM (fun o => (O.hcapM o).trans (min_le_left _ _))
          (by rw [← O.hxM_eq]; exact BUb_mono hxm_xb (BUb_of_Bmem hxb)) hsm_ok
        have hP' := hP.2.2.2.2.2; rw [O.hwP, ← O.hxP_eq] at hP'
        have hM' := hM.2.2.2.2.2; rw [O.hwM, ← O.hxM_eq] at hM'
        have hpowP_nn : 0 ≤ pow_sum O.cP 4 + sp.eUb.ubOf * O.xP :=
          add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg hP.2.2.2.2.1 O.hxP_nn)
        have hpowM_nn : 0 ≤ pow_sum O.cM 4 + sm.eUb.ubOf * O.xM :=
          add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg hM.2.2.2.2.1 O.hxM_nn)
        refine checkFtildeExclPair_sound hxa hxb hx_lo hx_hi hx_nn hchk
          (fun hok _ hc14_ok hs4_ok => by
            obtain ⟨hokp, hokm⟩ := band_eq_true_iff.mp hok
            have hp1 := evalSingleSideAt_sound (u := O.w + O.Δ) hP.2.2.2.1 (Bmem_add hwLo (Bmem_qToB d0Q))
              (Bmem_ubOf sp.cAUb) (Bmem_ubOf sp.mUb) (by linarith) hpowP_nn (by linarith) hokp
            have hm1 := evalSingleSideAt_sound (u := O.w - O.Δ) hM.2.2.2.1 (Bmem_sub hwLo (Bmem_qToB d1Q))
              (Bmem_ubOf sm.cAUb) (Bmem_ubOf sm.mUb) (by linarith) hpowM_nn (by linarith) hokm
            have hfpp_nn := evalSingleSideAt_slope_nonneg hokp
            have hfpm_nn := evalSingleSideAt_slope_nonneg hokm
            have hl_ok : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).1
                (evalSingleSideAt wmB sm.cAUb sm.mUb).1).lowerBall.ok = true := by
              rw [(B.lowerBall_spec _).1]; exact B_add_ok_of' hp1.1 hm1.1
            have hs_ok : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).2.1
                (evalSingleSideAt wmB sm.cAUb sm.mUb).2.1).lowerBall.ok = true := by
              rw [(B.lowerBall_spec _).1]; exact B_add_ok_of' hp1.2.1 hm1.2.1
            have hl0_le : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).1
                (evalSingleSideAt wmB sm.cAUb sm.mUb).1).lowerBall.lbOf ≤
                (evalSingleSideAt wpB sp.cAUb sp.mUb).1.lbOf +
                (evalSingleSideAt wmB sm.cAUb sm.mUb).1.lbOf :=
              B_lo_le (Bmem_add (Bmem_lbOf _) (Bmem_lbOf _)) hl_ok
            have hsw_le : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).2.1
                (evalSingleSideAt wmB sm.cAUb sm.mUb).2.1).lowerBall.lbOf ≤
                (evalSingleSideAt wpB sp.cAUb sp.mUb).2.1.lbOf +
                (evalSingleSideAt wmB sm.cAUb sm.mUb).2.1.lbOf :=
              B_lo_le (Bmem_add (Bmem_lbOf _) (Bmem_lbOf _)) hs_ok
            have he_ok : (maxUb sp.eUb sm.eUb).ok = true := maxUb_ok_of' hP.2.2.1 hM.2.2.1
            have hp_e := maxUb_ge_left' he_ok
            have hm_e := maxUb_ge_right' he_ok
            have hmax_nn : 0 ≤ (maxUb sp.eUb sm.eUb).ubOf := hP.2.2.2.2.1.trans hp_e
            have hsum_e : sp.eUb.ubOf * O.xP + sm.eUb.ubOf * O.xM ≤
                (maxUb sp.eUb sm.eUb).ubOf * x :=
              (add_le_add (mul_le_mul_of_nonneg_right hp_e O.hxP_nn)
                (mul_le_mul_of_nonneg_right hm_e O.hxM_nn)).trans
                (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (O.hx_sum.trans hw1d_le') hmax_nn)
            rw [← hx_eq]
            exact (rectPair_alg hl0_le hsw_le hw_lo' hD0' hD1' hfpp_nn hfpm_nn hp1.2.2 hm1.2.2 hsum_e).trans
              (hS4_le hc14_ok hs4_ok))
          (fun _ hex => by cases hex)
    | mbigSlices slices =>
      cases slices with
      | nil => cases hchk
      | cons sl rest =>
        exact checkMbigSlicesExcl_sound O hwLo hwHi hxa hxb (Bmem_qToB d0Q) (Bmem_qToB d1Q)
          hx_eq hw_lo' hw_hi' hD0' hD1' hx_lo hx_hi hx_nn hw1d_le' hmRawP hmRawM hS4_le
          hxb_ok rfl hxp_xb (sl :: rest) qOk_zero
          (by rw [ratReal_zero]; exact O.hxP_nn) (Or.inl (List.cons_ne_nil _ _)) hchk

/-- Soundness of ONE `FtildeDeltaWitness` linear upper bound on `m · W1d - 2 S₄(c) + g_loc · dw0`. -/
private theorem checkFtildeDeltaLinUb_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {_bHiQ xaQ xbQ dwMaxQ mQ gLocQ d0Q d1Q : QPair}
    {bHiB wLoB wHiB mRawHiB twoBHi4B c14B xbB d0BaseB uLimB : B}
    {wLo wHi dw x uLim : ℝ}
    (hbHi_ub : S.β ≤ bHiB.ubOf)
    (hwLo : Bmem wLoB wLo) (hwHi : Bmem wHiB wHi) (hxb : Bmem xbB (ratReal xbQ))
    (hxa_ok : qOk xaQ = true) (hxb_ok : qOk xbQ = true) (hdw_ok : qOk dwMaxQ = true)
    (hxa_nn : 0 ≤ ratReal xaQ)
    (hx_eq : x = S.W1d + dw) (hw_eq : S.β ^ 2 + S.v + S.W1d - wLo = x - ratReal xaQ)
    (hx_lo : ratReal xaQ ≤ x) (hx_hi : x ≤ ratReal xbQ)
    (hdw0 : 0 ≤ dw) (hdw_hi : dw ≤ min (ratReal dwMaxQ) x)
    (hw_lo : wLo ≤ S.β ^ 2 + S.v + S.W1d) (hw_hi : S.β ^ 2 + S.v + S.W1d ≤ wHi)
    (hD0 : ratReal d0Q ≤ |S.Delta|) (hD1 : |S.Delta| ≤ ratReal d1Q)
    (hmRaw : ∀ o : Option ι, BUb mRawHiB |S.coeffPos o| ∧ BUb mRawHiB |S.coeffNeg o|)
    (h2b4 : BUb twoBHi4B (2 * bHiB.ubOf ^ 4))
    (hc14 : BUb c14B (14 * bHiB.ubOf ^ 2))
    (hd0_le : d0BaseB.lbOf ≤ 2 * S.S4c)
    (huLim : Bmem uLimB uLim) (wit : FtildeDeltaWitness)
    (hchk : checkFtildeDeltaLinUb bHiB wLoB wHiB mRawHiB twoBHi4B c14B xbB d0BaseB uLimB
        xaQ xbQ dwMaxQ mQ gLocQ d0Q d1Q wit = true) :
    ratReal mQ * S.W1d - 2 * S.S4c + ratReal gLocQ * dw ≤ uLim := by
  unfold checkFtildeDeltaLinUb at hchk
  cases hord : band (qNonneg d0Q) (qLe d0Q d1Q)
  · rw [bsel_f hord] at hchk; cases hchk
  · rw [bsel_t hord] at hchk
    set flatUb := poly5MaxUb xaQ xbQ dwMaxQ (B.sub (B.mul (qToB mQ) (qToB xaQ)) d0BaseB)
      (qToB mQ) (B.sub (qToB gLocQ) (qToB mQ))
    cases hfl : B.le flatUb uLimB
    · rw [bsel_f hfl] at hchk
      obtain ⟨O, hOw, hOΔ, hOw1d, hOS4, hcP_or, hcM_or⟩ := orientFtilde S hbHi_ub
      have hw_eq' : O.w - wLo = x - ratReal xaQ := by rw [hOw]; exact hw_eq
      have hw_lo' : wLo ≤ O.w := by rw [hOw]; exact hw_lo
      have hw_hi' : O.w ≤ wHi := by rw [hOw]; exact hw_hi
      have hD0' : ratReal d0Q ≤ O.Δ := by rw [hOΔ]; exact hD0
      have hD1' : O.Δ ≤ ratReal d1Q := by rw [hOΔ]; exact hD1
      have hS4_le : twoBHi4B.ok = true → c14B.ok = true →
          pow_sum O.cP 4 + pow_sum O.cM 4 ≤
            twoBHi4B.ubOf + 2 * S.S4c + c14B.ubOf * S.W1d := fun h2_ok hc_ok => by
        rw [hOS4]
        have h1 := S4_Ftilde_upper S hbHi_ub
        have h2b := h2b4 h2_ok
        have h14 := hc14 hc_ok
        have h2 : 14 * bHiB.ubOf ^ 2 * S.W1d ≤ c14B.ubOf * S.W1d :=
          mul_le_mul_of_nonneg_right h14 (w1d_nonneg S)
        linarith
      have hmRawP : ∀ o, BUb mRawHiB |O.cP o| := fun o => by
        rcases hcP_or o with h | h <;> rw [h]
        · exact (hmRaw o).1
        · exact (hmRaw o).2
      have hmRawM : ∀ o, BUb mRawHiB |O.cM o| := fun o => by
        rcases hcM_or o with h | h <;> rw [h]
        · exact (hmRaw o).1
        · exact (hmRaw o).2
      have hxp_xb : O.xP ≤ ratReal xbQ := by linarith [O.hxM_nn, O.hx_sum, hOw1d]
      have hxm_xb : O.xM ≤ ratReal xbQ := by linarith [O.hxP_nn, O.hx_sum, hOw1d]
      cases wit with
      | overOne =>
        dsimp only at hchk
        exfalso; have hgt := B.lt_sound hchk Bmem_one (Bmem_add hwLo (Bmem_qToB d0Q))
        linarith [O.hwP_le1]
      | symPair side =>
        dsimp only at hchk
        set s := evalSideBound (B.sub wLoB (qToB d1Q)) (B.add wHiB (qToB d1Q)) bHiB mRawHiB xbB side
        set pBad : PairLinOut := { l0Lb := badB, swLb := badB, eMax := badB, excluded := false, ok := false }
        set pGood : PairLinOut := combineSymPair wLoB (qToB d0Q) (qToB d1Q) s.cAUb s.mUb s.eUb
        cases hsok : s.ok
        · have hb : evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B (bsel s.ok pGood pBad) = badB := by
            rw [bsel_f hsok]; rfl
          change B.le (evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B (bsel s.ok pGood pBad)) uLimB = true at hchk
          rw [hb] at hchk; exact absurd (B_le_ok hchk).1 (by decide)
        · have hP := evalSideBound_sound O.FP O.cP side O.hFP O.hcorrP
            (BLb_mono (by rw [O.hwP]; linarith [O.hΔ_nn]) (BLb_of_Bmem (Bmem_sub hwLo (Bmem_qToB d1Q))))
            (BUb_mono (by rw [O.hwP]; linarith) (BUb_of_Bmem (Bmem_add hwHi (Bmem_qToB d1Q))))
            (by rw [O.hwP]; exact O.hwP_le1) hmRawP (fun o => (O.hcapP o).trans (min_le_left _ _))
            (by rw [← O.hxP_eq]; exact BUb_mono hxp_xb (BUb_of_Bmem hxb)) hsok
          have hM := evalSideBound_sound O.FM O.cM side O.hFM O.hcorrM
            (BLb_mono (by rw [O.hwM]; linarith) (BLb_of_Bmem (Bmem_sub hwLo (Bmem_qToB d1Q))))
            (BUb_mono (by rw [O.hwM]; linarith [O.hΔ_nn]) (BUb_of_Bmem (Bmem_add hwHi (Bmem_qToB d1Q))))
            (by rw [O.hwM]; exact O.hwM_le1) hmRawM (fun o => (O.hcapM o).trans (min_le_left _ _))
            (by rw [← O.hxM_eq]; exact BUb_mono hxm_xb (BUb_of_Bmem hxb)) hsok
          have hchk' : B.le (evalFtildePoly5Ub xaQ xbQ dwMaxQ mQ gLocQ twoBHi4B c14B pGood) uLimB = true := by
            rwa [show bsel s.ok pGood pBad = pGood from bsel_t hsok] at hchk
          refine B_le_ub_lb hchk' (evalFtildePoly5Ub_sound (s4c := S.S4c) hxa_ok hxb_ok hdw_ok hxa_nn hx_eq hx_lo hx_hi
            hdw0 hdw_hi (w1d_nonneg S) (fun hok h2_ok hc_ok => ?_)) (BLb_of_Bmem huLim)
          have hsym := combineSymPair_sound hwLo (Bmem_qToB d0Q) (Bmem_qToB d1Q)
            (Bmem_ubOf s.cAUb) (Bmem_ubOf s.mUb) hw_lo'
            (by rwa [abs_of_nonneg O.hΔ_nn]) (by rwa [abs_of_nonneg O.hΔ_nn]) hok
          have hP' := hP.2.2.2.2.2; rw [O.hwP, ← O.hxP_eq] at hP'
          have hM' := hM.2.2.2.2.2; rw [O.hwM, ← O.hxM_eq] at hM'
          have he_eq : pGood.eMax = s.eUb := combineSymPair_eMax_eq hok
          rw [he_eq, ← hw_eq']
          have hsum_e : s.eUb.ubOf * O.xP + s.eUb.ubOf * O.xM ≤ s.eUb.ubOf * S.W1d := by
            have := mul_le_mul_of_nonneg_left (hOw1d ▸ O.hx_sum) hP.2.2.2.2.1; linarith
          rw [add_div] at hsym
          linarith [hsym.2.2.2, hS4_le h2_ok hc_ok]
      | asymPair pSide nSide dsQ =>
        dsimp only at hchk
        refine B_le_ub_lb hchk (evalFtildePoly5Ub_sound (s4c := S.S4c) hxa_ok hxb_ok hdw_ok hxa_nn hx_eq hx_lo hx_hi
          hdw0 hdw_hi (w1d_nonneg S) (fun hok h2_ok hc_ok => ?_)) (BLb_of_Bmem huLim)
        have ho := oriented_asym_le O hwLo hwHi (Bmem_qToB d0Q) (Bmem_qToB d1Q) (Bmem_qToB dsQ)
          hw_lo' hw_hi' hD0' hD1' hmRawP hmRawM
          (BUb_mono hxp_xb (BUb_of_Bmem hxb)) (BUb_mono hxm_xb (BUb_of_Bmem hxb)) hok
        rw [← hw_eq', hOw1d] at *
        linarith [ho.2.2, hS4_le h2_ok hc_ok]
      | rectPair pSide nSide =>
        dsimp only at hchk
        set wpB := B.add wLoB (qToB d0Q)
        set wmB := B.sub wLoB (qToB d1Q)
        set sp := evalSideBound wpB (B.add wHiB (qToB d1Q)) bHiB mRawHiB xbB pSide
        set sm := evalSideBound wmB (B.sub wHiB (qToB d0Q)) bHiB mRawHiB xbB nSide
        cases hsok : band sp.ok sm.ok
        · rw [bsel_f hsok] at hchk; cases hchk
        · rw [bsel_t hsok] at hchk
          obtain ⟨hsp_ok, hsm_ok⟩ := band_eq_true_iff.mp hsok
          have hP := evalSideBound_sound O.FP O.cP pSide O.hFP O.hcorrP
            (BLb_mono (by rw [O.hwP]; linarith) (BLb_of_Bmem (Bmem_add hwLo (Bmem_qToB d0Q))))
            (BUb_mono (by rw [O.hwP]; linarith) (BUb_of_Bmem (Bmem_add hwHi (Bmem_qToB d1Q))))
            (by rw [O.hwP]; exact O.hwP_le1) hmRawP (fun o => (O.hcapP o).trans (min_le_left _ _))
            (by rw [← O.hxP_eq]; exact BUb_mono hxp_xb (BUb_of_Bmem hxb)) hsp_ok
          have hM := evalSideBound_sound O.FM O.cM nSide O.hFM O.hcorrM
            (BLb_mono (by rw [O.hwM]; linarith) (BLb_of_Bmem (Bmem_sub hwLo (Bmem_qToB d1Q))))
            (BUb_mono (by rw [O.hwM]; linarith) (BUb_of_Bmem (Bmem_sub hwHi (Bmem_qToB d0Q))))
            (by rw [O.hwM]; exact O.hwM_le1) hmRawM (fun o => (O.hcapM o).trans (min_le_left _ _))
            (by rw [← O.hxM_eq]; exact BUb_mono hxm_xb (BUb_of_Bmem hxb)) hsm_ok
          have hP' := hP.2.2.2.2.2; rw [O.hwP, ← O.hxP_eq] at hP'
          have hM' := hM.2.2.2.2.2; rw [O.hwM, ← O.hxM_eq] at hM'
          have hpowP_nn : 0 ≤ pow_sum O.cP 4 + sp.eUb.ubOf * O.xP :=
            add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg hP.2.2.2.2.1 O.hxP_nn)
          have hpowM_nn : 0 ≤ pow_sum O.cM 4 + sm.eUb.ubOf * O.xM :=
            add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg hM.2.2.2.2.1 O.hxM_nn)
          refine B_le_ub_lb hchk (evalFtildePoly5Ub_sound (s4c := S.S4c) hxa_ok hxb_ok hdw_ok hxa_nn hx_eq hx_lo hx_hi
            hdw0 hdw_hi (w1d_nonneg S) (fun hok h2_ok hc_ok => ?_)) (BLb_of_Bmem huLim)
          obtain ⟨hokp, hokm⟩ := band_eq_true_iff.mp hok
          have hp1 := evalSingleSideAt_sound (u := O.w + O.Δ) hP.2.2.2.1 (Bmem_add hwLo (Bmem_qToB d0Q))
            (Bmem_ubOf sp.cAUb) (Bmem_ubOf sp.mUb) (by linarith) hpowP_nn (by linarith) hokp
          have hm1 := evalSingleSideAt_sound (u := O.w - O.Δ) hM.2.2.2.1 (Bmem_sub hwLo (Bmem_qToB d1Q))
            (Bmem_ubOf sm.cAUb) (Bmem_ubOf sm.mUb) (by linarith) hpowM_nn (by linarith) hokm
          have hfpp_nn := evalSingleSideAt_slope_nonneg hokp
          have hfpm_nn := evalSingleSideAt_slope_nonneg hokm
          have hl_ok : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).1
              (evalSingleSideAt wmB sm.cAUb sm.mUb).1).lowerBall.ok = true := by
            rw [(B.lowerBall_spec _).1]; exact B_add_ok_of' hp1.1 hm1.1
          have hs_ok : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).2.1
              (evalSingleSideAt wmB sm.cAUb sm.mUb).2.1).lowerBall.ok = true := by
            rw [(B.lowerBall_spec _).1]; exact B_add_ok_of' hp1.2.1 hm1.2.1
          have hl0_le : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).1
              (evalSingleSideAt wmB sm.cAUb sm.mUb).1).lowerBall.lbOf ≤
              (evalSingleSideAt wpB sp.cAUb sp.mUb).1.lbOf +
              (evalSingleSideAt wmB sm.cAUb sm.mUb).1.lbOf :=
            B_lo_le (Bmem_add (Bmem_lbOf _) (Bmem_lbOf _)) hl_ok
          have hsw_le : (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).2.1
              (evalSingleSideAt wmB sm.cAUb sm.mUb).2.1).lowerBall.lbOf ≤
              (evalSingleSideAt wpB sp.cAUb sp.mUb).2.1.lbOf +
              (evalSingleSideAt wmB sm.cAUb sm.mUb).2.1.lbOf :=
            B_lo_le (Bmem_add (Bmem_lbOf _) (Bmem_lbOf _)) hs_ok
          have he_ok : (maxUb sp.eUb sm.eUb).ok = true := maxUb_ok_of' hP.2.2.1 hM.2.2.1
          have hp_e := maxUb_ge_left' he_ok
          have hm_e := maxUb_ge_right' he_ok
          have hmax_nn : 0 ≤ (maxUb sp.eUb sm.eUb).ubOf := hP.2.2.2.2.1.trans hp_e
          have hsum_e : sp.eUb.ubOf * O.xP + sm.eUb.ubOf * O.xM ≤ (maxUb sp.eUb sm.eUb).ubOf * S.W1d :=
            (add_le_add (mul_le_mul_of_nonneg_right hp_e O.hxP_nn)
              (mul_le_mul_of_nonneg_right hm_e O.hxM_nn)).trans
              (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hOw1d ▸ O.hx_sum) hmax_nn)
          have hcore := rectPair_alg hl0_le hsw_le hw_lo' hD0' hD1' hfpp_nn hfpm_nn hp1.2.2 hm1.2.2 hsum_e
          have hs4 := hS4_le h2_ok hc_ok
          have hstep : _ := hcore.trans hs4
          rw [← hw_eq']
          change (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).1 (evalSingleSideAt wmB sm.cAUb sm.mUb).1).lowerBall.lbOf -
            twoBHi4B.ubOf + (B.add (evalSingleSideAt wpB sp.cAUb sp.mUb).2.1 (evalSingleSideAt wmB sm.cAUb sm.mUb).2.1).lowerBall.lbOf *
              (O.w - wLo) - (c14B.ubOf + (maxUb sp.eUb sm.eUb).ubOf) * S.W1d ≤ 2 * S.S4c
          linarith [hstep]
      | mbigSlices slices =>
        cases slices with
        | nil => cases hchk
        | cons sl rest =>
          obtain ⟨hokS, hleU⟩ := band_eq_true_iff.mp hchk
          have hacc_ok : (B.ofInt (-1000)).ok = true := by decide
          have hs_res := evalMbigSlicesPoly5_sound O hwLo hwHi (Bmem_qToB d0Q) (Bmem_qToB d1Q)
            hxa_ok hxb_ok hdw_ok hxa_nn (hOw1d ▸ hx_eq) hw_eq' hw_lo' hw_hi' hD0' hD1'
            hx_lo hx_hi hdw0 hdw_hi (hOw1d ▸ w1d_nonneg S) hmRawP hmRawM
            (hOw1d ▸ hS4_le) hxp_xb (sl :: rest) (B.ofInt (-1000)) qOk_zero hacc_ok
            (by rw [ratReal_zero]; exact O.hxP_nn) (Or.inl (List.cons_ne_nil _ _)) hokS
          have hbd := hs_res.2; rw [hOw1d] at hbd
          exact hbd.trans (B.le_sound hleU (Bmem_ubOf _) huLim)
    · -- Trivial flat `d0BaseB` branch!
      have hpoly := BUb_poly5MaxUb hxa_ok hxb_ok hdw_ok hxa_nn
        (BUb_of_Bmem (Bmem_sub (Bmem_mul (Bmem_qToB mQ) (Bmem_qToB xaQ)) (Bmem_lbOf d0BaseB)))
        (BUb_of_Bmem (Bmem_qToB mQ))
        (BUb_of_Bmem (Bmem_sub (Bmem_qToB gLocQ) (Bmem_qToB mQ)))
        hx_lo hx_hi hdw0 hdw_hi
      have hlin : ratReal mQ * S.W1d - 2 * S.S4c + ratReal gLocQ * dw ≤
          (ratReal mQ * ratReal xaQ - d0BaseB.lbOf) +
            ratReal mQ * (x - ratReal xaQ) + (ratReal gLocQ - ratReal mQ) * dw := by
        have hw : S.W1d = x - dw := by linarith
        rw [hw]; linarith
      exact hlin.trans (B_le_ub_lb hfl hpoly (BLb_of_Bmem huLim))

private lemma checkFtildeDeltaCoverExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bHiQ xaQ xbQ : QPair}
    {bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB dMaxB : B}
    {wLo wHi x : ℝ}
    (hbHi_m : Bmem bHiB (ratReal bHiQ)) (hBhi : S.β ≤ ratReal bHiQ) (hbHi_ub : S.β ≤ bHiB.ubOf)
    (hwLo : Bmem wLoB wLo) (hwHi : Bmem wHiB wHi)
    (hxa : Bmem xaB (ratReal xaQ)) (hxb : Bmem xbB (ratReal xbQ)) (hxb_ok : qOk xbQ = true)
    (hS_w : wLo = (S.β ^ 2 + S.v + S.W1d) - (x - ratReal xaQ))
    (hx_lo : ratReal xaQ ≤ x) (hx_hi : x ≤ ratReal xbQ) (hx_nn : 0 ≤ x)
    (hw1d_le : S.W1d ≤ x)
    (hw_lo : wLo ≤ S.β ^ 2 + S.v + S.W1d) (hw_hi : S.β ^ 2 + S.v + S.W1d ≤ wHi)
    (hmRaw : ∀ o : Option ι, BUb mRawHiB |S.coeffPos o| ∧ BUb mRawHiB |S.coeffNeg o|)
    (hS4_base : BUb s4BaseB (2 * bHiB.ubOf ^ 4 + 2 * S.S4c))
    (hc14_le : BUb c14B (14 * bHiB.ubOf ^ 2))
    (hdMax : BUb dMaxB |S.Delta|)
    (dPanels : List FtildeDeltaPanel) :
    ∀ {dPrevQ : QPair}, ratReal dPrevQ ≤ |S.Delta| → dPanels ≠ [] ∨ ratReal dPrevQ < |S.Delta| →
      checkFtildeDeltaCoverExcl bHiB wLoB wHiB mRawHiB xaB xbB c14B s4BaseB dMaxB xbQ dPrevQ dPanels = true →
      False := by
  induction dPanels with
  | nil =>
    intro dPrevQ _ hne hchk
    unfold checkFtildeDeltaCoverExcl at hchk
    rcases hne with hn | hlt
    · exact hn rfl
    · have := B_le_ub_lb hchk hdMax (BLb_of_Bmem (Bmem_qToB dPrevQ)); linarith
  | cons p rest ih =>
    intro dPrevQ hlo _ hchk
    unfold checkFtildeDeltaCoverExcl at hchk
    obtain ⟨hcur, hnxt⟩ := band_eq_true_iff.mp hchk
    rcases le_or_gt |S.Delta| (ratReal p.dHi) with hle | hgt
    · exact checkFtildeDeltaExcl_sound S hbHi_m hBhi hbHi_ub hwLo hwHi hxa hxb hxb_ok
        hS_w hx_lo hx_hi hx_nn hw1d_le hw_lo hw_hi hlo hle hmRaw hS4_base hc14_le p.wit hcur
    · exact ih hgt.le (Or.inr hgt) hnxt

theorem checkXtildePanelExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ xaQ xbQ : QPair}
    (_hb_ok : qOk bLoQ = true) (hbh_ok : qOk bHiQ = true)
    (_hv_ok : qOk vLoQ = true) (hvh_ok : qOk vHiQ = true)
    (hb_nn : 0 ≤ ratReal bLoQ) (hv_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hx_lo : ratReal xaQ ≤ S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)))
    (hx_hi : S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal xbQ)
    {dPanels : List FtildeDeltaPanel}
    (hchk : checkXtildePanelExcl bLoQ bHiQ vLoQ vHiQ xaQ xbQ dPanels = true) :
    False := by
  unfold checkXtildePanelExcl at hchk
  cases hord : band (qNonneg xaQ) (qLe xaQ xbQ)
  · rw [bsel_f hord] at hchk; cases hchk
  · rw [bsel_t hord] at hchk
    obtain ⟨hxa_nn_b, hle_b⟩ := band_eq_true_iff.mp hord
    have ⟨_, hxa_nn⟩ := qNonneg_sound hxa_nn_b
    have ⟨_, hxb_ok, _⟩ := qLe_sound hle_b
    set w0 := ratReal bLoQ ^ 2 + ratReal vLoQ
    set x := S.W1d + ((S.β ^ 2 + S.v) - w0)
    have hdw_nn : 0 ≤ (S.β ^ 2 + S.v) - w0 := by
      have : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hb_nn hBlo 2
      linarith
    have hx_nn : 0 ≤ x := hxa_nn.trans hx_lo
    have hxb_nn : 0 ≤ ratReal xbQ := hx_nn.trans hx_hi
    have hw1d_le_x : S.W1d ≤ x := by dsimp [x]; linarith
    have hwLo_m : Bmem (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xaQ)) (w0 + ratReal xaQ) :=
      Bmem_add (Bmem_add (Bmem_sq (Bmem_qToB bLoQ)) (Bmem_qToB vLoQ)) (Bmem_qToB xaQ)
    have hwHi_m : Bmem (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xbQ)) (w0 + ratReal xbQ) :=
      Bmem_add (Bmem_add (Bmem_sq (Bmem_qToB bLoQ)) (Bmem_qToB vLoQ)) (Bmem_qToB xbQ)
    have hbudget := S.abs_Delta_le_budget
    have hSw_le1 : S.β ^ 2 + S.v + S.W1d ≤ 1 := by linarith [abs_nonneg S.Delta]
    cases hw1 : B.lt B.one (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xaQ))
    · rw [bsel_f hw1] at hchk
      set dMaxB := dMaxFtildeUb (qToB vHiQ) (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xaQ)) (qToB xbQ)
      have hdMax : BUb dMaxB |S.Delta| := by
        unfold dMaxB dMaxFtildeUb
        have h1 : |S.Delta| ≤ 2 * Real.sqrt (ratReal vHiQ * ratReal xbQ) :=
          S.abs_Delta_le_two_sqrt.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul hVhi (hw1d_le_x.trans hx_hi) (w1d_nonneg S) (hv_nn.trans (hVlo.trans hVhi))))
            zero_le_two)
        have h2 : |S.Delta| ≤ 1 - (w0 + ratReal xaQ) := by linarith [hbudget]
        exact BUb_bestUb
          (BUb_mono h1 (BUb_of_Bmem (Bmem_double (Bmem_sqrtNN
            (Bmem_mul (Bmem_qToB vHiQ) (Bmem_qToB xbQ))))))
          (BUb_mono h2 (BUb_of_Bmem (Bmem_sub Bmem_one hwLo_m)))
      cases hneg : B.negPred dMaxB
      · rw [bsel_f hneg] at hchk
        cases dPanels with
        | nil => cases hchk
        | cons dp rest =>
          have hbHi_m : Bmem (qToB bHiQ) (ratReal bHiQ) := Bmem_qToB bHiQ
          have hbHi_ok' : (qToB bHiQ).ok = true := (qToB_ok_iff bHiQ).mpr hbh_ok
          have hbHi_le_ub : ratReal bHiQ ≤ (qToB bHiQ).ubOf := ((Bin_iff_Icc _ _).mp (hbHi_m hbHi_ok')).2
          have hbHi_ub : S.β ≤ (qToB bHiQ).ubOf := hBhi.trans hbHi_le_ub
          have hvHi_ok' : (qToB vHiQ).ok = true := (qToB_ok_iff vHiQ).mpr hvh_ok
          have hvHi_le_ub : S.v ≤ (qToB vHiQ).ubOf :=
            hVhi.trans ((Bin_iff_Icc _ _).mp (Bmem_qToB vHiQ hvHi_ok')).2
          set bHiB := qToB bHiQ
          set bHi2 := B.sq bHiB
          have hS4_bd : BUb (B.scalePow2 (B.add (B.sq bHi2) (B.mul bHi2 (qToB vHiQ))) 1).upperBall
              (2 * bHiB.ubOf ^ 4 + 2 * S.S4c) := by
            have h1 := S4c_le_sq_mul_v S hbHi_ub
            have h2 : 2 * bHiB.ubOf ^ 4 + 2 * S.S4c ≤
                2 * (bHiB.ubOf ^ 4 + bHiB.ubOf ^ 2 * (qToB vHiQ).ubOf) := by
              have := mul_le_mul_of_nonneg_left hvHi_le_ub (sq_nonneg bHiB.ubOf)
              linarith
            have h3 := Bmem_double (Bmem_add
              (by have h := Bmem_sq (Bmem_sq (Bmem_ubOf bHiB)); rwa [show (bHiB.ubOf ^ 2) ^ 2 = bHiB.ubOf ^ 4 by ring] at h)
              (Bmem_mul (Bmem_sq (Bmem_ubOf bHiB)) (Bmem_ubOf (qToB vHiQ))))
            exact BUb_upperBall (BUb_mono h2 (BUb_of_Bmem h3))
          have hc14_bd : BUb (B.mul (B.ofInt 14) bHi2).upperBall (14 * bHiB.ubOf ^ 2) :=
            BUb_upperBall (BUb_of_Bmem (by
              have hm := Bmem_mul (Bmem_natCast 14) (Bmem_sq (Bmem_ubOf bHiB))
              simpa using hm))
          have hmRaw_caps : ∀ o : Option ι,
              BUb (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg (qToB xbQ)))).upperBall |S.coeffPos o| ∧
              BUb (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg (qToB xbQ)))).upperBall |S.coeffNeg o| := by
            have hcap := coeff_abs_cap S hbHi_ub
            have hrt : Real.sqrt S.W1d ≤ Real.sqrt (ratReal xbQ) := Real.sqrt_le_sqrt (hw1d_le_x.trans hx_hi)
            have hm_b : Bmem (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg (qToB xbQ))))
                (min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt (ratReal xbQ))) :=
              Bmem_min (Bmem_double (Bmem_ubOf bHiB))
                (Bmem_add (Bmem_ubOf bHiB) (Bmem_sqrtNN (Bmem_qToB xbQ)))
            intro o
            exact ⟨BUb_mono ((hcap.1 o).trans (min_le_min_left _ (by linarith))) (BUb_upperBall (BUb_of_Bmem hm_b)),
              BUb_mono ((hcap.2 o).trans (min_le_min_left _ (by linarith))) (BUb_upperBall (BUb_of_Bmem hm_b))⟩
          exact checkFtildeDeltaCoverExcl_sound S hbHi_m hBhi hbHi_ub hwLo_m hwHi_m
            (Bmem_qToB xaQ) (Bmem_qToB xbQ) hxb_ok (by dsimp [x]; ring)
            hx_lo hx_hi hx_nn hw1d_le_x (by dsimp [x] at hx_lo; linarith) (by dsimp [x] at hx_hi; linarith)
            hmRaw_caps hS4_bd hc14_bd hdMax (dp :: rest)
            (by rw [ratReal_zero]; exact abs_nonneg _) (Or.inl (List.cons_ne_nil _ _)) hchk
      · have hlt := (B_negPred_ok hneg).2
        have hok := (B_negPred_ok hneg).1
        linarith [hdMax hok, abs_nonneg S.Delta]
    · have hgt := B.lt_sound hw1 Bmem_one hwLo_m
      dsimp [x] at hx_lo; linarith

theorem checkXtildeExclLoop_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ xEndQ : QPair}
    (hb_ok : qOk bLoQ = true) (hbh_ok : qOk bHiQ = true)
    (hv_ok : qOk vLoQ = true) (hvh_ok : qOk vHiQ = true)
    (hb_nn : 0 ≤ ratReal bLoQ) (hv_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hx_end : S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal xEndQ)
    (panels : List XtildeExclPanel) :
    ∀ {xPrevQ : QPair},
      ratReal xPrevQ ≤ S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) →
      panels ≠ [] ∨ ratReal xPrevQ < S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) →
      checkXtildeExclLoop bLoQ bHiQ vLoQ vHiQ xPrevQ xEndQ panels = true →
      False := by
  induction panels with
  | nil =>
    intro xPrevQ _ hne hchk
    unfold checkXtildeExclLoop at hchk
    have hle := (qLe_sound hchk).2.2
    rcases hne with hn | hlt
    · exact hn rfl
    · linarith
  | cons p rest ih =>
    intro xPrevQ hlo _ hchk
    unfold checkXtildeExclLoop at hchk
    obtain ⟨hcur, hnxt⟩ := band_eq_true_iff.mp hchk
    obtain ⟨_, hpan⟩ := band_eq_true_iff.mp hcur
    rcases le_or_gt (S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ))) (ratReal p.xHi) with hle | hgt
    · exact checkXtildePanelExcl_sound S hb_ok hbh_ok hv_ok hvh_ok hb_nn hv_nn
        hBlo hBhi hVlo hVhi hlo hle hpan
    · exact ih hgt.le (Or.inr hgt) hnxt

theorem checkXtildeLinLoop_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ mQ gLocQ xEndQ : QPair}
    {d0BaseB uLimB : B} {uLim : ℝ}
    (hb_ok : qOk bLoQ = true) (hbh_ok : qOk bHiQ = true)
    (hv_ok : qOk vLoQ = true) (hvh_ok : qOk vHiQ = true)
    (hb_nn : 0 ≤ ratReal bLoQ) (hv_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hd0_le : d0BaseB.lbOf ≤ 2 * S.S4c) (huLim : Bmem uLimB uLim)
    (hx_end : S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal xEndQ)
    (panels : List XtildeLinPanel) :
    ∀ {xPrevQ : QPair}, qOk xPrevQ = true → 0 ≤ ratReal xPrevQ →
      ratReal xPrevQ ≤ S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) →
      panels ≠ [] ∨ ratReal xPrevQ < S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) →
      checkXtildeLinLoop bLoQ bHiQ vLoQ vHiQ mQ gLocQ d0BaseB uLimB xPrevQ xEndQ panels = true →
      ratReal mQ * S.W1d - 2 * S.S4c +
        ratReal gLocQ * ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ uLim := by
  induction panels with
  | nil =>
    intro xPrevQ _ _ _ hne hchk
    exfalso; unfold checkXtildeLinLoop at hchk
    have hle := (qLe_sound hchk).2.2
    rcases hne with hn | hlt
    · exact hn rfl
    · linarith
  | cons p rest ih =>
    intro xPrevQ hprev_ok hprev_nn hlo _ hchk
    unfold checkXtildeLinLoop at hchk
    obtain ⟨hcur, hnxt⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hord, hpan⟩ := band_eq_true_iff.mp hcur
    have ⟨_, hxb_ok, hord_r⟩ := qLe_sound hord
    set w0 := ratReal bLoQ ^ 2 + ratReal vLoQ
    set dw := (S.β ^ 2 + S.v) - w0
    set x := S.W1d + dw
    rcases le_or_gt x (ratReal p.xHi) with hle | hgt
    · have hdw_nn : 0 ≤ dw := by
        have : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hb_nn hBlo 2
        dsimp [dw, w0]; linarith
      set dwMaxQ := qAdd (qSub (qSq bHiQ) (qSq bLoQ)) (qSub vHiQ vLoQ)
      have hdw_ok : qOk dwMaxQ = true :=
        qOk_add (qOk_sub (qOk_sq hbh_ok) (qOk_sq hb_ok)) (qOk_sub hvh_ok hv_ok)
      have hdw_hi : dw ≤ min (ratReal dwMaxQ) x := by
        refine le_min ?_ (by dsimp [x]; linarith [w1d_nonneg S])
        rw [ratReal_add (qOk_sub (qOk_sq hbh_ok) (qOk_sq hb_ok)) (qOk_sub hvh_ok hv_ok),
            ratReal_sub (qOk_sq hbh_ok) (qOk_sq hb_ok), ratReal_sq, ratReal_sq,
            ratReal_sub hvh_ok hv_ok]
        have : S.β ^ 2 ≤ ratReal bHiQ ^ 2 := pow_le_pow_left₀ S.β_nonneg hBhi 2
        dsimp [dw, w0]; linarith
      have hwLo_m : Bmem (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xPrevQ)) (w0 + ratReal xPrevQ) :=
        Bmem_add (Bmem_add (Bmem_sq (Bmem_qToB bLoQ)) (Bmem_qToB vLoQ)) (Bmem_qToB xPrevQ)
      have hwHi_m : Bmem (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB p.xHi)) (w0 + ratReal p.xHi) :=
        Bmem_add (Bmem_add (Bmem_sq (Bmem_qToB bLoQ)) (Bmem_qToB vLoQ)) (Bmem_qToB p.xHi)
      have hbudget := S.abs_Delta_le_budget
      have hxb_nn : 0 ≤ ratReal p.xHi := hprev_nn.trans hord_r
      cases hw1 : B.lt B.one (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xPrevQ))
      · rw [bsel_f hw1] at hpan
        set dMaxB := dMaxFtildeUb (qToB vHiQ) (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xPrevQ)) (qToB p.xHi)
        have hdMax : BUb dMaxB |S.Delta| := by
          unfold dMaxB dMaxFtildeUb
          have h1 : |S.Delta| ≤ 2 * Real.sqrt (ratReal vHiQ * ratReal p.xHi) :=
            S.abs_Delta_le_two_sqrt.trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul hVhi (by linarith [hdw_nn] : S.W1d ≤ ratReal p.xHi)
                (w1d_nonneg S) (hv_nn.trans (hVlo.trans hVhi)))) zero_le_two)
          have h2 : |S.Delta| ≤ 1 - (w0 + ratReal xPrevQ) := by linarith [hbudget]
          exact BUb_bestUb
            (BUb_mono h1 (BUb_of_Bmem (Bmem_double (Bmem_sqrtNN
              (Bmem_mul (Bmem_qToB vHiQ) (Bmem_qToB p.xHi))))))
            (BUb_mono h2 (BUb_of_Bmem (Bmem_sub Bmem_one hwLo_m)))
        cases hneg : B.negPred dMaxB
        · rw [bsel_f hneg] at hpan
          set bHiB := qToB bHiQ
          have hbHi_ok' : bHiB.ok = true := (qToB_ok_iff bHiQ).mpr hbh_ok
          have hbHi_ub : S.β ≤ bHiB.ubOf := hBhi.trans ((Bin_iff_Icc _ _).mp (Bmem_qToB bHiQ hbHi_ok')).2
          set bHi2 := B.sq bHiB
          have h2b4_le : BUb (B.scalePow2 (B.sq bHi2) 1).upperBall (2 * bHiB.ubOf ^ 4) := by
            have h := Bmem_double (Bmem_sq (Bmem_sq (Bmem_ubOf bHiB)))
            rw [show (bHiB.ubOf ^ 2) ^ 2 = bHiB.ubOf ^ 4 by ring] at h
            exact BUb_upperBall (BUb_of_Bmem h)
          have hc14_le : BUb (B.mul (B.ofInt 14) bHi2).upperBall (14 * bHiB.ubOf ^ 2) :=
            BUb_upperBall (BUb_of_Bmem (by simpa using Bmem_mul (Bmem_natCast 14) (Bmem_sq (Bmem_ubOf bHiB))))
          have hmRaw_caps : ∀ o : Option ι,
              BUb (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg (qToB p.xHi)))).upperBall |S.coeffPos o| ∧
              BUb (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg (qToB p.xHi)))).upperBall |S.coeffNeg o| := by
            have hcap := coeff_abs_cap S hbHi_ub
            have hrt : Real.sqrt S.W1d ≤ Real.sqrt (ratReal p.xHi) :=
              Real.sqrt_le_sqrt (by linarith [hdw_nn])
            have hm_b : Bmem (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg (qToB p.xHi))))
                (min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt (ratReal p.xHi))) :=
              Bmem_min (Bmem_double (Bmem_ubOf bHiB))
                (Bmem_add (Bmem_ubOf bHiB) (Bmem_sqrtNN (Bmem_qToB p.xHi)))
            intro o
            exact ⟨BUb_mono ((hcap.1 o).trans (min_le_min_left _ (by linarith))) (BUb_upperBall (BUb_of_Bmem hm_b)),
              BUb_mono ((hcap.2 o).trans (min_le_min_left _ (by linarith))) (BUb_upperBall (BUb_of_Bmem hm_b))⟩
          cases hdp : p.dPanels with
          | nil => rw [hdp] at hpan; cases hpan
          | cons dp restD =>
            rw [hdp] at hpan
            have walkD : ∀ (l : List FtildeDeltaPanel) (dPrevQ : QPair),
                ratReal dPrevQ ≤ |S.Delta| → l ≠ [] ∨ ratReal dPrevQ < |S.Delta| →
                checkFtildeDeltaCoverLin bHiB (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB xPrevQ))
                  (B.add (B.add (B.sq (qToB bLoQ)) (qToB vLoQ)) (qToB p.xHi))
                  (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg (qToB p.xHi)))).upperBall
                  (B.scalePow2 (B.sq bHi2) 1).upperBall (B.mul (B.ofInt 14) bHi2).upperBall
                  (qToB p.xHi) d0BaseB uLimB dMaxB
                  xPrevQ p.xHi dwMaxQ mQ gLocQ dPrevQ l = true →
                ratReal mQ * S.W1d - 2 * S.S4c + ratReal gLocQ * dw ≤ uLim := by
              intro l; induction l with
              | nil =>
                intro dPrevQ _ hne hc
                exfalso; unfold checkFtildeDeltaCoverLin at hc
                rcases hne with hn | hlt
                · exact hn rfl
                · have := B_le_ub_lb hc hdMax (BLb_of_Bmem (Bmem_qToB dPrevQ)); linarith
              | cons q0 rq ihd =>
                intro dPrevQ hloD _ hc
                unfold checkFtildeDeltaCoverLin at hc
                obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
                rcases le_or_gt |S.Delta| (ratReal q0.dHi) with hleD | hgtD
                · exact checkFtildeDeltaLinUb_sound S (_bHiQ := bHiQ) hbHi_ub hwLo_m hwHi_m
                    (Bmem_qToB p.xHi) hprev_ok hxb_ok hdw_ok hprev_nn rfl
                    (by dsimp [x, dw, w0]; ring) hlo hle hdw_nn hdw_hi
                    (by dsimp [x, dw, w0] at hlo; linarith) (by dsimp [x, dw, w0] at hle; linarith)
                    hloD hleD hmRaw_caps h2b4_le hc14_le hd0_le huLim q0.wit h1
                · exact ihd q0.dHi hgtD.le (Or.inr hgtD) h2
            exact walkD (dp :: restD) qZero (by rw [ratReal_zero]; exact abs_nonneg _)
              (Or.inl (List.cons_ne_nil _ _)) hpan
        · exfalso; have hlt := (B_negPred_ok hneg).2
          linarith [hdMax (B_negPred_ok hneg).1, abs_nonneg S.Delta]
      · exfalso; have hgt := B.lt_sound hw1 Bmem_one hwLo_m
        dsimp [x, dw, w0] at hlo; linarith [abs_nonneg S.Delta]
    · exact ih hxb_ok (hprev_nn.trans hord_r) hgt.le (Or.inr hgt) hnxt

end YuQ9.Cert.FourierSound


