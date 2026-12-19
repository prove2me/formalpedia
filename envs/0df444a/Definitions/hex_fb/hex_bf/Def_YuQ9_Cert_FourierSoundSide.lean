-- Prove2me | Definitions.hex_fb.hex_bf.Def_YuQ9_Cert_FourierSoundSide
-- name    : YuQ9_Cert_FourierSoundSide
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T15:17:54.956498+00:00
-- url     : https://prove2.me/theorems/fbbf7124-7166-5c8f-8d1a-a1552a90eef5
-- title:
--   Upstream lift: YuQ9.Cert.FourierSoundSide
-- statement:
--   Verbatim lift of the upstream file YuQ9.Cert.FourierSoundSide from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Soundness of `checkCos2Pi` (both `exclOnly = false` lower bound `s4Min ≤ S.S4c` and `exclOnly = true` full box exclusion!). -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_39.hex_19.Def_QStab_Cert_Pair_Leaf
import Definitions.hex_c8.hex_ab.Def_YuQ9_Cert_FourierEval
import Definitions.hex_e1.hex_8d.Def_YuQ9_Cert_FourierSoundCos
import Definitions.hex_7c.hex_2b.Def_YuQ9_Cert_FourierSoundNewC
import Definitions.hex_a3.hex_80.Def_YuQ9_Cert_FourierSoundS4
import Definitions.hex_d5.hex_f0.Def_YuQ9_Fourier_EnginesClean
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

Soundness of single-engine & pair-combiner primitives in `YuQ9.Cert.FourierEval`:
- `checkCos2Pi` (Proposition 4.2)
- `evalDirectC` (`NEW_c` direct-`c` boxcar-averaged NP)
- `checkS4SideExcl`, `evalS4SideSecant`, `evalS4Direct` (`S4Lagrange`, Theorem 4.3)
- `evalFreeSide`, `evalSideBound` (`FREE`, `SPLIT`, `m-BIG` with panel-wise `iBodyUb5`!)
- `combineSymPair`, `combineAsymPair`, `evalSingleSideAt`, `poly5MaxUb`
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma bsel_true_eq {α : Type} {c : Bool} {a b : α} (h : c = true) :
    bsel c a b = a := by rw [h]; rfl

private lemma bsel_false_eq {α : Type} {c : Bool} {a b : α} (h : c = false) :
    bsel c a b = b := by rw [h]; rfl

private lemma qLe_of_le' {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (h : ratReal a ≤ ratReal b) : qLe a b = true :=
  qLe_complete ha hb h

private lemma qLt_of_lt' {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (h : ratReal a < ratReal b) : qLt a b = true := by
  by_contra hne
  have hf : qLt a b = false := Bool.eq_false_iff.mpr hne
  linarith [qLt_false_ge ha hb hf]

private lemma B_upperBall_ok_mp' {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h

private lemma B_lowerBall_ok_mp' {x : B} (h : x.lowerBall.ok = true) : x.ok = true := by
  rw [(B.lowerBall_spec x).1] at h; exact h

private lemma B_lowerBall_le {x : B} {v : ℝ} (h : Bmem x v) (hok : x.lowerBall.ok = true) :
    x.lowerBall.lbOf ≤ v := by
  rw [(B.lowerBall_spec x).2.1]
  exact ((Bin_iff_Icc x v).mp (h (B_lowerBall_ok_mp' hok))).1

private lemma B_upperBall_ge {x : B} {v : ℝ} (h : Bmem x v) (hok : x.upperBall.ok = true) :
    v ≤ x.upperBall.ubOf := by
  rw [(B.upperBall_spec x).2.2]
  exact ((Bin_iff_Icc x v).mp (h (B_upperBall_ok_mp' hok))).2

private lemma Bmem_half_r {a : B} {x : ℝ} (h : Bmem a x) :
    Bmem (B.scalePow2 a (-1)) (x / 2) := Bmem_half h

private lemma Bmem_sqrtNonneg_sound {a : B} {x : ℝ} (_hx : 0 ≤ x) (h : Bmem a x) :
    Bmem (B.sqrtNonneg a) (Real.sqrt x) :=
  Bmem_sqrtNonneg h

private lemma B_max_ok_of' {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.max a b).ok = true := by
  unfold B.max B.maxR; cases a; cases b; simp at ha hb; subst ha; subst hb; rfl

private lemma B_powNat_ok_mp' {a : B} {n : ℕ} (h : (B.powNat a n).ok = true) :
    a.ok = true := by
  match n with
  | 0 => exact h
  | 1 => exact h
  | k + 2 =>
    have h1 : (B.withStrict (a.powNat (k + 1)) fun p => p.mul a).ok = true := h
    rw [B.withStrict_eq] at h1
    exact (B_mul_ok_parts h1).2

private lemma B_sq_ok_mp' {a : B} (h : (B.sq a).ok = true) : a.ok = true := by
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k := fun _ _ _ => rfl
  have hm : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hok : ∀ c (x y : B) k, x.ok = k → y.ok = k → (bsel c x y).ok = k := by
    intro c x y k hx hy; cases c <;> simp [bsel, hx, hy]
  unfold B.sq B.sqR at h
  rw [hok _ _ _ a.ok (hm _ _ _) (hf _ _ _)] at h
  exact h

private lemma B_sqrt_ok_mp' {a : B} (h : (B.sqrt a).ok = true) : a.ok = true := by
  have heq : (B.sqrt a).ok = (band a.ok (B.sqrtV a)) := rfl
  rw [heq] at h; exact (band_eq_true_iff.mp h).1

private lemma ratReal_natDiv (k : ℕ) (d : ℕ) (_hd : 0 < d) :
    ratReal (Int.ofNat k, d) = (k : ℝ) / (d : ℝ) := by
  unfold ratReal; simp

/-! ## 1. `checkCos2Pi` (Proposition 4.2) -/

private lemma checkCos2PiR2Loop_sound {vLoB pMinB : B} {vLo pMin : ℝ}
    (hv : Bmem vLoB vLo) (hp : Bmem pMinB pMin) {k : ℕ} (_hk : 0 < k)
    (r2Cuts : List QPair) :
    ∀ {prev endQ : QPair}, qOk prev = true → qOk endQ = true →
      (k : ℝ) / 4 ≤ ratReal prev → ratReal endQ < 9 * (k : ℝ) / 16 → ratReal endQ ≤ vLo →
      checkCos2PiR2Loop vLoB pMinB k prev endQ r2Cuts = true →
      ∀ U ∈ Ioc (ratReal prev) (ratReal endQ), G_k vLo k U < pMin := by
  induction r2Cuts with
  | nil =>
    intro prev endQ _ _ _ _ _ hchk U hU
    unfold checkCos2PiR2Loop at hchk
    have hle : ratReal endQ ≤ ratReal prev := (qLe_sound hchk).2.2
    linarith [hU.1, hU.2]
  | cons nxt rest ih =>
    intro prev endQ hpo heo hprev_ge hend_lt hend_V hchk U hU
    unfold checkCos2PiR2Loop at hchk
    obtain ⟨hpanel, hrest⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hle_b, hbody⟩ := band_eq_true_iff.mp hpanel
    have ⟨_, hnxt_ok, hle_pn⟩ := qLe_sound hle_b
    have hn_le_end : ratReal (qMin nxt endQ) ≤ ratReal endQ := by
      unfold qMin
      cases hq : qLe nxt endQ <;> simp only [bsel]
      · exact le_rfl
      · exact (qLe_sound hq).2.2
    rcases le_or_gt U (ratReal (qMin nxt endQ)) with hU1 | hU2
    · cases heq : qEq prev (qMin nxt endQ)
      · rw [bsel_false_eq heq] at hbody
        have hub := BUb_cos2piGkPanelUb hv (Bmem_qToB prev) (Bmem_qToB (qMin nxt endQ))
          hprev_ge hU.1.le hU1 (hn_le_end.trans_lt hend_lt) (hn_le_end.trans hend_V)
        exact B_lt_ub_lb hbody hub (BLb_of_Bmem hp)
      · have hpe := (qEq_sound heq).2.2
        linarith [hU.1]
    · exact ih hnxt_ok heo (hprev_ge.trans hle_pn) hend_lt hend_V hrest U ⟨hU2, hU.2⟩

private lemma checkCos2PiThreeRegion_sound {vLoQ uMaxQ : QPair} {vLoB pMinB : B}
    {vLo bHi pMin : ℝ} (hv_ok : qOk vLoQ = true) (hvEq : ratReal vLoQ = vLo)
    (hu_ok : qOk uMaxQ = true) (hv : Bmem vLoB vLo) (hp : Bmem pMinB pMin)
    {k : ℕ} (hk : 0 < k) (hB0 : 0 ≤ bHi) (hB34 : bHi < 3 / 4)
    (hU_le : ratReal uMaxQ ≤ (k : ℝ) * bHi ^ 2) (r2Cuts : List QPair)
    (hchk : checkCos2PiThreeRegion vLoQ uMaxQ vLoB pMinB k r2Cuts = true) :
    ∀ U ∈ Ioc ((k : ℝ) / 16) (ratReal uMaxQ), G_k vLo k U < pMin := by
  unfold checkCos2PiThreeRegion at hchk
  obtain ⟨h12, h3⟩ := band_eq_true_iff.mp hchk
  obtain ⟨h1, h2⟩ := band_eq_true_iff.mp h12
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hB2 : bHi ^ 2 < 9 / 16 := by nlinarith
  have hq16_ok : qOk (Int.ofNat k, 16) = true := by simp [qOk]
  have hq4_ok : qOk (Int.ofNat k, 4) = true := by simp [qOk]
  have hq16_eq : ratReal (Int.ofNat k, 16) = (k : ℝ) / 16 := ratReal_natDiv k 16 (by norm_num)
  have hq4_eq : ratReal (Int.ofNat k, 4) = (k : ℝ) / 4 := ratReal_natDiv k 4 (by norm_num)
  refine cos2pi_three_region_exclude hk hB34 hB0 hU_le ?_ ?_ ?_
  · intro hlt
    have hlt_b : qLt (Int.ofNat k, 16) (qMin (Int.ofNat k, 4) uMaxQ) = true := by
      refine qLt_of_lt' hq16_ok (qOk_min hq4_ok hu_ok) ?_
      rw [hq16_eq, ratReal_min hq4_ok hu_ok, hq4_eq]; exact hlt
    rw [bsel_true_eq hlt_b] at h1
    have hpt := Bmem_cos2piGkPtB hv (k := k) (Bmem_qToB (qMin (Int.ofNat k, 4) uMaxQ))
    rw [ratReal_min hq4_ok hu_ok, hq4_eq] at hpt
    exact B.lt_sound h1 hpt hp
  · intro U hU
    have hlt : (k : ℝ) / 4 < min vLo (ratReal uMaxQ) := hU.1.trans_le hU.2
    have hlt_b : qLt (Int.ofNat k, 4) (qMin vLoQ uMaxQ) = true := by
      refine qLt_of_lt' hq4_ok (qOk_min hv_ok hu_ok) ?_
      rw [hq4_eq, ratReal_min hv_ok hu_ok, hvEq]; exact hlt
    rw [bsel_true_eq hlt_b] at h2
    have hmid_ok : qOk (qMin vLoQ uMaxQ) = true := qOk_min hv_ok hu_ok
    have hmid_eq : ratReal (qMin vLoQ uMaxQ) = min vLo (ratReal uMaxQ) := by
      rw [ratReal_min hv_ok hu_ok, hvEq]
    have hmid_lt : ratReal (qMin vLoQ uMaxQ) < 9 * (k : ℝ) / 16 := by
      rw [hmid_eq]
      exact (min_le_right _ _).trans_lt (hU_le.trans_lt (by nlinarith))
    have hmid_V : ratReal (qMin vLoQ uMaxQ) ≤ vLo := by
      rw [hmid_eq]; exact min_le_left _ _
    exact checkCos2PiR2Loop_sound hv hp hk r2Cuts hq4_ok hmid_ok
      (by rw [hq4_eq]) hmid_lt hmid_V h2 U ⟨hq4_eq.symm ▸ hU.1, hmid_eq.symm ▸ hU.2⟩
  · intro hle
    have hle_b : qLe (qMax (Int.ofNat k, 4) vLoQ) uMaxQ = true := by
      refine qLe_of_le' (qOk_max hq4_ok hv_ok) hu_ok ?_
      rw [ratReal_max hq4_ok hv_ok, hq4_eq, hvEq]; exact hle
    rw [bsel_true_eq hle_b] at h3
    have hpt := Bmem_cos2piGkPtB hv (k := k) (Bmem_qToB (qMax (Int.ofNat k, 4) vLoQ))
    rw [ratReal_max hq4_ok hv_ok, hq4_eq, hvEq] at hpt
    exact B.lt_sound h3 hpt hp

/-- Soundness of `checkCos2Pi` (both `exclOnly = false` lower bound `s4Min ≤ S.S4c`
and `exclOnly = true` full box exclusion!). -/
theorem checkCos2Pi_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ s4MinQ : QPair} {exclOnly : Bool}
    {kCerts : List Cos2PiKCert}
    (hchk : checkCos2Pi bLoQ bHiQ vLoQ vHiQ s4MinQ exclOnly kCerts = true)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ) :
    if exclOnly = true then False else ratReal s4MinQ ≤ S.S4c := by
  unfold checkCos2Pi at hchk
  obtain ⟨hbox, hrest⟩ := band_eq_true_iff.mp hchk
  obtain ⟨hB_part, hV_part⟩ := band_eq_true_iff.mp hbox
  obtain ⟨hbLo_nn_b, hB_le_lt⟩ := band_eq_true_iff.mp hB_part
  obtain ⟨hbLe_b, hb34_b⟩ := band_eq_true_iff.mp hB_le_lt
  obtain ⟨hvLo_pos_b, hv_s4⟩ := band_eq_true_iff.mp hV_part
  obtain ⟨hvLe_b, _⟩ := band_eq_true_iff.mp hv_s4
  obtain ⟨hp_k0, hloop⟩ := band_eq_true_iff.mp hrest
  obtain ⟨hPmin_pos_b, hk0_lt_b⟩ := band_eq_true_iff.mp hp_k0
  have ⟨_, hbLo_nn⟩ := qNonneg_sound hbLo_nn_b
  have ⟨_, hbHi_ok, hbLe⟩ := qLe_sound hbLe_b
  have ⟨hvLo_ok, _⟩ := qPos_sound hvLo_pos_b
  have ⟨_, hvHi_ok, _⟩ := qLe_sound hvLe_b
  have hbHi_nn : 0 ≤ ratReal bHiQ := hbLo_nn.trans hbLe
  have hb34 : ratReal bHiQ < 3 / 4 := by
    have h := (qLt_sound hb34_b).2.2
    rwa [show ratReal (3, 4) = 3 / 4 by unfold ratReal; norm_num] at h
  have hbLoB : Bmem (qToB bLoQ) (ratReal bLoQ) := Bmem_qToB bLoQ
  have hvLoB : Bmem (qToB vLoQ) (ratReal vLoQ) := Bmem_qToB vLoQ
  have hpMinB : Bmem (cos2piPminB (qToB bLoQ) (qToB vLoQ))
      (cos2piPmin (ratReal bLoQ) (ratReal vLoQ)) := by
    have h := Bmem_cos2piPminB hbLoB hvLoB
    have heq : 1 - 2 * Real.pi ^ 2 * (1 - (ratReal bLoQ + ratReal vLoQ)) =
        cos2piPmin (ratReal bLoQ) (ratReal vLoQ) := by unfold cos2piPmin; ring
    rwa [heq] at h
  have hPmin_pos : 0 < cos2piPmin (ratReal bLoQ) (ratReal vLoQ) :=
    B.pos_sound hPmin_pos_b hpMinB
  have hk0 : Real.exp (-(2 * Real.pi ^ 2 * ratReal vLoQ)) <
      cos2piPmin (ratReal bLoQ) (ratReal vLoQ) :=
    B.lt_sound hk0_lt_b (Bmem_exp (Bmem_neg (Bmem_mul Bmem_twoPiSqB hvLoB))) hpMinB
  set pMin := cos2piPmin (ratReal bLoQ) (ratReal vLoQ)
  have hwalk : ∀ (cs : List Cos2PiKCert) (k0 : ℕ), Even k0 → 2 ≤ k0 →
      checkCos2PiLoop bHiQ vLoQ vHiQ s4MinQ (qToB vLoQ)
        (cos2piPminB (qToB bLoQ) (qToB vLoQ)) exclOnly k0 cs = true →
      ∀ k : ℕ, Even k → k0 ≤ k → (k : ℝ) / 16 < ratReal vHiQ →
        (∀ U ∈ Ioc ((k : ℝ) / 16) (min (ratReal vHiQ) ((k : ℝ) * ratReal bHiQ ^ 2)),
            G_k (ratReal vLoQ) k U < pMin) ∨
        ∃ U_lb : ℝ, 0 ≤ U_lb ∧
          (∀ U ∈ Ioc ((k : ℝ) / 16) (min U_lb (min (ratReal vHiQ) ((k : ℝ) * ratReal bHiQ ^ 2))),
              G_k (ratReal vLoQ) k U < pMin) ∧
          (ratReal bHiQ ^ 2 * ratReal vHiQ < U_lb ^ 2 / (k : ℝ) ∨
            (exclOnly = false ∧ ratReal s4MinQ ≤ U_lb ^ 2 / (k : ℝ))) := by
    intro cs
    induction cs with
    | nil =>
      intro k0 _ _ hle k _ hk_ge hlt
      unfold checkCos2PiLoop at hle
      have h1 : ratReal vHiQ ≤ (k0 : ℝ) / 16 := by
        have h := (qLe_sound hle).2.2
        rwa [ratReal_natDiv k0 16 (by norm_num)] at h
      have h2 : (k0 : ℝ) / 16 ≤ (k : ℝ) / 16 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk_ge) (by norm_num)
      linarith
    | cons cert rest ih =>
      intro k0 hev0 hk0 hlp k hevk hk_ge hlt
      unfold checkCos2PiLoop at hlp
      obtain ⟨hcur, hnxt⟩ := band_eq_true_iff.mp hlp
      rcases eq_or_lt_of_le hk_ge with hk_eq | hgt
      · subst hk_eq
        unfold checkCos2PiOneK at hcur
        have hkQ_ok : qOk (Int.ofNat k0, 1) = true := by simp [qOk]
        have hkQ_pos : qPos (Int.ofNat k0, 1) = true := by
          unfold qPos intLt; rw [band_eq_true_iff]
          exact ⟨hkQ_ok, decide_eq_true (Int.natCast_pos.mpr (by omega))⟩
        set uDomQ := qMin vHiQ (qMul (Int.ofNat k0, 1) (qSq bHiQ))
        have huDom_ok : qOk uDomQ = true :=
          qOk_min hvHi_ok (qOk_mul hkQ_ok (qOk_sq hbHi_ok))
        have huDom_eq : ratReal uDomQ = min (ratReal vHiQ) ((k0 : ℝ) * ratReal bHiQ ^ 2) := by
          rw [ratReal_min hvHi_ok (qOk_mul hkQ_ok (qOk_sq hbHi_ok)),
            ratReal_mul, ratReal_sq,
            ratReal_natDiv k0 1 one_pos, Nat.cast_one, div_one]
        have hq16_eq : ratReal (Int.ofNat k0, 16) = (k0 : ℝ) / 16 := ratReal_natDiv k0 16 (by norm_num)
        cases cert with
        | empty =>
          left; intro U hU
          have hle : ratReal uDomQ ≤ (k0 : ℝ) / 16 := by
            have h := (qLe_sound hcur).2.2; rwa [hq16_eq] at h
          rw [huDom_eq] at hle; linarith [hU.1, hU.2]
        | excl r2Cuts =>
          left
          cases hle : qLe uDomQ (Int.ofNat k0, 16)
          · have hcur' : checkCos2PiThreeRegion vLoQ uDomQ (qToB vLoQ)
                (cos2piPminB (qToB bLoQ) (qToB vLoQ)) k0 r2Cuts = true := by
              change bsel (qLe uDomQ (Int.ofNat k0, 16)) true _ = true at hcur
              rwa [bsel_false_eq hle] at hcur
            have hu := checkCos2PiThreeRegion_sound hvLo_ok rfl huDom_ok hvLoB hpMinB
              (by omega) hbHi_nn hb34 (by rw [huDom_eq]; exact min_le_right _ _) r2Cuts hcur'
            rwa [huDom_eq] at hu
          · intro U hU
            have h := (qLe_sound hle).2.2; rw [hq16_eq, huDom_eq] at h; linarith [hU.1, hU.2]
        | lb uLb r2Cuts pruned =>
          obtain ⟨hdom, hval⟩ := band_eq_true_iff.mp hcur
          obtain ⟨huLb_nn_b, hreg⟩ := band_eq_true_iff.mp hdom
          have ⟨huLb_ok, huLb_nn⟩ := qNonneg_sound huLb_nn_b
          right
          refine ⟨ratReal uLb, huLb_nn, ?_, ?_⟩
          · set uBndQ := qMin uLb uDomQ
            have huBnd_ok : qOk uBndQ = true := qOk_min huLb_ok huDom_ok
            have huBnd_eq : ratReal uBndQ =
                min (ratReal uLb) (min (ratReal vHiQ) ((k0 : ℝ) * ratReal bHiQ ^ 2)) := by
              rw [ratReal_min huLb_ok huDom_ok, huDom_eq]
            cases hle : qLe uBndQ (Int.ofNat k0, 16)
            · have hreg' : checkCos2PiThreeRegion vLoQ uBndQ (qToB vLoQ)
                  (cos2piPminB (qToB bLoQ) (qToB vLoQ)) k0 r2Cuts = true := by
                change bsel (qLe uBndQ (Int.ofNat k0, 16)) true _ = true at hreg
                rwa [bsel_false_eq hle] at hreg
              have hu := checkCos2PiThreeRegion_sound hvLo_ok rfl huBnd_ok hvLoB hpMinB
                (by omega) hbHi_nn hb34
                (by rw [huBnd_eq]; exact (min_le_right _ _).trans (min_le_right _ _)) r2Cuts hreg'
              rwa [huBnd_eq] at hu
            · intro U hU
              have h := (qLe_sound hle).2.2; rw [hq16_eq, huBnd_eq] at h; linarith [hU.1, hU.2]
          · have hs4k_eq : ratReal (qDiv (qSq uLb) (Int.ofNat k0, 1)) = ratReal uLb ^ 2 / (k0 : ℝ) := by
              rw [(ratReal_div_pos (qOk_sq huLb_ok) hkQ_pos).2, ratReal_sq,
                ratReal_natDiv k0 1 one_pos, Nat.cast_one, div_one]
            cases pruned
            · rw [bsel_false_eq rfl] at hval
              cases hex : exclOnly
              · rw [bsel_false_eq hex] at hval
                right; refine ⟨rfl, ?_⟩
                have h := (qLe_sound hval).2.2
                rwa [hs4k_eq] at h
              · rw [bsel_true_eq hex] at hval; cases hval
            · rw [bsel_true_eq rfl] at hval
              left
              have h := (qLt_sound hval).2.2
              rw [ratReal_mul, ratReal_sq, hs4k_eq] at h
              exact h
      · have hk_ge2 : k0 + 2 ≤ k := by
          rcases hev0 with ⟨a, ha⟩; rcases hevk with ⟨b, hb⟩; omega
        exact ih (k0 + 2) (by rcases hev0 with ⟨a, ha⟩; exact ⟨a + 1, by omega⟩)
          (by omega) hnxt k hevk hk_ge2 hlt
  have hcert := hwalk kCerts 2 ⟨1, rfl⟩ le_rfl hloop
  cases hex : exclOnly <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine cos2pi_certify_S4 S hBlo hBhi hb34 hVlo hVhi hPmin_pos hk0 ?_
    intro k hevk hk2 hlt
    rcases hcert k hevk hk2 hlt with h | ⟨u, hu0, hb, hpr⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, hu0, hb, hpr.imp id (fun h => h.2)⟩
  · refine cos2pi_box_exclude S hBlo hBhi hb34 hVlo hVhi hPmin_pos hk0 ?_
    intro k hevk hk2 hlt
    rcases hcert k hevk hk2 hlt with h | ⟨u, hu0, hb, hpr⟩
    · exact Or.inl h
    · rcases hpr with h1 | ⟨h2, _⟩
      · exact Or.inr ⟨u, hu0, hb, h1⟩
      · rw [hex] at h2; cases h2

/-! ## 2. `evalDirectC` (`NEW_c` Boxcar-Averaged Direct-`c`) -/

private lemma direct_c_cap_le_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (j : ι) : S.a j ≤ 1 - S.β := by
  have h1 : S.a j = E (fun z => S.c z * chi {j} z) := rfl
  have h2 : E (fun z => S.c z * chi {j} z) ≤ E (fun z => |S.c z|) :=
    E_mono fun z => by
      calc S.c z * chi {j} z ≤ |S.c z * chi {j} z| := le_abs_self _
        _ = |S.c z| * |chi {j} z| := abs_mul _ _
        _ = |S.c z| := by rw [chi_singleton]; cases z j <;> simp [sgn]
  have h3 : E (fun z => |S.c z|) = 1 - S.β := S.E_abs_c
  linarith

private lemma dc_mk_d0_eq (a b c : B) (e k : Bool) : (DirectCOut.mk a b c e k).d0Lb = a := rfl
private lemma dc_mk_gB_eq (a b c : B) (e k : Bool) : (DirectCOut.mk a b c e k).gBLb = b := rfl
private lemma dc_mk_gV_eq (a b c : B) (e k : Bool) : (DirectCOut.mk a b c e k).gVLb = c := rfl
private lemma dc_mk_ex_eq (a b c : B) (e k : Bool) : (DirectCOut.mk a b c e k).excluded = e := rfl
private lemma dc_mk_ok_eq (a b c : B) (e k : Bool) : (DirectCOut.mk a b c e k).ok = k := rfl
private lemma sp_mk_cA_eq (a b c : B) (k : Bool) : (SideParams.mk a b c k).cAUb = a := rfl
private lemma sp_mk_m_eq (a b c : B) (k : Bool) : (SideParams.mk a b c k).mUb = b := rfl
private lemma sp_mk_e_eq (a b c : B) (k : Bool) : (SideParams.mk a b c k).eUb = c := rfl
private lemma sp_mk_ok_eq (a b c : B) (k : Bool) : (SideParams.mk a b c k).ok = k := rfl

private def directCBodyB (vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B : B) : DirectCOut :=
  let s4Min := (B.div lhsB cMaxB).lowerBall
  bsel (B.lt (B.sq deltaB) s4Min) ⟨B.zero, B.zero, B.zero, true, true⟩
    (let twoDivC := B.div B.two cMaxB
     let v2 := B.sq vLoB
     let d0Raw := (B.mul twoDivC (B.mul v2 lhsB)).lowerBall
     let gB := posPartB (B.mul (B.mul twoDivC muB) v2).lowerBall
     let convOk := B.le (B.scalePow2 k0B 1) (B.mul q15B svlB)
     let gVRaw := B.mul twoDivC
       (B.sub (B.mul q5B (B.mul vLoB svlB)) (B.scalePow2 (B.mul k0B vLoB) 1))
     let gV := bsel (band convOk (B.nonneg gVRaw)) gVRaw.lowerBall B.zero
     bsel (B.nonneg lhsB)
       ⟨(posPartB d0Raw).lowerBall, gB.lowerBall, gV, false,
         band (band d0Raw.ok gB.ok) gV.ok⟩
       ⟨badB, badB, badB, false, false⟩)

private def dcSpec (bLoR vLoR β v S4c : ℝ) (o : DirectCOut) : Prop :=
  if o.excluded = true then False
  else
    o.d0Lb.ok = true ∧ o.gBLb.ok = true ∧ o.gVLb.ok = true ∧
    o.d0Lb.lbOf + o.gBLb.lbOf * (β - bLoR) + o.gVLb.lbOf * (v - vLoR) ≤ 2 * S4c ∧
    o.d0Lb.lbOf ≤ 2 * S4c

private lemma evalDirectC_inner_aux
    {vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B : B} {bLoR vLoR muR β v S4c : ℝ}
    (hBlo : bLoR ≤ β) (hVlo : vLoR ≤ v) (hVlo_pos : 0 < vLoR)
    (hvLoB : Bmem vLoB vLoR) (hsvlB : Bmem svlB (Real.sqrt vLoR))
    (hmuB : Bmem muB muR) (hq15 : Bmem q15B (15 / 4 : ℝ)) (hq5 : Bmem q5B (5 / 2 : ℝ))
    (hmuR_nn : 0 ≤ muR)
    (hcMax_pos : 0 < cMaxB.ubOf)
    (hlhs_le : lhsB.lbOf ≤ Real.sqrt vLoR - k0B.ubOf)
    (hS4_k0 : Real.sqrt v - k0B.ubOf + muR * (β - bLoR) ≤ cMaxB.ubOf * (S4c / v ^ 2))
    (hS4_2 : (2 / cMaxB.ubOf) * (fPow52 k0B.ubOf v + muR * v ^ 2 * (β - bLoR)) ≤ 2 * S4c)
    (hs4_le : S4c / v ^ 2 ≤ deltaB.ubOf ^ 2)
    (hok : (directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B).ok = true) :
    dcSpec bLoR vLoR β v S4c (directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B) := by
  unfold dcSpec
  set out : DirectCOut := directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B
  set s4MinB := (B.div lhsB cMaxB).lowerBall
  cases hex : B.lt (B.sq deltaB) s4MinB
  · cases hlhs_nn : B.nonneg lhsB
    · have hout_eq : out = ⟨badB, badB, badB, false, false⟩ :=
        (bsel_false_eq hex).trans (bsel_false_eq hlhs_nn)
      have hbad : (DirectCOut.mk badB badB badB false false).ok = true := hout_eq ▸ hok
      rw [dc_mk_ok_eq] at hbad; cases hbad
    · set twoDivCB := B.div B.two cMaxB
      set v2B := B.sq vLoB
      set d0RawB := (B.mul twoDivCB (B.mul v2B lhsB)).lowerBall
      set gBB := posPartB (B.mul (B.mul twoDivCB muB) v2B).lowerBall
      set convOk := B.le (B.scalePow2 k0B 1) (B.mul q15B svlB)
      set gVRawB := B.mul twoDivCB
        (B.sub (B.mul q5B (B.mul vLoB svlB)) (B.scalePow2 (B.mul k0B vLoB) 1))
      set gVB := bsel (band convOk (B.nonneg gVRawB)) gVRawB.lowerBall B.zero
      have hout_eq : out = ⟨(posPartB d0RawB).lowerBall, gBB.lowerBall, gVB, false,
          band (band d0RawB.ok gBB.ok) gVB.ok⟩ :=
        (bsel_false_eq hex).trans (bsel_true_eq hlhs_nn)
      rw [hout_eq] at hok ⊢
      rw [dc_mk_ok_eq] at hok
      rw [dc_mk_ex_eq, dc_mk_d0_eq, dc_mk_gB_eq, dc_mk_gV_eq]
      rw [if_neg Bool.false_ne_true]
      obtain ⟨h12, hgV_ok⟩ := band_eq_true_iff.mp hok
      obtain ⟨hd0Raw_ok, hgB_ok⟩ := band_eq_true_iff.mp h12
      have hd0p_ok : (posPartB d0RawB).lowerBall.ok = true := by
        rw [(B.lowerBall_spec _).1]; exact B_max_ok_of' hd0Raw_ok B.zero_exact.1
      have hgBp_ok : gBB.lowerBall.ok = true := by
        rw [(B.lowerBall_spec _).1]; exact hgB_ok
      refine ⟨hd0p_ok, hgBp_ok, hgV_ok, ?_⟩
      have h2c : Bmem twoDivCB (2 / cMaxB.ubOf) := Bmem_div Bmem_two (Bmem_ubOf cMaxB)
      have hv2m : Bmem v2B (vLoR ^ 2) := Bmem_sq hvLoB
      have h2c_nn : 0 ≤ 2 / cMaxB.ubOf := div_nonneg zero_le_two hcMax_pos.le
      have hβ_nn : 0 ≤ β - bLoR := sub_nonneg.mpr hBlo
      have hV_nn : 0 ≤ v - vLoR := sub_nonneg.mpr hVlo
      have hgb_lb : gBB.lowerBall.lbOf ≤ (2 / cMaxB.ubOf) * muR * vLoR ^ 2 := by
        have hm := B_lowerBall_le (Bmem_posPartB (Bmem_lbOf _)) hgBp_ok
        have hinner_ok : (B.mul (B.mul twoDivCB muB) v2B).lowerBall.ok = true :=
          (B_max_ok_parts hgB_ok).1
        have hinner := B_lowerBall_le (Bmem_mul (Bmem_mul h2c hmuB) hv2m) hinner_ok
        have hnn : 0 ≤ (2 / cMaxB.ubOf) * muR * vLoR ^ 2 :=
          mul_nonneg (mul_nonneg h2c_nn hmuR_nn) (sq_nonneg _)
        exact hm.trans (max_le hinner hnn)
      have hgb_term : gBB.lowerBall.lbOf * (β - bLoR) ≤
          (2 / cMaxB.ubOf) * (muR * v ^ 2 * (β - bLoR)) := by
        have hv_sq : vLoR ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hVlo_pos.le hVlo 2
        calc gBB.lowerBall.lbOf * (β - bLoR)
            ≤ ((2 / cMaxB.ubOf) * muR * vLoR ^ 2) * (β - bLoR) :=
              mul_le_mul_of_nonneg_right hgb_lb hβ_nn
          _ ≤ ((2 / cMaxB.ubOf) * muR * v ^ 2) * (β - bLoR) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_sq (mul_nonneg h2c_nn hmuR_nn)) hβ_nn
          _ = (2 / cMaxB.ubOf) * (muR * v ^ 2 * (β - bLoR)) := by ring
      have hd0_raw_le : d0RawB.lbOf ≤ (2 / cMaxB.ubOf) * (vLoR ^ 2 * lhsB.lbOf) :=
        B_lowerBall_le (Bmem_mul h2c (Bmem_mul hv2m (Bmem_lbOf lhsB))) hd0Raw_ok
      have hlnn : 0 ≤ lhsB.lbOf := (B_nonneg_ok hlhs_nn).2
      have hdiff : 0 ≤ Real.sqrt vLoR - k0B.ubOf := hlnn.trans hlhs_le
      have hf0_nn : 0 ≤ (2 / cMaxB.ubOf) * fPow52 k0B.ubOf vLoR := by
        unfold fPow52
        have : vLoR ^ 2 * Real.sqrt vLoR - k0B.ubOf * vLoR ^ 2 =
            vLoR ^ 2 * (Real.sqrt vLoR - k0B.ubOf) := by ring
        rw [this]; exact mul_nonneg h2c_nn (mul_nonneg (sq_nonneg _) hdiff)
      have hd0_le_f0 : (posPartB d0RawB).lowerBall.lbOf ≤
          (2 / cMaxB.ubOf) * fPow52 k0B.ubOf vLoR := by
        have h1 := B_lowerBall_le (Bmem_posPartB (Bmem_lbOf d0RawB)) hd0p_ok
        refine h1.trans (max_le ?_ hf0_nn)
        have hsub : vLoR ^ 2 * lhsB.lbOf ≤ fPow52 k0B.ubOf vLoR := by
          unfold fPow52
          have h := mul_le_mul_of_nonneg_left hlhs_le (sq_nonneg vLoR)
          linarith
        exact hd0_raw_le.trans (mul_le_mul_of_nonneg_left hsub h2c_nn)
      have hfv_le : (posPartB d0RawB).lowerBall.lbOf + gVB.lbOf * (v - vLoR) ≤
          (2 / cMaxB.ubOf) * fPow52 k0B.ubOf v := by
        cases hcv : band convOk (B.nonneg gVRawB)
        · have hgvb0 : gVB = B.zero := bsel_false_eq hcv
          rw [hgvb0, B.zero_exact.2.1, zero_mul, add_zero]
          have hmono : fPow52 k0B.ubOf vLoR ≤ fPow52 k0B.ubOf v := by
            unfold fPow52
            have h1 : vLoR ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hVlo_pos.le hVlo 2
            have h2 : Real.sqrt vLoR - k0B.ubOf ≤ Real.sqrt v - k0B.ubOf :=
              sub_le_sub_right (Real.sqrt_le_sqrt hVlo) _
            have h3 := mul_le_mul h1 h2 hdiff (sq_nonneg v)
            linarith
          exact hd0_le_f0.trans (mul_le_mul_of_nonneg_left hmono h2c_nn)
        · have hgvbt : gVB = gVRawB.lowerBall := bsel_true_eq hcv
          rw [hgvbt] at hgV_ok ⊢
          obtain ⟨hconv_b, _⟩ := band_eq_true_iff.mp hcv
          have hconv : 2 * k0B.ubOf ≤ (15 / 4 : ℝ) * Real.sqrt vLoR :=
            B.le_sound hconv_b (Bmem_double (Bmem_ubOf k0B)) (Bmem_mul hq15 hsvlB)
          have hgv_le : gVRawB.lowerBall.lbOf ≤
              (2 / cMaxB.ubOf) * fPow52_deriv k0B.ubOf vLoR := by
            have hdv : Bmem (B.sub (B.mul q5B (B.mul vLoB svlB)) (B.scalePow2 (B.mul k0B vLoB) 1))
                (fPow52_deriv k0B.ubOf vLoR) := by
              have h := Bmem_sub (Bmem_mul hq5 (Bmem_mul hvLoB hsvlB))
                (Bmem_double (Bmem_mul (Bmem_ubOf k0B) hvLoB))
              rwa [show 5 / 2 * (vLoR * Real.sqrt vLoR) - 2 * (k0B.ubOf * vLoR) =
                fPow52_deriv k0B.ubOf vLoR by unfold fPow52_deriv; ring] at h
            exact B_lowerBall_le (Bmem_mul h2c hdv) hgV_ok
          have htng := fPow52_tangent_le hVlo_pos hconv le_rfl hVlo
          have htng_s := mul_le_mul_of_nonneg_left htng h2c_nn
          rw [mul_add, ← mul_assoc] at htng_s
          exact (add_le_add hd0_le_f0 (mul_le_mul_of_nonneg_right hgv_le hV_nn)).trans htng_s
      have hcomb : (2 / cMaxB.ubOf) * (fPow52 k0B.ubOf v + muR * v ^ 2 * (β - bLoR)) =
          (2 / cMaxB.ubOf) * fPow52 k0B.ubOf v +
            (2 / cMaxB.ubOf) * (muR * v ^ 2 * (β - bLoR)) := by ring
      refine ⟨by linarith, ?_⟩
      have hmono : fPow52 k0B.ubOf vLoR ≤ fPow52 k0B.ubOf v := by
        unfold fPow52
        have h1 : vLoR ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hVlo_pos.le hVlo 2
        have h2 : Real.sqrt vLoR - k0B.ubOf ≤ Real.sqrt v - k0B.ubOf :=
          sub_le_sub_right (Real.sqrt_le_sqrt hVlo) _
        have h3 := mul_le_mul h1 h2 hdiff (sq_nonneg v)
        linarith
      have hmu_nn : 0 ≤ (2 / cMaxB.ubOf) * (muR * v ^ 2 * (β - bLoR)) :=
        mul_nonneg h2c_nn (mul_nonneg (mul_nonneg hmuR_nn (sq_nonneg v)) hβ_nn)
      have hflat := hd0_le_f0.trans (mul_le_mul_of_nonneg_left hmono h2c_nn)
      linarith [hS4_2]
  · have hout_ex : out = ⟨B.zero, B.zero, B.zero, true, true⟩ := bsel_true_eq hex
    have hout_ex' : out.excluded = true := (congrArg DirectCOut.excluded hout_ex).trans (dc_mk_ex_eq _ _ _ _ _)
    rw [if_pos hout_ex']
    have hlt_s4 : deltaB.ubOf ^ 2 < s4MinB.lbOf :=
      B_lt_ub_lb hex (BUb_of_Bmem (Bmem_sq (Bmem_ubOf deltaB))) (BLb_of_Bmem (Bmem_lbOf s4MinB))
    have hs4Min_le : s4MinB.lbOf ≤ lhsB.lbOf / cMaxB.ubOf :=
      B_lowerBall_le (Bmem_div (Bmem_lbOf lhsB) (Bmem_ubOf cMaxB)) (B_lt_ok hex).2
    have hlhs_S : lhsB.lbOf ≤ Real.sqrt v - k0B.ubOf + muR * (β - bLoR) := by
      have h1 := Real.sqrt_le_sqrt hVlo
      have h2 : 0 ≤ muR * (β - bLoR) := mul_nonneg hmuR_nn (sub_nonneg.mpr hBlo)
      linarith
    have hs4_low : lhsB.lbOf / cMaxB.ubOf ≤ S4c / v ^ 2 := by
      rw [div_le_iff₀ hcMax_pos]; linarith [hS4_k0]
    linarith

private lemma directC_tilt_dispatch (convOk : Bool) (d0 gB gV : B) (P : DirectCOut → Prop)
    (ht : convOk = true → d0.ok = true → gB.ok = true → gV.ok = true →
      P ⟨d0, gB, gV, false, true⟩) :
    let out : DirectCOut := bsel (band convOk (band (band d0.ok gB.ok) gV.ok))
      ⟨d0, gB, gV, false, true⟩ ⟨badB, badB, badB, false, false⟩
    out.ok = true → P out := by
  intro out hok
  cases hc : band convOk (band (band d0.ok gB.ok) gV.ok)
  · have he : out = ⟨badB, badB, badB, false, false⟩ := bsel_false_eq hc
    rw [he, dc_mk_ok_eq] at hok; cases hok
  · have he : out = ⟨d0, gB, gV, false, true⟩ := bsel_true_eq hc
    rw [he]
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    obtain ⟨h3, h4⟩ := band_eq_true_iff.mp h2
    obtain ⟨h5, h6⟩ := band_eq_true_iff.mp h3
    exact ht h1 h5 h6 h4

private lemma directC_bsel3_dispatch (c1 c2 c3 : Bool) (aEx tBody : DirectCOut)
    (P : DirectCOut → Prop)
    (hEx : c1 = true → c2 = true → aEx.ok = true → P aEx)
    (hBody : c1 = true → c2 = false → c3 = true → tBody.ok = true → P tBody) :
    let bad : DirectCOut := ⟨badB, badB, badB, false, false⟩
    let out : DirectCOut := bsel c1 (bsel c2 aEx (bsel c3 tBody bad)) bad
    out.ok = true → P out := by
  intro bad out hok
  cases hc1 : c1
  · have he : out = bad := bsel_false_eq hc1
    rw [he, dc_mk_ok_eq] at hok; cases hok
  · cases hc2 : c2
    · cases hc3 : c3
      · have he : out = bad := (bsel_true_eq hc1).trans ((bsel_false_eq hc2).trans (bsel_false_eq hc3))
        rw [he, dc_mk_ok_eq] at hok; cases hok
      · have he : out = tBody := (bsel_true_eq hc1).trans ((bsel_false_eq hc2).trans (bsel_true_eq hc3))
        rw [he] at hok ⊢; exact hBody hc1 hc2 hc3 hok
    · have he : out = aEx := (bsel_true_eq hc1).trans (bsel_true_eq hc2)
      rw [he] at hok ⊢; exact hEx hc1 hc2 hok

private lemma evalDirectC_k0_bound {aB bB sB sig2B sigB muB widthB bLoB deltaB tCutB : B}
    {aR bR sR bLoR δ : ℝ} (_ha_nn : 0 ≤ aR) (hab : aR < bR) (hs_pos : 0 < sR) (hδ_pos : 0 < δ)
    (hδ_eq : δ = deltaB.ubOf)
    (haB : Bmem aB aR) (hbB : Bmem bB bR) (hsB : Bmem sB sR) (hbLoB : Bmem bLoB bLoR)
    (hsig2_eq : sig2B = B.add B.one (B.sq sB))
    (hsig_eq : sigB = B.sqrt sig2B)
    (hmu_eq : muB = B.scalePow2 (B.add aB bB) (-1))
    (hw_eq : widthB = B.sub bB aB)
    (ht_eq : tCutB = B.div B.halfPiBall deltaB)
    (hk0_ok : (B.add (B.mul muB (B.sub B.one bLoB))
      (B.add (gAbB aB bB sigB).upperBall (iExpTotAbUb tCutB sig2B widthB))).upperBall.ok = true) :
    (4 / Real.pi) * ∫ t in Ioi (Real.pi / (2 * δ)),
        |K_ab aR bR t| * Real.exp (-((1 + sR ^ 2) * t ^ 2) / 2) ≤
      (iExpTotAbUb tCutB sig2B widthB).ubOf ∧
    ((aR + bR) / 2) * (1 - bLoR) +
        (G_tilde (Real.sqrt (1 + sR ^ 2)) bR - G_tilde (Real.sqrt (1 + sR ^ 2)) aR) / (bR - aR) +
        (iExpTotAbUb tCutB sig2B widthB).ubOf ≤
      (B.add (B.mul muB (B.sub B.one bLoB))
        (B.add (gAbB aB bB sigB).upperBall (iExpTotAbUb tCutB sig2B widthB))).upperBall.ubOf := by
  subst hsig2_eq hsig_eq hmu_eq hw_eq ht_eq hδ_eq
  have hsig2B : Bmem (B.add B.one (B.sq sB)) (1 + sR ^ 2) := Bmem_add Bmem_one (Bmem_sq hsB)
  have hsigB : Bmem (B.sqrt (B.add B.one (B.sq sB))) (Real.sqrt (1 + sR ^ 2)) := Bmem_sqrt hsig2B
  have hwB : Bmem (B.sub bB aB) (bR - aR) := Bmem_sub hbB haB
  have htCutB : Bmem (B.div B.halfPiBall deltaB) (Real.pi / (2 * deltaB.ubOf)) := by
    have h := Bmem_div Bmem_halfPiBall (Bmem_ubOf deltaB)
    rwa [show Real.pi / 2 / deltaB.ubOf = Real.pi / (2 * deltaB.ubOf) by ring] at h
  obtain ⟨_, hgi_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hk0_ok)
  obtain ⟨hgAb_ok, hiExp_ok⟩ := B_add_ok_parts hgi_ok
  have hIexp := BUb_iExpTotAbUb (div_pos Real.pi_pos (mul_pos zero_lt_two hδ_pos))
    (add_pos zero_lt_one (sq_pos_of_pos hs_pos)) hab (BLb_of_Bmem htCutB)
    (BLb_of_Bmem hsig2B) (BLb_of_Bmem hwB) hiExp_ok
  have hgAb := B_upperBall_ge (Bmem_gAbB haB hbB hsigB) hgAb_ok
  have h1 := B_upperBall_ge (Bmem_add
    (Bmem_mul (Bmem_half_r (Bmem_add haB hbB)) (Bmem_sub Bmem_one hbLoB))
    (Bmem_add (Bmem_ubOf (gAbB aB bB _).upperBall) (Bmem_ubOf _))) hk0_ok
  refine ⟨hIexp, ?_⟩
  rw [add_assoc]
  exact (add_le_add le_rfl (add_le_add hgAb le_rfl)).trans h1

private lemma evalDirectC_cMax_bound {aB bB sB widthB deltaB : B}
    {aR bR sR : ℝ} {nPanels nK : ℕ} {useCubic : Bool}
    (ha_nn : 0 ≤ aR) (hab : aR < bR) (hs_nn : 0 ≤ sR)
    (haB : Bmem aB aR) (hbB : Bmem bB bR) (hsB : Bmem sB sR) (hwB : Bmem widthB (bR - aR))
    (hcMax_ok : (B.add (iBodyAbUb deltaB aB bB sB nPanels)
      (bsel useCubic (bestUb (iCosCubicUb deltaB sB widthB nK) (iCosIntervalUb B.zero deltaB sB nK))
        (iCosIntervalUb B.zero deltaB sB nK))).upperBall.ok = true) :
    let mBody := iBodyAbUb deltaB aB bB sB nPanels
    let mCos2 := iCosIntervalUb B.zero deltaB sB nK
    let mCos := bsel useCubic (bestUb (iCosCubicUb deltaB sB widthB nK) mCos2) mCos2
    let cMax := (B.add mBody mCos).upperBall
    (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * deltaB.ubOf)),
        max (K_ab aR bR t) 0 * Real.exp (-((1 + sR ^ 2) * t ^ 2) / 2) *
          (t ^ 4 / 12 + deltaB.ubOf ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * deltaB.ubOf ^ 4 * t ^ 8) ≤
      cMax.ubOf - mCos.ubOf ∧
    ∀ u : ℝ, 0 < u → u ≤ deltaB.ubOf →
      min (I_cos u sR / u ^ 4) (I_cos_cubic u sR (bR - aR) / u ^ 4) ≤ mCos.ubOf := by
  intro mBody mCos2 mCos cMax
  obtain ⟨hmBody_ok, hmCos_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hcMax_ok)
  have hMbody := BUb_iBodyAbUb ha_nn hab hs_nn haB hbB hsB nPanels hmBody_ok
  have hsum := B_upperBall_ge (Bmem_add (Bmem_ubOf mBody) (Bmem_ubOf mCos)) hcMax_ok
  refine ⟨hMbody.trans (le_sub_iff_add_le.mpr hsum), fun u hu0 huδ => ?_⟩
  have h2 : BUb mCos2 (I_cos u sR / u ^ 4) :=
    BUb_iCosIntervalUb hu0 (fun _ => by rw [B.zero_exact.2.1]; exact hu0)
      (fun _ => huδ) (BLb_of_Bmem hsB) nK
  refine BUb_bsel (fun _ => ?_) (fun _ => ?_) hmCos_ok
  · exact BUb_bestUb (BUb_mono (min_le_right _ _)
      (BUb_iCosCubicUb hu0 (fun _ => huδ) (BLb_of_Bmem hsB) (BLb_of_Bmem hwB) nK))
      (BUb_mono (min_le_left _ _) h2)
  · exact BUb_mono (min_le_left _ _) h2

private lemma evalDirectC_algebra {aR bR sR bLoR k0R iExpR mCosR cMaxR β v S4c : ℝ}
    (hv_pos : 0 < v) (hcMax_pos : 0 < cMaxR)
    (hk0_ge : (aR + bR) / 2 * (1 - bLoR) +
        (G_tilde (Real.sqrt (1 + sR ^ 2)) bR - G_tilde (Real.sqrt (1 + sR ^ 2)) aR) / (bR - aR) +
        iExpR ≤ k0R)
    (hpt : (Real.sqrt v - (aR + bR) / 2 * (1 - β) -
        (G_tilde (Real.sqrt (1 + sR ^ 2)) bR - G_tilde (Real.sqrt (1 + sR ^ 2)) aR) / (bR - aR) -
        iExpR) / ((cMaxR - mCosR) + mCosR) ≤ S4c / v ^ 2) :
    Real.sqrt v - k0R + (aR + bR) / 2 * (β - bLoR) ≤ cMaxR * (S4c / v ^ 2) ∧
    (2 / cMaxR) * (fPow52 k0R v + (aR + bR) / 2 * v ^ 2 * (β - bLoR)) ≤ 2 * S4c := by
  rw [sub_add_cancel] at hpt
  have hS4_exact : Real.sqrt v - (aR + bR) / 2 * (1 - β) -
      (G_tilde (Real.sqrt (1 + sR ^ 2)) bR - G_tilde (Real.sqrt (1 + sR ^ 2)) aR) / (bR - aR) -
      iExpR ≤ cMaxR * (S4c / v ^ 2) := by
    have h := (div_le_iff₀ hcMax_pos).mp hpt
    rwa [mul_comm (S4c / v ^ 2) cMaxR] at h
  have hS4_k0 : Real.sqrt v - k0R + (aR + bR) / 2 * (β - bLoR) ≤ cMaxR * (S4c / v ^ 2) := by
    have h1 : Real.sqrt v - k0R + (aR + bR) / 2 * (β - bLoR) ≤
        Real.sqrt v - (aR + bR) / 2 * (1 - β) -
          (G_tilde (Real.sqrt (1 + sR ^ 2)) bR - G_tilde (Real.sqrt (1 + sR ^ 2)) aR) / (bR - aR) -
          iExpR := by
      have h := add_le_add (sub_le_sub_left hk0_ge (Real.sqrt v))
        (le_refl ((aR + bR) / 2 * (β - bLoR)))
      linarith
    exact h1.trans hS4_exact
  refine ⟨hS4_k0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hS4_k0 (sq_nonneg v)
  have h2 : v ^ 2 * (cMaxR * (S4c / v ^ 2)) = cMaxR * S4c := by field_simp [hv_pos.ne']
  have h3 : v ^ 2 * (Real.sqrt v - k0R + (aR + bR) / 2 * (β - bLoR)) =
      fPow52 k0R v + (aR + bR) / 2 * v ^ 2 * (β - bLoR) := by unfold fPow52; ring
  rw [h2, h3] at h1
  have h4 := div_le_div_of_nonneg_right h1 hcMax_pos.le
  rw [mul_div_cancel_left₀ _ hcMax_pos.ne'] at h4
  have h5 : (2 / cMaxR) * (fPow52 k0R v + (aR + bR) / 2 * v ^ 2 * (β - bLoR)) =
      2 * ((fPow52 k0R v + (aR + bR) / 2 * v ^ 2 * (β - bLoR)) / cMaxR) := by ring
  rw [h5]; exact mul_le_mul_of_nonneg_left h4 zero_le_two

private lemma evalDirectC_s4_le_delta_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoR bHiR vLoR δ : ℝ}
    (hBhi : S.β ≤ bHiR) (hBlo : bLoR ≤ S.β) (hVlo : vLoR ≤ S.v) (hVlo_pos : 0 < vLoR)
    (hmin_pos : 0 ≤ min bHiR (1 - bLoR))
    (hδ_ge : min bHiR (1 - bLoR) / Real.sqrt vLoR ≤ δ) :
    S.S4c / S.v ^ 2 ≤ δ ^ 2 := by
  have hv_pos : 0 < S.v := hVlo_pos.trans_le hVlo
  have hcap : ∀ j : ι, S.a j ^ 2 ≤ (min bHiR (1 - bLoR)) ^ 2 := fun j =>
    pow_le_pow_left₀ (S.a_nonneg j) (le_min ((S.a_le_β j).trans hBhi)
      ((direct_c_cap_le_one_sub S j).trans (by linarith))) 2
  have hs4 : S.S4c ≤ (min bHiR (1 - bLoR)) ^ 2 * S.v := by
    unfold FourierSection.S4c FourierSection.v pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      calc S.a j ^ 4 = S.a j ^ 2 * S.a j ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcap j) (sq_nonneg _)
  have h1 : S.S4c / S.v ^ 2 ≤ (min bHiR (1 - bLoR)) ^ 2 / S.v := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hv_pos) hv_pos]
    have hmul := mul_le_mul_of_nonneg_right hs4 hv_pos.le
    linarith [show (min bHiR (1 - bLoR)) ^ 2 * S.v * S.v =
      (min bHiR (1 - bLoR)) ^ 2 * S.v ^ 2 by ring]
  have h2 : (min bHiR (1 - bLoR)) ^ 2 / S.v ≤ (min bHiR (1 - bLoR) / Real.sqrt vLoR) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hVlo_pos.le]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hVlo_pos hVlo
  exact h1.trans (h2.trans (pow_le_pow_left₀ (div_nonneg hmin_pos (Real.sqrt_nonneg _)) hδ_ge 2))

private lemma evalDirectC_mid_ineqs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoR bHiR vLoR aR bR sR δ k0R iExpR mCosR cMaxR : ℝ}
    (hBlo : bLoR ≤ S.β) (hBhi : S.β ≤ bHiR) (hVlo : vLoR ≤ S.v)
    (hVlo_pos : 0 < vLoR) (hbHi_nn : 0 ≤ bHiR)
    (ha_nn : 0 ≤ aR) (hab : aR < bR) (hs_pos : 0 < sR)
    (hmin_nn : 0 ≤ min bHiR (1 - bLoR))
    (hδ_ge : min bHiR (1 - bLoR) / Real.sqrt vLoR ≤ δ) (hδ_pos : 0 < δ)
    (hcMax_pos : 0 < cMaxR)
    (hIexp_ub : (4 / Real.pi) * ∫ t in Ioi (Real.pi / (2 * δ)),
        |K_ab aR bR t| * Real.exp (-((1 + sR ^ 2) * t ^ 2) / 2) ≤ iExpR)
    (hk0_ge : (aR + bR) / 2 * (1 - bLoR) +
        (G_tilde (Real.sqrt (1 + sR ^ 2)) bR - G_tilde (Real.sqrt (1 + sR ^ 2)) aR) / (bR - aR) +
        iExpR ≤ k0R)
    (hMbody_ub' : (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * δ)),
        max (K_ab aR bR t) 0 * Real.exp (-((1 + sR ^ 2) * t ^ 2) / 2) *
          (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8) ≤
        cMaxR - mCosR)
    (hMcos_ub : ∀ u : ℝ, 0 < u → u ≤ δ →
        min (I_cos u sR / u ^ 4) (I_cos_cubic u sR (bR - aR) / u ^ 4) ≤ mCosR) :
    (Real.sqrt S.v - k0R + (aR + bR) / 2 * (S.β - bLoR) ≤ cMaxR * (S.S4c / S.v ^ 2)) ∧
    ((2 / cMaxR) * (fPow52 k0R S.v + (aR + bR) / 2 * S.v ^ 2 * (S.β - bLoR)) ≤ 2 * S.S4c) ∧
    (S.S4c / S.v ^ 2 ≤ δ ^ 2) := by
  have hv_pos : 0 < S.v := hVlo_pos.trans_le hVlo
  have hsum_eq : (cMaxR - mCosR) + mCosR = cMaxR := sub_add_cancel _ _
  have hδ_at_S : min bHiR (1 - S.β) / Real.sqrt S.v ≤ δ := by
    have hnum : min bHiR (1 - S.β) ≤ min bHiR (1 - bLoR) := min_le_min_left _ (by linarith)
    have hnum_nn : 0 ≤ min bHiR (1 - S.β) := le_min hbHi_nn (by linarith [S.β_le_one])
    calc min bHiR (1 - S.β) / Real.sqrt S.v
        ≤ min bHiR (1 - S.β) / Real.sqrt vLoR :=
          div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr hVlo_pos) (Real.sqrt_le_sqrt hVlo)
      _ ≤ min bHiR (1 - bLoR) / Real.sqrt vLoR :=
          div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ ≤ δ := hδ_ge
  have hpt := (direct_c_S4_lower_bound S (B_lo := S.β) (B_hi := bHiR) (V_lo := S.v)
    le_rfl hBhi hv_pos le_rfl ha_nn hab hδ_pos hs_pos hδ_at_S
    hIexp_ub hMbody_ub' hMcos_ub (by rw [hsum_eq]; exact hcMax_pos)).1
  have ⟨h1, h2⟩ := evalDirectC_algebra hv_pos hcMax_pos hk0_ge hpt
  exact ⟨h1, h2, evalDirectC_s4_le_delta_sq S hBhi hBlo hVlo hVlo_pos hmin_nn hδ_ge⟩

private lemma evalDirectC_ex0_contra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ : QPair}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hBhi : S.β ≤ ratReal bHiQ) (hBlo : ratReal bLoQ ≤ S.β)
    (hv_pos : 0 < S.v)
    (ha0 : qLe (qMin bHiQ (qSub qOne bLoQ)) qZero = true) : False := by
  have hamax_eq : ratReal (qMin bHiQ (qSub qOne bLoQ)) = min (ratReal bHiQ) (1 - ratReal bLoQ) := by
    rw [ratReal_min hbHi_ok (qOk_sub qOk_one hbLo_ok), ratReal_sub qOk_one hbLo_ok, ratReal_one]
  have hamax_le0 : min (ratReal bHiQ) (1 - ratReal bLoQ) ≤ 0 := by
    have h := (qLe_sound ha0).2.2; rwa [hamax_eq, ratReal_zero] at h
  have hzero : S.v = 0 := by
    unfold FourierSection.v
    refine Finset.sum_eq_zero fun j _ => ?_
    have hle : S.a j ≤ 0 := (le_min ((S.a_le_β j).trans hBhi)
      ((direct_c_cap_le_one_sub S j).trans (by linarith))).trans hamax_le0
    simp [le_antisymm hle (S.a_nonneg j)]
  linarith

private lemma evalDirectC_inner_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ : QPair} {c : DirectCCert}
    (vLoB svlB muB deltaB k0B lhsB cMaxB : B) {iExpR mCosR : ℝ}
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ) (hVlo : ratReal vLoQ ≤ S.v)
    (hVlo_pos : 0 < ratReal vLoQ) (hbHi_nn : 0 ≤ ratReal bHiQ)
    (ha_nn : 0 ≤ ratReal c.a) (hab : ratReal c.a < ratReal c.b) (hs_pos : 0 < ratReal c.s)
    (hmin_nn : 0 ≤ min (ratReal bHiQ) (1 - ratReal bLoQ))
    (hδ_ge : min (ratReal bHiQ) (1 - ratReal bLoQ) / Real.sqrt (ratReal vLoQ) ≤ deltaB.ubOf)
    (hδ_pos : 0 < deltaB.ubOf)
    (hvLoB : Bmem vLoB (ratReal vLoQ)) (hsvlB : Bmem svlB (Real.sqrt (ratReal vLoQ)))
    (hmuB : Bmem muB ((ratReal c.a + ratReal c.b) / 2))
    (hcMax_pos : 0 < cMaxB.ubOf) (hlhs_le : lhsB.lbOf ≤ Real.sqrt (ratReal vLoQ) - k0B.ubOf)
    (hIexp_ub : (4 / Real.pi) * ∫ t in Ioi (Real.pi / (2 * deltaB.ubOf)),
        |K_ab (ratReal c.a) (ratReal c.b) t| *
          Real.exp (-((1 + ratReal c.s ^ 2) * t ^ 2) / 2) ≤ iExpR)
    (hk0_ge : (ratReal c.a + ratReal c.b) / 2 * (1 - ratReal bLoQ) +
        (G_tilde (Real.sqrt (1 + ratReal c.s ^ 2)) (ratReal c.b) -
          G_tilde (Real.sqrt (1 + ratReal c.s ^ 2)) (ratReal c.a)) / (ratReal c.b - ratReal c.a) +
        iExpR ≤ k0B.ubOf)
    (hMbody_ub' : (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * deltaB.ubOf)),
        max (K_ab (ratReal c.a) (ratReal c.b) t) 0 *
          Real.exp (-((1 + ratReal c.s ^ 2) * t ^ 2) / 2) *
          (t ^ 4 / 12 + deltaB.ubOf ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * deltaB.ubOf ^ 4 * t ^ 8) ≤
        cMaxB.ubOf - mCosR)
    (hMcos_ub : ∀ u : ℝ, 0 < u → u ≤ deltaB.ubOf →
        min (I_cos u (ratReal c.s) / u ^ 4)
            (I_cos_cubic u (ratReal c.s) (ratReal c.b - ratReal c.a) / u ^ 4) ≤ mCosR)
    (q15B q5B : B) (hq15 : Bmem q15B (15 / 4 : ℝ)) (hq5 : Bmem q5B (5 / 2 : ℝ))
    (htb_ok : (directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B).ok = true) :
    dcSpec (ratReal bLoQ) (ratReal vLoQ) S.β S.v S.S4c
      (directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B) := by
  have ⟨hS4_k0, hS4_2, hs4_le⟩ := evalDirectC_mid_ineqs S
    hBlo hBhi hVlo hVlo_pos hbHi_nn ha_nn hab hs_pos hmin_nn hδ_ge hδ_pos
    hcMax_pos hIexp_ub hk0_ge hMbody_ub' hMcos_ub
  exact evalDirectC_inner_aux hBlo hVlo hVlo_pos hvLoB hsvlB hmuB hq15 hq5
    (div_nonneg (add_nonneg ha_nn (ha_nn.trans hab.le)) zero_le_two)
    hcMax_pos hlhs_le hS4_k0 hS4_2 hs4_le htb_ok

private lemma evalDirectC_k0_wrap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ : QPair} {c : DirectCCert}
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ) (hVlo : ratReal vLoQ ≤ S.v)
    (hv : band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
      (band (band (qPos vLoQ) (qNonneg c.a))
        (band (qLt c.a c.b) (band (qPos c.s) (band (Nat.blt 0 c.nPanels) (Nat.blt 0 c.nK))))) = true)
    (ha0 : qLe (qMin bHiQ (qSub qOne bLoQ)) qZero = false)
    (bLoB vLoB amaxB aB bB sB svlB deltaB muB widthB sig2B sigB tCutB gAbB' iExpB k0B lhsB mBodyB mCos2B mCosB cMaxB : B)
    (hb : bLoB = qToB bLoQ) (hvB : vLoB = qToB vLoQ) (haM : amaxB = qToB (qMin bHiQ (qSub qOne bLoQ)))
    (haE : aB = qToB c.a) (hbE : bB = qToB c.b) (hsE : sB = qToB c.s)
    (hsv : svlB = B.sqrt vLoB) (hde : deltaB = (B.div amaxB svlB).upperBall)
    (hmu : muB = B.scalePow2 (B.add aB bB) (-1)) (hw : widthB = B.sub bB aB)
    (hs2 : sig2B = B.add B.one (B.sq sB)) (hsg : sigB = B.sqrt sig2B)
    (htc : tCutB = B.div B.halfPiBall deltaB) (hg : gAbB' = (gAbB aB bB sigB).upperBall)
    (hie : iExpB = iExpTotAbUb tCutB sig2B widthB)
    (hk0 : k0B = (B.add (B.mul muB (B.sub B.one bLoB)) (B.add gAbB' iExpB)).upperBall)
    (hlh : lhsB = (B.sub svlB k0B).lowerBall)
    (hmb : mBodyB = iBodyAbUb deltaB aB bB sB c.nPanels)
    (hmc2 : mCos2B = iCosIntervalUb B.zero deltaB sB c.nK)
    (hmc : mCosB = bsel c.useCubic (bestUb (iCosCubicUb deltaB sB widthB c.nK) mCos2B) mCos2B)
    (hcm : cMaxB = (B.add mBodyB mCosB).upperBall)
    (q15B q5B : B) (hq15 : Bmem q15B (15 / 4 : ℝ)) (hq5 : Bmem q5B (5 / 2 : ℝ))
    (hcok : band (band (band deltaB.ok k0B.ok) (band lhsB.ok cMaxB.ok)) (B.pos cMaxB) = true)
    (htb_ok : (directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B).ok = true) :
    dcSpec (ratReal bLoQ) (ratReal vLoQ) S.β S.v S.S4c
      (directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15B q5B) := by
  obtain ⟨hB_ok, hR_ok⟩ := band_eq_true_iff.mp hv
  obtain ⟨hbLo_nn_b, hB_le1⟩ := band_eq_true_iff.mp hB_ok
  obtain ⟨hbLe_b, _⟩ := band_eq_true_iff.mp hB_le1
  obtain ⟨hva, hcs⟩ := band_eq_true_iff.mp hR_ok
  obtain ⟨hvLo_pos_b, ha_nn_b⟩ := band_eq_true_iff.mp hva
  obtain ⟨hab_b, hs_n⟩ := band_eq_true_iff.mp hcs
  obtain ⟨hs_pos_b, _⟩ := band_eq_true_iff.mp hs_n
  have ⟨hbLo_ok, hbLo_nn⟩ := qNonneg_sound hbLo_nn_b
  have ⟨_, hbHi_ok, hbLe⟩ := qLe_sound hbLe_b
  have hbHi_nn : 0 ≤ ratReal bHiQ := hbLo_nn.trans hbLe
  have ⟨_, hVlo_pos⟩ := qPos_sound hvLo_pos_b
  have ⟨_, ha_nn⟩ := qNonneg_sound ha_nn_b
  have ⟨_, _, hab⟩ := qLt_sound hab_b
  have ⟨_, hs_pos⟩ := qPos_sound hs_pos_b
  have hamax_ok : qOk (qMin bHiQ (qSub qOne bLoQ)) = true :=
    qOk_min hbHi_ok (qOk_sub qOk_one hbLo_ok)
  have hamax_eq : ratReal (qMin bHiQ (qSub qOne bLoQ)) = min (ratReal bHiQ) (1 - ratReal bLoQ) := by
    rw [ratReal_min hbHi_ok (qOk_sub qOk_one hbLo_ok), ratReal_sub qOk_one hbLo_ok, ratReal_one]
  have hmin_pos : 0 < min (ratReal bHiQ) (1 - ratReal bLoQ) := by
    have h := qLe_false_gt hamax_ok qOk_zero ha0; rwa [hamax_eq, ratReal_zero] at h
  obtain ⟨hck1, hcMax_pos_b⟩ := band_eq_true_iff.mp hcok
  obtain ⟨hck11, hck12⟩ := band_eq_true_iff.mp hck1
  obtain ⟨hd_ok, hk0_ok⟩ := band_eq_true_iff.mp hck11
  obtain ⟨hlhs_ok, hcMax_ok⟩ := band_eq_true_iff.mp hck12
  have hbLoB : Bmem bLoB (ratReal bLoQ) := hb ▸ Bmem_qToB bLoQ
  have hvLoB : Bmem vLoB (ratReal vLoQ) := hvB ▸ Bmem_qToB vLoQ
  have hamaxB : Bmem amaxB (ratReal (qMin bHiQ (qSub qOne bLoQ))) := haM ▸ Bmem_qToB _
  have hsvlB : Bmem svlB (Real.sqrt (ratReal vLoQ)) := hsv ▸ Bmem_sqrt hvLoB
  have haB : Bmem aB (ratReal c.a) := haE ▸ Bmem_qToB c.a
  have hbB : Bmem bB (ratReal c.b) := hbE ▸ Bmem_qToB c.b
  have hsB : Bmem sB (ratReal c.s) := hsE ▸ Bmem_qToB c.s
  have hmuB : Bmem muB ((ratReal c.a + ratReal c.b) / 2) := hmu ▸ Bmem_half_r (Bmem_add haB hbB)
  have hδ_ge : min (ratReal bHiQ) (1 - ratReal bLoQ) / Real.sqrt (ratReal vLoQ) ≤ deltaB.ubOf := by
    rw [← hamax_eq, hde]; exact B_upperBall_ge (Bmem_div hamaxB hsvlB) (hde ▸ hd_ok)
  have hδ_pos : 0 < deltaB.ubOf := lt_of_lt_of_le (div_pos hmin_pos (Real.sqrt_pos.mpr hVlo_pos)) hδ_ge
  have hk0_eq : k0B = (B.add (B.mul muB (B.sub B.one bLoB)) (B.add (gAbB aB bB sigB).upperBall (iExpTotAbUb tCutB sig2B widthB))).upperBall := by
    rw [hk0, hg, hie]
  have ⟨hIexp_ub, hk0_ge_raw⟩ := evalDirectC_k0_bound ha_nn hab hs_pos hδ_pos rfl
    haB hbB hsB hbLoB hs2 hsg hmu hw htc (hk0_eq ▸ hk0_ok)
  have ⟨hMbody_ub', hMcos_ub⟩ := evalDirectC_cMax_bound (deltaB := deltaB)
    (nPanels := c.nPanels) (nK := c.nK) (useCubic := c.useCubic)
    ha_nn hab hs_pos.le haB hbB hsB (hw ▸ Bmem_sub hbB haB) (by rw [hcm, hmb, hmc, hmc2] at hcMax_ok; exact hcMax_ok)
  have hIexp_ub' : (4 / Real.pi) * ∫ t in Ioi (Real.pi / (2 * deltaB.ubOf)),
      |K_ab (ratReal c.a) (ratReal c.b) t| * Real.exp (-((1 + ratReal c.s ^ 2) * t ^ 2) / 2) ≤ iExpB.ubOf := by
    rw [hie]; exact hIexp_ub
  have hk0_ge' : (ratReal c.a + ratReal c.b) / 2 * (1 - ratReal bLoQ) +
      (G_tilde (Real.sqrt (1 + ratReal c.s ^ 2)) (ratReal c.b) -
        G_tilde (Real.sqrt (1 + ratReal c.s ^ 2)) (ratReal c.a)) / (ratReal c.b - ratReal c.a) +
      iExpB.ubOf ≤ k0B.ubOf := by
    rw [← hk0_eq, ← hie] at hk0_ge_raw; exact hk0_ge_raw
  have hcm_eq : cMaxB = (B.add (iBodyAbUb deltaB aB bB sB c.nPanels)
      (bsel c.useCubic (bestUb (iCosCubicUb deltaB sB widthB c.nK) (iCosIntervalUb B.zero deltaB sB c.nK))
        (iCosIntervalUb B.zero deltaB sB c.nK))).upperBall := by
    rw [hcm, hmb, hmc, hmc2]
  have hmc_eq : mCosB = bsel c.useCubic (bestUb (iCosCubicUb deltaB sB widthB c.nK) (iCosIntervalUb B.zero deltaB sB c.nK))
      (iCosIntervalUb B.zero deltaB sB c.nK) := by
    rw [hmc, hmc2]
  have hMbody_ub'' : (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * deltaB.ubOf)),
      max (K_ab (ratReal c.a) (ratReal c.b) t) 0 * Real.exp (-((1 + ratReal c.s ^ 2) * t ^ 2) / 2) *
        (t ^ 4 / 12 + deltaB.ubOf ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * deltaB.ubOf ^ 4 * t ^ 8) ≤
      cMaxB.ubOf - mCosB.ubOf := by
    rw [hcm_eq, hmc_eq]; exact hMbody_ub'
  have hMcos_ub'' : ∀ u : ℝ, 0 < u → u ≤ deltaB.ubOf →
      min (I_cos u (ratReal c.s) / u ^ 4) (I_cos_cubic u (ratReal c.s) (ratReal c.b - ratReal c.a) / u ^ 4) ≤ mCosB.ubOf := by
    rw [hmc_eq]; exact hMcos_ub
  have hcMax_pos : 0 < cMaxB.ubOf := (B_pos_ok hcMax_pos_b).2.trans_le (B_lbOf_le_ubOf cMaxB)
  have hlhs_le : lhsB.lbOf ≤ Real.sqrt (ratReal vLoQ) - k0B.ubOf := by
    rw [hlh]; exact B_lowerBall_le (Bmem_sub hsvlB (Bmem_ubOf k0B)) (hlh ▸ hlhs_ok)
  exact evalDirectC_inner_core S vLoB svlB muB deltaB k0B lhsB cMaxB
    (iExpR := iExpB.ubOf) (mCosR := mCosB.ubOf)
    hBlo hBhi hVlo hVlo_pos hbHi_nn ha_nn hab hs_pos hmin_pos.le hδ_ge hδ_pos
    hvLoB hsvlB hmuB hcMax_pos hlhs_le hIexp_ub' hk0_ge' hMbody_ub'' hMcos_ub''
    q15B q5B hq15 hq5 htb_ok

private lemma evalDirectC_eq_bsel (bLoQ bHiQ vLoQ : QPair) (c : DirectCCert) :
    evalDirectC bLoQ bHiQ vLoQ c =
      (let okIn := band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
        (band (band (qPos vLoQ) (qNonneg c.a))
          (band (qLt c.a c.b) (band (qPos c.s) (band (Nat.blt 0 c.nPanels) (Nat.blt 0 c.nK)))))
       let amaxQ := qMin bHiQ (qSub qOne bLoQ)
       let bLoB := qToB bLoQ; let vLoB := qToB vLoQ; let amaxB := qToB amaxQ
       let svlB := B.sqrt vLoB
       let deltaB := (B.div amaxB svlB).upperBall
       let aB := qToB c.a; let bB := qToB c.b; let sB := qToB c.s
       let sig2B := B.add B.one (B.sq sB); let sigB := B.sqrt sig2B
       let muB := B.scalePow2 (B.add aB bB) (-1); let widthB := B.sub bB aB
       let tCutB := B.div B.halfPiBall deltaB
       let gAbB' := (gAbB aB bB sigB).upperBall
       let iExpB := iExpTotAbUb tCutB sig2B widthB
       let k0B := (B.add (B.mul muB (B.sub B.one bLoB)) (B.add gAbB' iExpB)).upperBall
       let lhsB := (B.sub svlB k0B).lowerBall
       let mBodyB := iBodyAbUb deltaB aB bB sB c.nPanels
       let mCos2B := iCosIntervalUb B.zero deltaB sB c.nK
       let mCosB := bsel c.useCubic (bestUb (iCosCubicUb deltaB sB widthB c.nK) mCos2B) mCos2B
       let cMaxB := (B.add mBodyB mCosB).upperBall
       let cOk := band (band (band deltaB.ok k0B.ok) (band lhsB.ok cMaxB.ok)) (B.pos cMaxB)
       let tBody := directCBodyB vLoB svlB muB deltaB k0B lhsB cMaxB q15_4B q5_2B
       bsel okIn (bsel (qLe amaxQ qZero) ⟨B.zero, B.zero, B.zero, true, true⟩
         (bsel cOk tBody ⟨badB, badB, badB, false, false⟩))
         ⟨badB, badB, badB, false, false⟩) := rfl

private lemma evalDirectC_sound_dcSpec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ : QPair} {c : DirectCCert}
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ) (hVlo : ratReal vLoQ ≤ S.v)
    (hok : (evalDirectC bLoQ bHiQ vLoQ c).ok = true) :
    dcSpec (ratReal bLoQ) (ratReal vLoQ) S.β S.v S.S4c (evalDirectC bLoQ bHiQ vLoQ c) := by
  rw [evalDirectC_eq_bsel] at hok ⊢
  dsimp only at hok ⊢
  refine directC_bsel3_dispatch _ _ _ _ _ (dcSpec (ratReal bLoQ) (ratReal vLoQ) S.β S.v S.S4c)
    (fun hv ha0 _ => by
      unfold dcSpec
      rw [dc_mk_ex_eq, if_pos rfl]
      obtain ⟨hB_ok, hR_ok⟩ := band_eq_true_iff.mp hv
      obtain ⟨hbLo_nn_b, hB_le1⟩ := band_eq_true_iff.mp hB_ok
      obtain ⟨hbLe_b, _⟩ := band_eq_true_iff.mp hB_le1
      obtain ⟨hva, _⟩ := band_eq_true_iff.mp hR_ok
      obtain ⟨hvLo_pos_b, _⟩ := band_eq_true_iff.mp hva
      exact evalDirectC_ex0_contra S (qNonneg_sound hbLo_nn_b).1 (qLe_sound hbLe_b).2.1
        hBhi hBlo ((qPos_sound hvLo_pos_b).2.trans_le hVlo) ha0)
    (fun hv ha0 hcok htb_ok =>
      evalDirectC_k0_wrap S hBlo hBhi hVlo hv ha0
        (qToB bLoQ) (qToB vLoQ) (qToB (qMin bHiQ (qSub qOne bLoQ)))
        (qToB c.a) (qToB c.b) (qToB c.s)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        q15_4B q5_2B Bmem_q15_4B Bmem_q5_2B hcok htb_ok)
    hok

theorem evalDirectC_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ : QPair} {c : DirectCCert}
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ) (hVlo : ratReal vLoQ ≤ S.v) :
    let out := evalDirectC bLoQ bHiQ vLoQ c
    out.ok = true →
      if out.excluded = true then False
      else
        out.d0Lb.ok = true ∧ out.gBLb.ok = true ∧ out.gVLb.ok = true ∧
        out.d0Lb.lbOf + out.gBLb.lbOf * (S.β - ratReal bLoQ) +
          out.gVLb.lbOf * (S.v - ratReal vLoQ) ≤ 2 * S.S4c ∧
        out.d0Lb.lbOf ≤ 2 * S.S4c :=
  fun hok => evalDirectC_sound_dcSpec S hBlo hBhi hVlo hok

/-! ## 3. `S4Lagrange` (`checkS4SideExcl`, `evalS4SideSecant`, `evalS4Direct`) -/

/-- Generic `S4Lagrange` side exclusion (`checkS4SideExcl`). -/
theorem checkS4SideExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {bLoB vMinB amaxB : B} {spec : S4ModelSpec}
    (a : ι → ℝ) {β : ℝ} (hβ_lo : BLb bLoB β) (hv_lo : BLb vMinB (∑ j : ι, a j ^ 2))
    (hcap : ∀ j : ι, |a j| ≤ amaxB.ubOf)
    (hnp : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, a j ^ 2 →
      Real.sqrt (∑ j : ι, a j ^ 2) ≤ (1 - β) * μ +
        E (fun z => Phi2pt μ Δ τ (radSum a z / Real.sqrt (∑ j : ι, a j ^ 2))))
    (hchk : checkS4SideExcl bLoB vMinB amaxB spec = true) :
    False := by
  unfold checkS4SideExcl at hchk
  cases hc : band (band (B.pos vMinB) (B.pos amaxB)) (B.nonneg bLoB)
  · rw [bsel_false_eq hc] at hchk; cases hchk
  · rw [bsel_true_eq hc] at hchk
    obtain ⟨hm_ok, hlt⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hc1, _⟩ := band_eq_true_iff.mp hc
    obtain ⟨hpv, hpa⟩ := band_eq_true_iff.mp hc1
    obtain ⟨hv_ok, hvMin_pos⟩ := B_pos_ok hpv
    obtain ⟨_, haMin_pos⟩ := B_pos_ok hpa
    set v := ∑ j : ι, a j ^ 2
    have hv_ge : vMinB.lbOf ≤ v := hv_lo hv_ok
    have hv_pos : 0 < v := hvMin_pos.trans_le hv_ge
    set dHi := (B.div amaxB (B.sqrt vMinB)).upperBall
    set sCap := (B.sq dHi).upperBall
    set m := buildS4Model dHi spec.mu spec.delta spec.tau spec.nBody (qToB spec.tCap) spec.t0 spec.panels
    obtain ⟨lamR, _, hμ_nn, hτ_pos, _, _, _, hmBody_nn, htm_info, hgHi_ub, hFcap⟩ :=
      buildS4Model_sound hm_ok
    have hsCap_ok : sCap.ok = true := by
      have hlt_l := (B_lt_ok hlt).1
      unfold evalFcapUb at hlt_l
      cases h : band m.ok (B.nonneg sCap)
      · rw [bsel_false_eq h] at hlt_l; cases hlt_l
      · exact (B_nonneg_ok (band_eq_true_iff.mp h).2).1
    have hd_ok : dHi.ok = true := B_sq_ok_mp' (B_upperBall_ok_mp' hsCap_ok)
    have hsqrt_vMin : Bmem (B.sqrt vMinB) (Real.sqrt vMinB.lbOf) := Bmem_sqrt (Bmem_lbOf vMinB)
    have hamax_le_d : amaxB.ubOf / Real.sqrt vMinB.lbOf ≤ dHi.ubOf :=
      B_upperBall_ge (Bmem_div (Bmem_ubOf amaxB) hsqrt_vMin) hd_ok
    let u : ι → ℝ := fun j => a j / Real.sqrt v
    have hnorm : ∑ j : ι, u j ^ 2 = 1 := by
      have : ∑ j : ι, u j ^ 2 = (∑ j : ι, a j ^ 2) / v := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by
          dsimp [u]; rw [div_pow, Real.sq_sqrt hv_pos.le]
      rw [this]; exact div_self hv_pos.ne'
    have hucap : ∀ j, |u j| ≤ dHi.ubOf := fun j => by
      dsimp [u]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
      calc |a j| / Real.sqrt v ≤ amaxB.ubOf / Real.sqrt v :=
            div_le_div_of_nonneg_right (hcap j) (Real.sqrt_nonneg _)
        _ ≤ amaxB.ubOf / Real.sqrt vMinB.lbOf :=
            div_le_div_of_nonneg_left (haMin_pos.le.trans (B_lbOf_le_ubOf amaxB))
              (Real.sqrt_pos.mpr hvMin_pos) (Real.sqrt_le_sqrt hv_ge)
        _ ≤ dHi.ubOf := hamax_le_d
    have hS_le_cap : ∑ j : ι, u j ^ 4 ≤ sCap.ubOf := by
      have h1 : ∑ j : ι, u j ^ 4 ≤ dHi.ubOf ^ 2 := by
        calc ∑ j : ι, u j ^ 4 = ∑ j : ι, u j ^ 2 * u j ^ 2 :=
              Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : ι, dHi.ubOf ^ 2 * u j ^ 2 := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right
                (by rw [← sq_abs (u j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hucap j) 2) (sq_nonneg _)
          _ = dHi.ubOf ^ 2 * ∑ j : ι, u j ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = dHi.ubOf ^ 2 := by rw [hnorm, mul_one]
      exact h1.trans (B_upperBall_ge (Bmem_sq (Bmem_ubOf dHi)) hsCap_ok)
    have hsCap_nn : 0 ≤ sCap.ubOf := (Finset.sum_nonneg fun j _ => by positivity).trans hS_le_cap
    have hFcap_S := hFcap u hnorm hucap
    have hrad_pt : ∀ z, radSum u z = radSum a z / Real.sqrt v := fun z => by
      unfold radSum; dsimp [u]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hnp' := hnp (ratReal spec.mu) (ratReal spec.delta) (ratReal spec.tau) hτ_pos hv_pos
    simp_rw [← hrad_pt] at hnp'
    have hβ_ge : bLoB.lbOf ≤ β := hβ_lo (B_nonneg_ok (band_eq_true_iff.mp hc).2).1
    have hlhs_le : Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bLoB.lbOf) - m.gHi.ubOf ≤
        F_cap m.mBodyHi.ubOf m.iExpTot.ubOf (fun j => (m.terms[j.1]).c.ubOf) lamR
          (fun j => (m.terms[j.1]).H.ubOf) (∑ j : ι, u j ^ 4) := by
      have hsqv := Real.sqrt_le_sqrt hv_ge
      have hmu_le : (1 - β) * ratReal spec.mu ≤ ratReal spec.mu * (1 - bLoB.lbOf) := by
        nlinarith [hμ_nn, hβ_ge]
      linarith [hnp', hFcap_S, hgHi_ub]
    have hfc_ub := BUb_evalFcapUb (Bmem_ubOf sCap)
      (fun j => ⟨(htm_info j).1, (htm_info j).2.1, (htm_info j).2.2.1, (htm_info j).2.2.2.2⟩)
    have hlhs_lb : Bmem (B.sub (B.sub (B.sqrt vMinB) (B.mul (qToB spec.mu) (B.sub B.one bLoB))) m.gHi)
        (Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bLoB.lbOf) - m.gHi.ubOf) :=
      Bmem_sub (Bmem_sub hsqrt_vMin (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_lbOf bLoB))))
        (Bmem_ubOf m.gHi)
    have hstrict := B_lt_ub_lb hlt hfc_ub (BLb_of_Bmem hlhs_lb)
    exact s4_box_exclusion hmBody_nn (fun j => (htm_info j).2.2.1) (fun j => (htm_info j).2.2.2.1)
      hS_le_cap hlhs_le hstrict

/-- Generic `S4Lagrange` secant inversion (`evalS4SideSecant`).
Valid for ANY reference `bRef ≤ β` with `BLb bLoB bRef` (e.g. `bRef = ratReal bLoQ` or `bLoB.lbOf`). -/
theorem evalS4SideSecant_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {bLoB bHiB vMinB vMaxB amaxB : B} {spec : S4ModelSpec} {s0Q s1Q : QPair} {useCapS1 : Bool}
    (a : ι → ℝ) {bRef β : ℝ} (hbRef_lb : BLb bLoB bRef) (hβ_lo : bRef ≤ β) (hβ_hi : BUb bHiB β)
    (hv_lo : BLb vMinB (∑ j : ι, a j ^ 2)) (hv_hi : BUb vMaxB (∑ j : ι, a j ^ 2))
    (hcap : ∀ j : ι, |a j| ≤ amaxB.ubOf)
    (hnp : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, a j ^ 2 →
      Real.sqrt (∑ j : ι, a j ^ 2) ≤ (1 - β) * μ +
        E (fun z => Phi2pt μ Δ τ (radSum a z / Real.sqrt (∑ j : ι, a j ^ 2)))) :
    let out := evalS4SideSecant bLoB bHiB vMinB vMaxB amaxB spec s0Q s1Q useCapS1
    out.ok = true →
      if out.excluded = true then False
      else
        let v := ∑ j : ι, a j ^ 2
        out.s0Lb.ok = true ∧ out.k0Ub.ok = true ∧ out.cSecUb.ok = true ∧ out.muTiltLb.ok = true ∧
        0 < out.cSecUb.ubOf ∧
        vMinB.lbOf ^ 2 * out.s0Lb.lbOf ≤ pow_sum a 4 ∧
        fPow52 out.k0Ub.ubOf v / out.cSecUb.ubOf + out.muTiltLb.lbOf * (β - bRef) ≤ pow_sum a 4 ∧
        fPow52 out.k0Ub.ubOf v / out.cSecUb.ubOf ≤ pow_sum a 4 ∧
        out.muTiltLb.lbOf * (β - bRef) ≤ pow_sum a 4 := by
  intro out hok
  cases hcond : band (band (B.pos vMinB) (B.le vMinB vMaxB))
      (band (band (B.pos amaxB) (B.nonneg bLoB)) (B.le bLoB bHiB))
  · have : out.ok = false := by unfold out evalS4SideSecant; rw [bsel_false_eq hcond]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hvc, hbc⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hpv, hvle⟩ := band_eq_true_iff.mp hvc
    obtain ⟨hab, hble⟩ := band_eq_true_iff.mp hbc
    obtain ⟨hpa, hnn_b⟩ := band_eq_true_iff.mp hab
    obtain ⟨hv_ok, hvMin_pos⟩ := B_pos_ok hpv
    have hvMax_ok := (B_le_ok hvle).2
    obtain ⟨_, haMin_pos⟩ := B_pos_ok hpa
    obtain ⟨hbLo_ok, _⟩ := B_nonneg_ok hnn_b
    have hbHi_ok := (B_le_ok hble).2
    set svMin := B.sqrt vMinB
    set svMax := B.sqrt vMaxB
    set dHi := (B.div amaxB svMin).upperBall
    set sCap := (B.sq dHi).upperBall
    set m := buildS4Model dHi spec.mu spec.delta spec.tau spec.nBody (qToB spec.tCap) spec.t0 spec.panels
    set muB := qToB spec.mu
    set lhsMin := B.sub (B.sub svMin (B.mul muB (B.sub B.one bLoB))) m.gHi
    set lhsMax := (B.sub (B.sub svMax (B.mul muB (B.sub B.one bHiB))) m.gHi).upperBall
    cases hmok : m.ok
    · have : out.ok = false := by
        unfold out evalS4SideSecant; rw [bsel_true_eq hcond, bsel_false_eq hmok]
      exact absurd (this.symm.trans hok) Bool.false_ne_true
    · obtain ⟨lamR, _, hμ_nn, hτ_pos, _, _, _, hmBody_nn, htm_info, hgHi_ub, hFcap⟩ :=
        buildS4Model_sound hmok
      set v := ∑ j : ι, a j ^ 2
      have hv_ge : vMinB.lbOf ≤ v := hv_lo hv_ok
      have hv_le : v ≤ vMaxB.ubOf := hv_hi hvMax_ok
      have hv_pos : 0 < v := hvMin_pos.trans_le hv_ge
      have hbRef_ge : bLoB.lbOf ≤ bRef := hbRef_lb hbLo_ok
      have hβ_ge : bLoB.lbOf ≤ β := hbRef_ge.trans hβ_lo
      have hβ_le : β ≤ bHiB.ubOf := hβ_hi hbHi_ok
      have hnp' := hnp (ratReal spec.mu) (ratReal spec.delta) (ratReal spec.tau) hτ_pos hv_pos
      let u : ι → ℝ := fun j => a j / Real.sqrt v
      have hnorm : ∑ j : ι, u j ^ 2 = 1 := by
        have : ∑ j : ι, u j ^ 2 = (∑ j : ι, a j ^ 2) / v := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by
            dsimp [u]; rw [div_pow, Real.sq_sqrt hv_pos.le]
        rw [this]; exact div_self hv_pos.ne'
      have hrad_pt : ∀ z, radSum u z = radSum a z / Real.sqrt v := fun z => by
        unfold radSum; dsimp [u]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [← hrad_pt] at hnp'
      have hpow_eq : v ^ 2 * (∑ j : ι, u j ^ 4) = pow_sum a 4 := by
        unfold pow_sum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          dsimp [u]; rw [div_pow, show Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 by ring,
            Real.sq_sqrt hv_pos.le]; field_simp [hv_pos.ne']
      cases hex : B.lt (evalFcapUb m sCap) lhsMin
      · -- Secant branch (`excluded = false`)
        set s0B := (qToB s0Q).lowerBall
        set s0Ok := band (qNonneg s0Q) (B.le s0B sCap)
        set s1B := bsel useCapS1 sCap (qToB s1Q).upperBall
        set s1Ok := band (bsel useCapS1 true (qPos s1Q)) (band (B.lt s0B s1B) (B.le s1B sCap))
        set f0 := (evalFcapUb m s0B).upperBall
        set f0Lt := B.lt f0 lhsMin
        set cSec := evalFtildeSlopeUb m s0B s1B
        set cPos := B.pos cSec
        set postOk := bsel useCapS1 true (B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B))))
        set k0 := (B.sub (B.add (B.add (B.mul muB (B.sub B.one bLoB)) m.gHi) f0)
                         (B.mul cSec s0B)).upperBall
        set muTilt := (B.div (B.mul muB (B.sq vMinB)) cSec).lowerBall
        cases hall : band (band (band s0Ok s1Ok) (band f0Lt cPos))
                          (band postOk (band k0.ok muTilt.ok))
        · have : out.ok = false := by
            unfold out evalS4SideSecant
            rw [bsel_true_eq hcond, bsel_true_eq hmok, bsel_false_eq hex, bsel_false_eq hall]
          exact absurd (this.symm.trans hok) Bool.false_ne_true
        · have hout_eq : out = ⟨s0B, k0, cSec, muTilt, false, true⟩ := by
            unfold out evalS4SideSecant
            rw [bsel_true_eq hcond, bsel_true_eq hmok, bsel_false_eq hex, bsel_true_eq hall]
          rw [hout_eq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hA, hB⟩ := band_eq_true_iff.mp hall
          obtain ⟨hS01, hFC⟩ := band_eq_true_iff.mp hA
          obtain ⟨hs0_ok_b, hs1_ok_b⟩ := band_eq_true_iff.mp hS01
          obtain ⟨hs0_nn_q, hs0_le_cap⟩ := band_eq_true_iff.mp hs0_ok_b
          obtain ⟨_, hs1_lt_le⟩ := band_eq_true_iff.mp hs1_ok_b
          obtain ⟨hs01_lt_b, hs1_le_cap⟩ := band_eq_true_iff.mp hs1_lt_le
          obtain ⟨hf0_lt_b, hc_pos_b⟩ := band_eq_true_iff.mp hFC
          obtain ⟨hpost_b, hkm_ok⟩ := band_eq_true_iff.mp hB
          obtain ⟨hk0_ok, hmuT_ok⟩ := band_eq_true_iff.mp hkm_ok
          have hs0B_ok : s0B.ok = true := (B_le_ok hs0_le_cap).1
          have hsCap_ok : sCap.ok = true := (B_le_ok hs0_le_cap).2
          have hd_ok : dHi.ok = true := B_sq_ok_mp' (B_upperBall_ok_mp' hsCap_ok)
          have hsqrt_vMin : Bmem svMin (Real.sqrt vMinB.lbOf) := Bmem_sqrt (Bmem_lbOf vMinB)
          have hamax_le_d : amaxB.ubOf / Real.sqrt vMinB.lbOf ≤ dHi.ubOf :=
            B_upperBall_ge (Bmem_div (Bmem_ubOf amaxB) hsqrt_vMin) hd_ok
          have hucap : ∀ j, |u j| ≤ dHi.ubOf := fun j => by
            dsimp [u]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
            calc |a j| / Real.sqrt v ≤ amaxB.ubOf / Real.sqrt v :=
                  div_le_div_of_nonneg_right (hcap j) (Real.sqrt_nonneg _)
              _ ≤ amaxB.ubOf / Real.sqrt vMinB.lbOf :=
                  div_le_div_of_nonneg_left (haMin_pos.le.trans (B_lbOf_le_ubOf amaxB))
                    (Real.sqrt_pos.mpr hvMin_pos) (Real.sqrt_le_sqrt hv_ge)
              _ ≤ dHi.ubOf := hamax_le_d
          have hS_le_cap : ∑ j : ι, u j ^ 4 ≤ sCap.ubOf := by
            have h1 : ∑ j : ι, u j ^ 4 ≤ dHi.ubOf ^ 2 := by
              calc ∑ j : ι, u j ^ 4 = ∑ j : ι, u j ^ 2 * u j ^ 2 :=
                    Finset.sum_congr rfl fun j _ => by ring
                _ ≤ ∑ j : ι, dHi.ubOf ^ 2 * u j ^ 2 := Finset.sum_le_sum fun j _ =>
                    mul_le_mul_of_nonneg_right
                      (by rw [← sq_abs (u j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hucap j) 2) (sq_nonneg _)
                _ = dHi.ubOf ^ 2 * ∑ j : ι, u j ^ 2 := (Finset.mul_sum _ _ _).symm
                _ = dHi.ubOf ^ 2 := by rw [hnorm, mul_one]
            exact h1.trans (B_upperBall_ge (Bmem_sq (Bmem_ubOf dHi)) hsCap_ok)
          have hc_ok : cSec.ok = true := (B_pos_ok hc_pos_b).1
          have hc_pos : 0 < cSec.ubOf := (B_pos_ok hc_pos_b).2.trans_le (B_lbOf_le_ubOf cSec)
          refine ⟨hs0B_ok, hk0_ok, hc_ok, hmuT_ok, hc_pos, ?_⟩
          set S0R := s0B.lbOf
          set S1R := s1B.ubOf
          have hS01 : S0R < S1R :=
            B_lt_ub_lb hs01_lt_b (BUb_of_Bmem (Bmem_lbOf s0B)) (BLb_of_Bmem (Bmem_ubOf s1B))
          have hS1_cap : S1R ≤ sCap.ubOf :=
            B.le_sound hs1_le_cap (Bmem_ubOf s1B) (Bmem_ubOf sCap)
          have hf0_ok : f0.ok = true := (B_lt_ok hf0_lt_b).1
          have hF0_le : F_cap m.mBodyHi.ubOf m.iExpTot.ubOf
              (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf) S0R ≤ f0.ubOf :=
            BUb_upperBall (BUb_evalFcapUb (Bmem_lbOf s0B)
              (fun j => ⟨(htm_info j).1, (htm_info j).2.1, (htm_info j).2.2.1, (htm_info j).2.2.2.2⟩)) hf0_ok
          have hF0_lt_lo : f0.ubOf < Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bLoB.lbOf) - m.gHi.ubOf :=
            B_lt_ub_lb hf0_lt_b (BUb_of_Bmem (Bmem_ubOf f0))
              (BLb_of_Bmem (Bmem_sub (Bmem_sub hsqrt_vMin
                (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_lbOf bLoB)))) (Bmem_ubOf m.gHi)))
          have hF0_lt : f0.ubOf < Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bRef) - m.gHi.ubOf := by
            have : ratReal spec.mu * (1 - bRef) ≤ ratReal spec.mu * (1 - bLoB.lbOf) :=
              mul_le_mul_of_nonneg_left (by linarith) hμ_nn
            linarith
          have hc_sec : (F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0R
              (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf) S1R -
              F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0R
              (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf) S0R) / (S1R - S0R) ≤
              cSec.ubOf :=
            BUb_evalFtildeSlopeUb (Bmem_lbOf s0B) (Bmem_ubOf s1B)
              (fun j => ⟨(htm_info j).1, (htm_info j).2.1, (htm_info j).2.2.1, (htm_info j).2.2.2.2⟩) hc_ok
          have hlhs_S : Real.sqrt v - ratReal spec.mu * (1 - β) - m.gHi.ubOf ≤
              F_cap m.mBodyHi.ubOf m.iExpTot.ubOf (fun j => (m.terms[j.1]).c.ubOf) lamR
                (fun j => (m.terms[j.1]).H.ubOf) (∑ j : ι, u j ^ 4) := by
            have hF := hFcap u hnorm hucap; linarith
          set lhsMaxR : ℝ := if useCapS1 = true then Real.sqrt v - ratReal spec.mu * (1 - β) - m.gHi.ubOf else lhsMax.ubOf
          have hlhs_max_le : Real.sqrt v - ratReal spec.mu * (1 - β) - m.gHi.ubOf ≤ lhsMaxR := by
            cases huc : useCapS1
            · simp only [lhsMaxR, huc, Bool.false_eq_true, ↓reduceIte]
              have hpb : B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B))) = true := by
                have heq : bsel useCapS1 true (B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B)))) = true := hpost_b
                rwa [bsel_false_eq huc] at heq
              have hlm_ok : lhsMax.ok = true := (B_le_ok hpb).1
              have hraw := B_upperBall_ge (Bmem_sub (Bmem_sub (Bmem_sqrt (Bmem_ubOf vMaxB))
                (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_ubOf bHiB)))) (Bmem_ubOf m.gHi)) hlm_ok
              have hsq : Real.sqrt v ≤ Real.sqrt vMaxB.ubOf := Real.sqrt_le_sqrt hv_le
              have hmub : ratReal spec.mu * (1 - bHiB.ubOf) ≤ ratReal spec.mu * (1 - β) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_left hβ_le 1) hμ_nn
              exact (sub_le_sub_right (sub_le_sub hsq hmub) m.gHi.ubOf).trans hraw
            · simp only [lhsMaxR, huc, ↓reduceIte, le_rfl]
          have hpost_disj : S1R = sCap.ubOf ∨
              lhsMaxR ≤ f0.ubOf + cSec.ubOf * (S1R - S0R) := by
            cases huc : useCapS1
            · right
              simp only [lhsMaxR, huc, Bool.false_eq_true, ↓reduceIte]
              have hpb : B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B))) = true := by
                have heq : bsel useCapS1 true (B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B)))) = true := hpost_b
                rwa [bsel_false_eq huc] at heq
              exact B.le_sound hpb (Bmem_ubOf lhsMax)
                (Bmem_add (Bmem_ubOf f0) (Bmem_mul (Bmem_ubOf cSec) (Bmem_sub (Bmem_ubOf s1B) (Bmem_lbOf s0B))))
            · left; simp [S1R, s1B, huc, bsel]
          have hsec := secant_inversion_sound hmBody_nn (fun j => (htm_info j).2.2.1)
            (fun j => (htm_info j).2.2.2.1) hμ_nn hvMin_pos hβ_lo hv_ge hS_le_cap hS01 hS1_cap
            hF0_le hF0_lt hc_pos hc_sec hlhs_S hlhs_max_le hpost_disj
          have hK0_lo : ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R ≤
              ratReal spec.mu * (1 - bLoB.lbOf) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R := by
            have : ratReal spec.mu * (1 - bRef) ≤ ratReal spec.mu * (1 - bLoB.lbOf) :=
              mul_le_mul_of_nonneg_left (by linarith) hμ_nn
            linarith
          have hK0_le : ratReal spec.mu * (1 - bLoB.lbOf) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R ≤
              k0.ubOf :=
            B_upperBall_ge (Bmem_sub
              (Bmem_add (Bmem_add (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_lbOf bLoB)))
                (Bmem_ubOf m.gHi)) (Bmem_ubOf f0))
              (Bmem_mul (Bmem_ubOf cSec) (Bmem_lbOf s0B))) hk0_ok
          have hmuT_le : muTilt.lbOf ≤ ratReal spec.mu * vMinB.lbOf ^ 2 / cSec.ubOf :=
            B_lowerBall_le (Bmem_div (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sq (Bmem_lbOf vMinB)))
              (Bmem_ubOf cSec)) hmuT_ok
          rw [← hpow_eq]
          refine ⟨?_, ?_⟩
          · rcases le_or_gt 0 S0R with hs0_nn | hs0_neg
            · have hv2 : vMinB.lbOf ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hvMin_pos.le hv_ge 2
              exact mul_le_mul hv2 hsec.1 hs0_nn (sq_nonneg v)
            · have hpos : 0 ≤ v ^ 2 * ∑ j : ι, u j ^ 4 :=
                mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => by positivity)
              have hneg : vMinB.lbOf ^ 2 * S0R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs0_neg.le
              linarith
          · have h1 : fPow52 k0.ubOf v ≤ v ^ 2 * Real.sqrt v -
                (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R) * v ^ 2 := by
              unfold fPow52
              exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hK0_lo.trans hK0_le) (sq_nonneg v)) _
            have h2 := div_le_div_of_nonneg_right h1 hc_pos.le
            have h3 := mul_le_mul_of_nonneg_right hmuT_le (sub_nonneg.mpr hβ_lo)
            have hmu_nn_term : 0 ≤ ratReal spec.mu * vMinB.lbOf ^ 2 / cSec.ubOf * (β - bRef) :=
              mul_nonneg (div_nonneg (mul_nonneg hμ_nn (sq_nonneg _)) hc_pos.le) (sub_nonneg.mpr hβ_lo)
            have hs0_nn : 0 ≤ S0R := by
              have hfb : (evalFcapUb m s0B).ok = true := B_upperBall_ok_mp' hf0_ok
              unfold evalFcapUb at hfb
              cases hc_s0 : band m.ok (B.nonneg s0B)
              · rw [bsel_false_eq hc_s0] at hfb; cases hfb
              · exact (B_nonneg_ok (band_eq_true_iff.mp hc_s0).2).2
            have hrem_nn : 0 ≤ (v ^ 2 * Real.sqrt v -
                (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R) * v ^ 2) / cSec.ubOf := by
              refine div_nonneg ?_ hc_pos.le
              have hsqv : Real.sqrt vMinB.lbOf ≤ Real.sqrt v := Real.sqrt_le_sqrt hv_ge
              have hfac : 0 ≤ Real.sqrt v - (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf) + cSec.ubOf * S0R :=
                add_nonneg (by linarith [hF0_lt, hsqv]) (mul_nonneg hc_pos.le hs0_nn)
              have : v ^ 2 * Real.sqrt v -
                  (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R) * v ^ 2 =
                  v ^ 2 * (Real.sqrt v - (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf) + cSec.ubOf * S0R) := by
                ring
              rw [this]; exact mul_nonneg (sq_nonneg v) hfac
            have h2a := hsec.2
            refine ⟨(add_le_add h2 h3).trans h2a,
              h2.trans ((le_add_of_nonneg_right hmu_nn_term).trans h2a),
              h3.trans ((le_add_of_nonneg_left hrem_nn).trans h2a)⟩
      · -- Excluded (`F_cap(sCap) < lhsMin`)!
        have hout_ex : out.excluded = true := by
          unfold out evalS4SideSecant
          rw [bsel_true_eq hcond, bsel_true_eq hmok, bsel_true_eq hex]
        rw [if_pos hout_ex]
        exact checkS4SideExcl_sound a (BLb_mono hβ_lo hbRef_lb) hv_lo hcap hnp (by
          unfold checkS4SideExcl
          have hcond2 : band (band (B.pos vMinB) (B.pos amaxB)) (B.nonneg bLoB) = true :=
            band_eq_true_iff.mpr ⟨band_eq_true_iff.mpr ⟨hpv, hpa⟩, hnn_b⟩
          rw [bsel_true_eq hcond2]
          exact band_eq_true_iff.mpr ⟨hmok, hex⟩)

private lemma evalS4Direct_gV_le_aux (twoDivC vLoB svl k0Ub q5B : B) {cR vR : ℝ}
    (hq5 : Bmem q5B (5 / 2 : ℝ)) (h2c : Bmem twoDivC cR) (hv : Bmem vLoB vR)
    (hsvl : Bmem svl (Real.sqrt vR))
    (hok : (B.mul twoDivC (B.sub (B.mul q5B (B.mul vLoB svl))
      (B.scalePow2 (B.mul k0Ub vLoB) 1))).lowerBall.ok = true) :
    (B.mul twoDivC (B.sub (B.mul q5B (B.mul vLoB svl))
      (B.scalePow2 (B.mul k0Ub vLoB) 1))).lowerBall.lbOf ≤ cR * fPow52_deriv k0Ub.ubOf vR := by
  have hd := Bmem_sub (Bmem_mul hq5 (Bmem_mul hv hsvl))
    (Bmem_double (Bmem_mul (Bmem_ubOf k0Ub) hv))
  have h := B_lowerBall_le (Bmem_mul h2c hd) hok
  rwa [show 5 / 2 * (vR * Real.sqrt vR) - 2 * (k0Ub.ubOf * vR) =
    fPow52_deriv k0Ub.ubOf vR by unfold fPow52_deriv; ring] at h

private lemma evalS4Direct_tilt_ineq {d0 gB gV : B} {cSecUb k0Ub muTiltLb bLoR vLoR β v S4c : ℝ}
    (hBlo : bLoR ≤ β) (hVlo : vLoR ≤ v) (hVlo_pos : 0 < vLoR) (hc_pos : 0 < cSecUb)
    (hconv : 2 * k0Ub ≤ (15 / 4 : ℝ) * Real.sqrt vLoR)
    (hd0_le : d0.lbOf ≤ (2 / cSecUb) * fPow52 k0Ub vLoR)
    (hgB_le : gB.lbOf ≤ 2 * muTiltLb)
    (hgV_le : gV.lbOf ≤ (2 / cSecUb) * fPow52_deriv k0Ub vLoR)
    (hsec_le : fPow52 k0Ub v / cSecUb + muTiltLb * (β - bLoR) ≤ S4c) :
    d0.lbOf + gB.lbOf * (β - bLoR) + gV.lbOf * (v - vLoR) ≤ 2 * S4c := by
  have htng := fPow52_tangent_le hVlo_pos hconv le_rfl hVlo
  have h2f := mul_le_mul_of_nonneg_left htng (div_nonneg zero_le_two hc_pos.le)
  have hsec2 := mul_le_mul_of_nonneg_left hsec_le zero_le_two
  have hbg := mul_le_mul_of_nonneg_right hgB_le (sub_nonneg.mpr hBlo)
  have hvg := mul_le_mul_of_nonneg_right hgV_le (sub_nonneg.mpr hVlo)
  rw [mul_add, ← mul_assoc] at h2f
  have hp := (add_le_add hd0_le hvg).trans h2f
  have hrew : (2 / cSecUb) * fPow52 k0Ub v + 2 * muTiltLb * (β - bLoR) =
      2 * (fPow52 k0Ub v / cSecUb + muTiltLb * (β - bLoR)) := by ring
  calc d0.lbOf + gB.lbOf * (β - bLoR) + gV.lbOf * (v - vLoR)
      = (d0.lbOf + gV.lbOf * (v - vLoR)) + gB.lbOf * (β - bLoR) := add_right_comm _ _ _
    _ ≤ (2 / cSecUb) * fPow52 k0Ub v + 2 * muTiltLb * (β - bLoR) := add_le_add hp hbg
    _ = 2 * (fPow52 k0Ub v / cSecUb + muTiltLb * (β - bLoR)) := hrew
    _ ≤ 2 * S4c := hsec2

private lemma evalS4Direct_tilt_aux_gen (vLoB svl twoDivC k0B muB cSecB q15B q5B : B)
    {bLoR vLoR β v S4c : ℝ}
    (hBlo : bLoR ≤ β) (hVlo : vLoR ≤ v) (hVlo_pos : 0 < vLoR)
    (hvLoB : Bmem vLoB vLoR) (hsvlB : Bmem svl (Real.sqrt vLoR))
    (h2c : Bmem twoDivC (2 / cSecB.ubOf))
    (hq15 : Bmem q15B (15 / 4 : ℝ)) (hq5 : Bmem q5B (5 / 2 : ℝ))
    (hc_pos : 0 < cSecB.ubOf)
    (hsec_le : fPow52 k0B.ubOf v / cSecB.ubOf + muB.lbOf * (β - bLoR) ≤ S4c) :
    let d0 := (B.mul twoDivC (B.mul (B.sq vLoB) (B.sub svl k0B))).lowerBall
    let gB := (B.scalePow2 muB 1).lowerBall
    let convOk := B.le (B.scalePow2 k0B 1) (B.mul q15B svl)
    let gVRaw := B.mul twoDivC
      (B.sub (B.mul q5B (B.mul vLoB svl)) (B.scalePow2 (B.mul k0B vLoB) 1))
    let gV := gVRaw.lowerBall
    let out : DirectCOut :=
      bsel (band convOk (band (band d0.ok gB.ok) gV.ok))
        ⟨d0, gB, gV, false, true⟩
        ⟨badB, badB, badB, false, false⟩
    out.ok = true →
      if out.excluded = true then False
      else
        out.d0Lb.ok = true ∧ out.gBLb.ok = true ∧ out.gVLb.ok = true ∧
        out.d0Lb.lbOf + out.gBLb.lbOf * (β - bLoR) + out.gVLb.lbOf * (v - vLoR) ≤ 2 * S4c := by
  intro d0 gB convOk gVRaw gV out hok
  refine directC_tilt_dispatch convOk d0 gB gV
    (fun o => if o.excluded = true then False
      else o.d0Lb.ok = true ∧ o.gBLb.ok = true ∧ o.gVLb.ok = true ∧
        o.d0Lb.lbOf + o.gBLb.lbOf * (β - bLoR) + o.gVLb.lbOf * (v - vLoR) ≤ 2 * S4c) ?_ hok
  intro hconv_b hd0_ok hgB_ok hgV_ok
  rw [dc_mk_ex_eq, dc_mk_d0_eq, dc_mk_gB_eq, dc_mk_gV_eq, if_neg Bool.false_ne_true]
  refine ⟨hd0_ok, hgB_ok, hgV_ok, ?_⟩
  have hconv : 2 * k0B.ubOf ≤ (15 / 4 : ℝ) * Real.sqrt vLoR :=
    B.le_sound hconv_b (Bmem_double (Bmem_ubOf k0B)) (Bmem_mul hq15 hsvlB)
  have hd0_le : d0.lbOf ≤ (2 / cSecB.ubOf) * fPow52 k0B.ubOf vLoR := by
    have hf := Bmem_mul (Bmem_sq hvLoB) (Bmem_sub hsvlB (Bmem_ubOf k0B))
    have h := B_lowerBall_le (Bmem_mul h2c hf) hd0_ok
    rwa [show vLoR ^ 2 * (Real.sqrt vLoR - k0B.ubOf) = fPow52 k0B.ubOf vLoR by unfold fPow52; ring] at h
  have hgB_le : gB.lbOf ≤ 2 * muB.lbOf :=
    B_lowerBall_le (Bmem_double (Bmem_lbOf muB)) hgB_ok
  have hgV_le : gV.lbOf ≤ (2 / cSecB.ubOf) * fPow52_deriv k0B.ubOf vLoR :=
    evalS4Direct_gV_le_aux twoDivC vLoB svl k0B q5B hq5 h2c hvLoB hsvlB hgV_ok
  exact evalS4Direct_tilt_ineq hBlo hVlo hVlo_pos hc_pos hconv hd0_le hgB_le hgV_le hsec_le

private lemma evalS4Direct_tilt_aux (vLoB : B) (sout : S4SideOut)
    {bLoR vLoR β v S4c : ℝ}
    (hBlo : bLoR ≤ β) (hVlo : vLoR ≤ v) (hVlo_pos : 0 < vLoR)
    (hvLoB : Bmem vLoB vLoR)
    (hc_pos : 0 < sout.cSecUb.ubOf)
    (hsec_le : fPow52 sout.k0Ub.ubOf v / sout.cSecUb.ubOf + sout.muTiltLb.lbOf * (β - bLoR) ≤ S4c) :
    let svl := B.sqrt vLoB
    let twoDivC := B.div B.two sout.cSecUb
    let d0 := (B.mul twoDivC (B.mul (B.sq vLoB) (B.sub svl sout.k0Ub))).lowerBall
    let gB := (B.scalePow2 sout.muTiltLb 1).lowerBall
    let convOk := B.le (B.scalePow2 sout.k0Ub 1) (B.mul q15_4B svl)
    let gVRaw := B.mul twoDivC
      (B.sub (B.mul q5_2B (B.mul vLoB svl)) (B.scalePow2 (B.mul sout.k0Ub vLoB) 1))
    let gV := gVRaw.lowerBall
    let out : DirectCOut :=
      bsel (band convOk (band (band d0.ok gB.ok) gV.ok))
        ⟨d0, gB, gV, false, true⟩
        ⟨badB, badB, badB, false, false⟩
    out.ok = true →
      if out.excluded = true then False
      else
        out.d0Lb.ok = true ∧ out.gBLb.ok = true ∧ out.gVLb.ok = true ∧
        out.d0Lb.lbOf + out.gBLb.lbOf * (β - bLoR) + out.gVLb.lbOf * (v - vLoR) ≤ 2 * S4c :=
  evalS4Direct_tilt_aux_gen vLoB (B.sqrt vLoB) (B.div B.two sout.cSecUb)
    sout.k0Ub sout.muTiltLb sout.cSecUb q15_4B q5_2B hBlo hVlo hVlo_pos
    hvLoB (Bmem_sqrt hvLoB) (Bmem_div Bmem_two (Bmem_ubOf sout.cSecUb))
    Bmem_q15_4B Bmem_q5_2B hc_pos hsec_le

private lemma evalS4Direct_inner_aux
    (vLoB : B) (sout : S4SideOut) (useFlat : Bool)
    {bLoR vLoR β v S4c : ℝ}
    (hBlo : bLoR ≤ β) (hVlo : vLoR ≤ v) (hVlo_pos : 0 < vLoR)
    (hvLoB : Bmem vLoB vLoR)
    (hss : sout.ok = true →
      if sout.excluded = true then False
      else
        sout.s0Lb.ok = true ∧ sout.k0Ub.ok = true ∧ sout.cSecUb.ok = true ∧ sout.muTiltLb.ok = true ∧
        0 < sout.cSecUb.ubOf ∧
        vLoB.lbOf ^ 2 * sout.s0Lb.lbOf ≤ S4c ∧
        fPow52 sout.k0Ub.ubOf v / sout.cSecUb.ubOf + sout.muTiltLb.lbOf * (β - bLoR) ≤ S4c) :
    let out : DirectCOut :=
      bsel sout.ok
        (bsel sout.excluded ⟨B.zero, B.zero, B.zero, true, true⟩
          (bsel useFlat
            (let d0 := (B.scalePow2 (B.mul (B.sq vLoB) sout.s0Lb) 1).lowerBall
             ⟨d0, B.zero, B.zero, false, d0.ok⟩)
            (let svl := B.sqrt vLoB
             let twoDivC := B.div B.two sout.cSecUb
             let d0 := (B.mul twoDivC (B.mul (B.sq vLoB) (B.sub svl sout.k0Ub))).lowerBall
             let gB := (B.scalePow2 sout.muTiltLb 1).lowerBall
             let convOk := B.le (B.scalePow2 sout.k0Ub 1) (B.mul q15_4B svl)
             let gVRaw := B.mul twoDivC
               (B.sub (B.mul q5_2B (B.mul vLoB svl)) (B.scalePow2 (B.mul sout.k0Ub vLoB) 1))
             let gV := gVRaw.lowerBall
             bsel (band convOk (band (band d0.ok gB.ok) gV.ok))
               ⟨d0, gB, gV, false, true⟩
               ⟨badB, badB, badB, false, false⟩)))
        ⟨badB, badB, badB, false, false⟩
    out.ok = true →
      if out.excluded = true then False
      else
        out.d0Lb.ok = true ∧ out.gBLb.ok = true ∧ out.gVLb.ok = true ∧
        out.d0Lb.lbOf + out.gBLb.lbOf * (β - bLoR) + out.gVLb.lbOf * (v - vLoR) ≤ 2 * S4c := by
  intro out hok
  cases hsok : sout.ok
  · have hout_eq : out = ⟨badB, badB, badB, false, false⟩ := bsel_false_eq hsok
    have hbad : (DirectCOut.mk badB badB badB false false).ok = true := hout_eq ▸ hok
    rw [dc_mk_ok_eq] at hbad; cases hbad
  · have hss' := hss hsok
    cases hsex : sout.excluded
    · rw [if_neg (by rw [hsex]; decide)] at hss'
      obtain ⟨_, _, _, _, hc_pos, hflat_le, hsec_le⟩ := hss'
      cases hfl : useFlat
      · have hout_step : out =
            (let svl := B.sqrt vLoB
             let twoDivC := B.div B.two sout.cSecUb
             let d0 := (B.mul twoDivC (B.mul (B.sq vLoB) (B.sub svl sout.k0Ub))).lowerBall
             let gB := (B.scalePow2 sout.muTiltLb 1).lowerBall
             let convOk := B.le (B.scalePow2 sout.k0Ub 1) (B.mul q15_4B svl)
             let gVRaw := B.mul twoDivC
               (B.sub (B.mul q5_2B (B.mul vLoB svl)) (B.scalePow2 (B.mul sout.k0Ub vLoB) 1))
             let gV := gVRaw.lowerBall
             bsel (band convOk (band (band d0.ok gB.ok) gV.ok))
               ⟨d0, gB, gV, false, true⟩
               ⟨badB, badB, badB, false, false⟩) :=
          (bsel_true_eq hsok).trans ((bsel_false_eq hsex).trans (bsel_false_eq hfl))
        rw [hout_step] at hok ⊢
        exact evalS4Direct_tilt_aux vLoB sout hBlo hVlo hVlo_pos hvLoB hc_pos hsec_le hok
      · set d0 := (B.scalePow2 (B.mul (B.sq vLoB) sout.s0Lb) 1).lowerBall
        have hout_eq : out = ⟨d0, B.zero, B.zero, false, d0.ok⟩ :=
          (bsel_true_eq hsok).trans ((bsel_false_eq hsex).trans (bsel_true_eq hfl))
        rw [hout_eq] at hok ⊢
        rw [dc_mk_ok_eq] at hok
        rw [dc_mk_ex_eq, dc_mk_d0_eq, dc_mk_gB_eq, dc_mk_gV_eq]
        rw [if_neg Bool.false_ne_true]
        refine ⟨hok, B.zero_exact.1, B.zero_exact.1, ?_⟩
        rw [B.zero_exact.2.1, zero_mul, zero_mul, add_zero, add_zero]
        have hd0_le : d0.lbOf ≤ 2 * (vLoB.lbOf ^ 2 * sout.s0Lb.lbOf) :=
          B_lowerBall_le (Bmem_double (Bmem_mul (Bmem_sq (Bmem_lbOf vLoB))
            (Bmem_lbOf sout.s0Lb))) hok
        linarith
    · have hout_eq : out = ⟨B.zero, B.zero, B.zero, true, true⟩ :=
        (bsel_true_eq hsok).trans (bsel_true_eq hsex)
      have hout_ex : out.excluded = true := (congrArg DirectCOut.excluded hout_eq).trans (dc_mk_ex_eq _ _ _ _ _)
      rw [if_pos hout_ex]
      rwa [if_pos hsex] at hss'

/-- `evalS4Direct_sound`: direct-`c` (`NEW_c` alternative) from `S4Lagrange`. -/
theorem evalS4Direct_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair} {spec : S4ModelSpec}
    {s0Q s1Q : QPair} {useCapS1 useFlat : Bool}
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ) :
    let out := evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0Q s1Q useCapS1 useFlat
    out.ok = true →
      if out.excluded = true then False
      else
        out.d0Lb.ok = true ∧ out.gBLb.ok = true ∧ out.gVLb.ok = true ∧
        out.d0Lb.lbOf + out.gBLb.lbOf * (S.β - ratReal bLoQ) +
          out.gVLb.lbOf * (S.v - ratReal vLoQ) ≤ 2 * S.S4c := by
  intro out hok
  cases hbox : band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
      (band (qPos vLoQ) (qLe vLoQ vHiQ))
  · have : out.ok = false := by unfold out evalS4Direct; rw [bsel_false_eq hbox]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hB_ok, hV_ok⟩ := band_eq_true_iff.mp hbox
    obtain ⟨hbLo_nn_b, hB_le1⟩ := band_eq_true_iff.mp hB_ok
    obtain ⟨hbLe_b, _⟩ := band_eq_true_iff.mp hB_le1
    obtain ⟨hvLo_pos_b, _⟩ := band_eq_true_iff.mp hV_ok
    have ⟨hbLo_ok, _⟩ := qNonneg_sound hbLo_nn_b
    have ⟨_, hbHi_ok, _⟩ := qLe_sound hbLe_b
    have ⟨_, hVlo_pos⟩ := qPos_sound hvLo_pos_b
    set amaxQ := qMin bHiQ (qSub qOne bLoQ)
    have hamax_eq : ratReal amaxQ = min (ratReal bHiQ) (1 - ratReal bLoQ) := by
      rw [ratReal_min hbHi_ok (qOk_sub qOk_one hbLo_ok), ratReal_sub qOk_one hbLo_ok, ratReal_one]
    have hv_pos : 0 < S.v := hVlo_pos.trans_le hVlo
    cases ha0 : qLe amaxQ qZero
    · set bLoB := qToB bLoQ; set bHiB := qToB bHiQ
      set vLoB := qToB vLoQ; set vHiB := qToB vHiQ; set amaxB := qToB amaxQ
      set sout := evalS4SideSecant bLoB bHiB vLoB vHiB amaxB spec s0Q s1Q useCapS1
      have hcap : ∀ j : ι, |S.a j| ≤ amaxB.ubOf := fun j => by
        have ha_eq : |S.a j| = S.a j := abs_of_nonneg (S.a_nonneg j)
        have hle : S.a j ≤ ratReal amaxQ := by
          rw [hamax_eq]
          exact le_min ((S.a_le_β j).trans hBhi) ((direct_c_cap_le_one_sub S j).trans (by linarith))
        have hqok : amaxB.ok = true :=
          (qToB_ok_iff amaxQ).mpr (qOk_min hbHi_ok (qOk_sub qOk_one hbLo_ok))
        rw [ha_eq]
        exact hle.trans ((Bin_iff_Icc _ _).mp (Bmem_qToB amaxQ hqok)).2
      have hnp : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, S.a j ^ 2 →
          Real.sqrt (∑ j : ι, S.a j ^ 2) ≤ (1 - S.β) * μ +
            E (fun z => Phi2pt μ Δ τ (radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))) := by
        intro μ Δ τ hτ hvp
        have hsv_pos : 0 < Real.sqrt (∑ j : ι, S.a j ^ 2) := Real.sqrt_pos.mpr hvp
        have hc_eq : E (fun z => S.c z * (radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))) =
            Real.sqrt (∑ j : ι, S.a j ^ 2) := by
          have h1 : E (fun z => S.c z * radSum S.a z) = ∑ j : ι, S.a j ^ 2 := by
            unfold radSum
            simp_rw [Finset.mul_sum]
            rw [E_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have : (fun z => S.c z * (S.a j * sgn (z j))) =
                fun z => S.a j * (S.c z * chi {j} z) := funext fun z => by
              rw [chi_singleton]; ring
            rw [this, E_smul]; change S.a j * S.a j = S.a j ^ 2; ring
          have h2 : (fun z => S.c z * (radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))) =
              fun z => (1 / Real.sqrt (∑ j : ι, S.a j ^ 2)) * (S.c z * radSum S.a z) :=
            funext fun z => by ring
          rw [h2, E_smul, h1, one_div_mul_eq_div]
          field_simp [hsv_pos.ne']; exact (Real.sq_sqrt hvp.le).symm
        have hle := E_mul_le_Phi2pt S.c (fun z => radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))
          S.hc_vals μ Δ τ
        rw [hc_eq, S.E_abs_c] at hle
        exact hle
      have hss := evalS4SideSecant_sound S.a (spec := spec) (s0Q := s0Q) (s1Q := s1Q)
        (useCapS1 := useCapS1)
        (bRef := ratReal bLoQ) (BLb_of_Bmem (Bmem_qToB bLoQ)) hBlo
        (BUb_mono hBhi (BUb_of_Bmem (Bmem_qToB bHiQ)))
        (BLb_mono hVlo (BLb_of_Bmem (Bmem_qToB vLoQ)))
        (BUb_mono hVhi (BUb_of_Bmem (Bmem_qToB vHiQ)))
        hcap hnp
      have hss_lean : sout.ok = true →
          if sout.excluded = true then False
          else
            sout.s0Lb.ok = true ∧ sout.k0Ub.ok = true ∧ sout.cSecUb.ok = true ∧
            sout.muTiltLb.ok = true ∧ 0 < sout.cSecUb.ubOf ∧
            vLoB.lbOf ^ 2 * sout.s0Lb.lbOf ≤ S.S4c ∧
            fPow52 sout.k0Ub.ubOf S.v / sout.cSecUb.ubOf +
              sout.muTiltLb.lbOf * (S.β - ratReal bLoQ) ≤ S.S4c := by
        intro hsok
        have h := hss hsok
        by_cases hex : sout.excluded = true
        · rw [if_pos hex] at h ⊢; exact h
        · rw [if_neg hex] at h ⊢
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
      have hout_step : out =
          bsel sout.ok
            (bsel sout.excluded ⟨B.zero, B.zero, B.zero, true, true⟩
              (bsel useFlat
                (let d0 := (B.scalePow2 (B.mul (B.sq vLoB) sout.s0Lb) 1).lowerBall
                 ⟨d0, B.zero, B.zero, false, d0.ok⟩)
                (let svl := B.sqrt vLoB
                 let twoDivC := B.div B.two sout.cSecUb
                 let d0 := (B.mul twoDivC (B.mul (B.sq vLoB) (B.sub svl sout.k0Ub))).lowerBall
                 let gB := (B.scalePow2 sout.muTiltLb 1).lowerBall
                 let convOk := B.le (B.scalePow2 sout.k0Ub 1) (B.mul q15_4B svl)
                 let gVRaw := B.mul twoDivC
                   (B.sub (B.mul q5_2B (B.mul vLoB svl)) (B.scalePow2 (B.mul sout.k0Ub vLoB) 1))
                 let gV := gVRaw.lowerBall
                 bsel (band convOk (band (band d0.ok gB.ok) gV.ok))
                   ⟨d0, gB, gV, false, true⟩
                   ⟨badB, badB, badB, false, false⟩)))
            ⟨badB, badB, badB, false, false⟩ := by
        unfold out evalS4Direct; rw [bsel_true_eq hbox, bsel_false_eq ha0]
      rw [hout_step] at hok ⊢
      exact evalS4Direct_inner_aux vLoB sout useFlat hBlo hVlo hVlo_pos
        (Bmem_qToB vLoQ) hss_lean hok
    · have hout_ex : out.excluded = true := by
        unfold out evalS4Direct; rw [bsel_true_eq hbox, bsel_true_eq ha0]
      rw [if_pos hout_ex]
      have hamax_le0 : min (ratReal bHiQ) (1 - ratReal bLoQ) ≤ 0 := by
        have h := (qLe_sound ha0).2.2; rwa [hamax_eq, ratReal_zero] at h
      have hzero : S.v = 0 := by
        unfold FourierSection.v
        refine Finset.sum_eq_zero fun j _ => ?_
        have hle : S.a j ≤ 0 := (le_min ((S.a_le_β j).trans hBhi)
          ((direct_c_cap_le_one_sub S j).trans (by linarith))).trans hamax_le0
        simp [le_antisymm hle (S.a_nonneg j)]
      linarith

/-! ## 4. `FREE`, `SPLIT`, `m-BIG` Single-Side Bounds (`evalFreeSide`, `evalSideBound`) -/

/-- `m-BIG` variant taking a sharp upper bound `M_body_ub` on `I_body u s / u⁴` (from `iBodyUb5`),
instead of the closed-form `M_body δ s`. -/
private theorem mbig_S4_lower_bound_bodyUb {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) (B_big : Finset κ)
    {δ s w_sm_lo h_sm M_body_ub C_cos_ub : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hw : 0 < ∑ i : κ, c i ^ 2) (hwlo : 0 < w_sm_lo)
    (hF : ∀ y, |F y| ≤ 1)
    (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hcap : ∀ i : κ, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ δ)
    (hwsm : w_sm_lo ≤ (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / ∑ i : κ, c i ^ 2)
    (hsm_cap : ∀ i ∈ Finset.univ \ B_big, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ h_sm)
    (hMbody : ∀ u : ℝ, 0 < u → u ≤ δ → I_body u s / u ^ 4 ≤ M_body_ub)
    (hCcos : ∀ u_hat : ℝ, 0 < u_hat → u_hat ≤ h_sm / Real.sqrt w_sm_lo →
      I_cos u_hat (s / Real.sqrt w_sm_lo) / u_hat ^ 4 ≤ C_cos_ub)
    (hCcos_nn : 0 ≤ C_cos_ub) :
    let w := ∑ i : κ, c i ^ 2
    let cA := a0 * Real.sqrt (1 + s ^ 2) +
      I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) + I_exp (Real.pi / (2 * δ)) (w_sm_lo + s ^ 2)
    let M_mbig := M_body_ub + C_cos_ub / (w_sm_lo * Real.sqrt w_sm_lo)
    w ^ 2 * Real.sqrt w - cA * w ^ 2 ≤ M_mbig * pow_sum c 4 := by
  intro w cA M_mbig
  set sw : ℝ := Real.sqrt w
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w := Real.sq_sqrt hw.le
  let u : κ → ℝ := fun i => c i / sw
  have hnorm : ∑ i : κ, u i ^ 2 = 1 := by
    have h1 : ∑ i : κ, u i ^ 2 = (∑ i : κ, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rw [h1]; exact div_self hw.ne'
  have hucap : ∀ i : κ, |u i| ≤ δ := fun i => by
    dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hcap i
  have hwsm_u : w_sm_lo ≤ ∑ i ∈ Finset.univ \ B_big, u i ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ \ B_big, u i ^ 2 = (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rwa [h1]
  have hEabs : sw ≤ E (fun y => |radSum u y|) := by
    have h1 : E (fun y => F y * radSum u y) = sw := by
      have hrew : (fun y => F y * radSum u y) = fun y => (1 / sw) * (F y * radSum c y) := by
        funext y; unfold radSum; dsimp [u]
        have : ∑ i : κ, c i / sw * sgn (y i) = (1 / sw) * ∑ i : κ, c i * sgn (y i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [hrew, E_smul, hcorr, one_div_mul_eq_div]
      field_simp [hsw.ne']; linarith [hsw2]
    rw [← h1]
    exact E_mono fun y => by
      calc F y * radSum u y ≤ |F y * radSum u y| := le_abs_self _
        _ = |F y| * |radSum u y| := abs_mul _ _
        _ ≤ 1 * |radSum u y| := mul_le_mul_of_nonneg_right (hF y) (abs_nonneg _)
        _ = |radSum u y| := one_mul _
  have hmbig := mbig_fourier_bound u B_big hδ hs hwlo hnorm hucap hwsm_u
  have hbody_sum : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s ≤
      M_body_ub * (pow_sum c 4 / w ^ 2) := by
    have hpt : ∀ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s ≤ M_body_ub * u i ^ 4 := by
      intro i hi
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < |u i| := abs_pos.mpr hne
      have hev : I_body (u i) s = I_body |u i| s := by
        rcases le_total 0 (u i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, I_body_even]
      have hbd := hMbody |u i| hpos (hucap i)
      have hu4eq : |u i| ^ 4 = u i ^ 4 := by
        rw [show |u i| ^ 4 = (|u i| ^ 2) ^ 2 by ring, sq_abs, show u i ^ 4 = (u i ^ 2) ^ 2 by ring]
      rw [hev]
      have hbd' : I_body |u i| s / u i ^ 4 ≤ M_body_ub := by rwa [hu4eq] at hbd
      exact (div_le_iff₀ (by positivity : 0 < u i ^ 4)).mp hbd'
    calc ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s
        ≤ ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), M_body_ub * u i ^ 4 := Finset.sum_le_sum hpt
      _ = M_body_ub * ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 4 := (Finset.mul_sum _ _ _).symm
      _ = M_body_ub * (pow_sum c 4 / w ^ 2) := by
          congr 1
          have hfull : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 4 = ∑ i : κ, u i ^ 4 :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
              have : u i = 0 := by simpa using hi
              simp [this]
          rw [hfull]; unfold pow_sum; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by
            dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
  have hrpow_eq : w_sm_lo ^ (-(3 : ℝ) / 2) = 1 / (w_sm_lo * Real.sqrt w_sm_lo) := by
    rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hwlo.le,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hwlo, Real.rpow_one,
        ← Real.sqrt_eq_rpow, one_div]
  have hcos_sum : ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0),
      u i ^ 4 * Q_mbig w_sm_lo (u i) s ≤
      (C_cos_ub / (w_sm_lo * Real.sqrt w_sm_lo)) * (pow_sum c 4 / w ^ 2) := by
    have hpt : ∀ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0),
        u i ^ 4 * Q_mbig w_sm_lo (u i) s ≤
          (C_cos_ub / (w_sm_lo * Real.sqrt w_sm_lo)) * u i ^ 4 := by
      intro i hi
      have hi_sm : i ∈ Finset.univ \ B_big := (Finset.mem_filter.mp hi).1
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < |u i| := abs_pos.mpr hne
      have habs_le : |u i| ≤ h_sm := by dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hsm_cap i hi_sm
      have hQ_eq : Q_mbig w_sm_lo (u i) s = Q_mbig w_sm_lo |u i| s := by
        rcases le_total 0 (u i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Q_mbig_even]
      rw [hQ_eq, Q_mbig_rescale hwlo hpos.ne', hrpow_eq]
      have huhat_pos : 0 < |u i| / Real.sqrt w_sm_lo := div_pos hpos (Real.sqrt_pos.mpr hwlo)
      have huhat_le : |u i| / Real.sqrt w_sm_lo ≤ h_sm / Real.sqrt w_sm_lo :=
        div_le_div_of_nonneg_right habs_le (Real.sqrt_nonneg _)
      have hC := hCcos (|u i| / Real.sqrt w_sm_lo) huhat_pos huhat_le
      have hrew : (1 / (w_sm_lo * Real.sqrt w_sm_lo)) * C_cos_ub =
          C_cos_ub / (w_sm_lo * Real.sqrt w_sm_lo) := by ring
      have hmul := mul_le_mul_of_nonneg_left hC (div_nonneg zero_le_one (by positivity : 0 ≤ w_sm_lo * Real.sqrt w_sm_lo))
      nlinarith [show 0 ≤ u i ^ 4 by positivity]
    calc ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), u i ^ 4 * Q_mbig w_sm_lo (u i) s
        ≤ ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0),
            (C_cos_ub / (w_sm_lo * Real.sqrt w_sm_lo)) * u i ^ 4 := Finset.sum_le_sum hpt
      _ ≤ ∑ i : κ, (C_cos_ub / (w_sm_lo * Real.sqrt w_sm_lo)) * u i ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (div_nonneg hCcos_nn (by positivity)) (by positivity)
      _ = (C_cos_ub / (w_sm_lo * Real.sqrt w_sm_lo)) * (pow_sum c 4 / w ^ 2) := by
          rw [← Finset.mul_sum]; congr 1
          unfold pow_sum; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by
            dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
  have hcomb : sw - cA ≤ M_mbig * (pow_sum c 4 / w ^ 2) := by
    dsimp only [cA, M_mbig]; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg w)
  have hR : w ^ 2 * (M_mbig * (pow_sum c 4 / w ^ 2)) = M_mbig * pow_sum c 4 := by
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw.ne'
    calc w ^ 2 * (M_mbig * (pow_sum c 4 / w ^ 2))
        = M_mbig * (pow_sum c 4 * (w ^ 2 / w ^ 2)) := by ring
      _ = M_mbig * pow_sum c 4 := by rw [div_self hw2, mul_one]
  linarith

private lemma maxUb_ok_parts_s {a b : B} (h : (maxUb a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  unfold maxUb at h
  exact B_max_ok_parts (B_upperBall_ok_mp' h)

private lemma maxUb_ubOf_ge_left_s {a b : B} (h : (maxUb a b).ok = true) :
    a.ubOf ≤ (maxUb a b).ubOf := by
  unfold maxUb at h ⊢
  exact (le_max_left a.ubOf b.ubOf).trans
    (B_upperBall_ge (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b)) h)

private lemma maxUb_ubOf_ge_right_s {a b : B} (h : (maxUb a b).ok = true) :
    b.ubOf ≤ (maxUb a b).ubOf := by
  unfold maxUb at h ⊢
  exact (le_max_right a.ubOf b.ubOf).trans
    (B_upperBall_ge (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b)) h)

private lemma splitExcessLoop_acc_ok {uBB spanB sB mEffB : B} {nK : ℕ}
    (fr : List QPair) : ∀ (prevQ : QPair) (e2Acc : B) (isFirst : Bool),
      (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst fr).1.ok = true →
      (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst fr).2 = true →
      e2Acc.ok = true := by
  induction fr with
  | nil => intro _ _ _ h1 _; exact h1
  | cons fq rest ih =>
    intro prevQ e2Acc isFirst h1 h2
    cases hst : band (qLe prevQ fq) (qLe fq qOne)
    · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
        unfold splitExcessLoop; rw [bsel_false_eq hst]
      exact absurd (this.symm.trans h2) Bool.false_ne_true
    · set ulB := B.add uBB (B.mul spanB (qToB prevQ))
      set uhB := B.add uBB (B.mul spanB (qToB fq))
      set gUb := (B.add (iBodyPanelUb ulB uhB sB) (iCosIntervalUb ulB uhB sB nK)).upperBall
      cases hgu : gUb.ok
      · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
          unfold splitExcessLoop; rw [bsel_true_eq hst, bsel_false_eq hgu]
        exact absurd (this.symm.trans h2) Bool.false_ne_true
      · cases hle : B.le gUb mEffB
        · cases hf : isFirst
          · cases hpd : B.pos (B.sub ulB uBB)
            · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
                unfold splitExcessLoop
                rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_false_eq hle, bsel_false_eq hf, bsel_false_eq hpd]
              exact absurd (this.symm.trans h2) Bool.false_ne_true
            · have heq : splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest) =
                  splitExcessLoop uBB spanB sB mEffB nK fq
                    (maxUb e2Acc (B.div (B.mul (B.sub gUb mEffB) (B.powNat uhB.upperBall 4))
                      (B.sq (B.sub ulB uBB))).upperBall) false rest := by
                change bsel (band (qLe prevQ fq) (qLe fq qOne)) _ _ = _
                rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_false_eq hle, bsel_false_eq hf, bsel_true_eq hpd]
              rw [heq] at h1 h2
              exact (maxUb_ok_parts_s (ih _ _ false h1 h2)).1
          · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
              unfold splitExcessLoop
              rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_false_eq hle, bsel_true_eq hf]
            exact absurd (this.symm.trans h2) Bool.false_ne_true
        · have heq : splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest) =
              splitExcessLoop uBB spanB sB mEffB nK fq e2Acc false rest := by
            change bsel (band (qLe prevQ fq) (qLe fq qOne)) _ _ = _; rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_true_eq hle]
          rw [heq] at h1 h2
          exact ih _ _ false h1 h2

private lemma splitExcessLoop_e2_mono {uBB spanB sB mEffB : B} {nK : ℕ}
    (fr : List QPair) : ∀ (prevQ : QPair) (e2Acc : B) (isFirst : Bool),
      (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst fr).1.ok = true →
      (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst fr).2 = true →
      e2Acc.ubOf ≤ (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst fr).1.ubOf := by
  induction fr with
  | nil => intro _ _ _ _ _; exact le_rfl
  | cons fq rest ih =>
    intro prevQ e2Acc isFirst h1 h2
    cases hst : band (qLe prevQ fq) (qLe fq qOne)
    · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
        unfold splitExcessLoop; rw [bsel_false_eq hst]
      exact absurd (this.symm.trans h2) Bool.false_ne_true
    · set ulB := B.add uBB (B.mul spanB (qToB prevQ))
      set uhB := B.add uBB (B.mul spanB (qToB fq))
      set gUb := (B.add (iBodyPanelUb ulB uhB sB) (iCosIntervalUb ulB uhB sB nK)).upperBall
      cases hgu : gUb.ok
      · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
          unfold splitExcessLoop; rw [bsel_true_eq hst, bsel_false_eq hgu]
        exact absurd (this.symm.trans h2) Bool.false_ne_true
      · cases hle : B.le gUb mEffB
        · cases hf : isFirst
          · cases hpd : B.pos (B.sub ulB uBB)
            · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
                unfold splitExcessLoop
                rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_false_eq hle, bsel_false_eq hf, bsel_false_eq hpd]
              exact absurd (this.symm.trans h2) Bool.false_ne_true
            · set valB := (B.div (B.mul (B.sub gUb mEffB) (B.powNat uhB.upperBall 4))
                (B.sq (B.sub ulB uBB))).upperBall
              have heq : splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest) =
                  splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest := by
                change bsel (band (qLe prevQ fq) (qLe fq qOne)) _ _ = _
                rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_false_eq hle, bsel_false_eq hf, bsel_true_eq hpd]
              have h1' : (splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest).1.ok = true :=
                heq ▸ h1
              have h2' : (splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest).2 = true :=
                heq ▸ h2
              have hm_ok := splitExcessLoop_acc_ok rest fq (maxUb e2Acc valB) false h1' h2'
              have hr := (maxUb_ubOf_ge_left_s hm_ok).trans (ih fq (maxUb e2Acc valB) false h1' h2')
              have heq_ub : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc false (fq :: rest)).1.ubOf =
                  (splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest).1.ubOf := by
                have heq' : splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc false (fq :: rest) =
                    splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest := hf ▸ heq
                exact congrArg (fun p => p.1.ubOf) heq'
              rw [heq_ub]; exact hr
          · have : (splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest)).2 = false := by
              unfold splitExcessLoop
              rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_false_eq hle, bsel_true_eq hf]
            exact absurd (this.symm.trans h2) Bool.false_ne_true
        · have heq : splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst (fq :: rest) =
              splitExcessLoop uBB spanB sB mEffB nK fq e2Acc false rest := by
            change bsel (band (qLe prevQ fq) (qLe fq qOne)) _ _ = _; rw [bsel_true_eq hst, bsel_true_eq hgu, bsel_true_eq hle]
          have hr := ih fq e2Acc false (heq ▸ h1) (heq ▸ h2)
          rwa [← heq] at hr

private lemma splitExcessLoop_push_bound
    {uBB ulB uhB mEffB gUb e2Acc : B} {uB ulR uhR s mEff : ℝ}
    (huB_pos : 0 < uB) (huB_m : Bmem uBB uB) (hulB : Bmem ulB ulR) (huhB : Bmem uhB uhR)
    (hmEff_m : Bmem mEffB mEff) (hul_pos : 0 < ulR) (hle_lu : ulR ≤ uhR)
    (hpd : B.pos (B.sub ulB uBB) = true)
    (he2_nn : 0 ≤ e2Acc.ubOf)
    (hcov : ∀ u : ℝ, uB < u → u ≤ ulR → (g_fk u s - mEff) * u ^ 4 ≤ e2Acc.ubOf * (u - uB) ^ 2)
    (hg_on : ∀ u : ℝ, ulR < u → u ≤ uhR → g_fk u s ≤ gUb.ubOf)
    (hm_ok : (maxUb e2Acc (B.div (B.mul (B.sub gUb mEffB) (B.powNat uhB.upperBall 4))
      (B.sq (B.sub ulB uBB))).upperBall).ok = true) :
    let valB := (B.div (B.mul (B.sub gUb mEffB) (B.powNat uhB.upperBall 4))
      (B.sq (B.sub ulB uBB))).upperBall
    0 ≤ (maxUb e2Acc valB).ubOf ∧
      ∀ u : ℝ, uB < u → u ≤ uhR →
        (g_fk u s - mEff) * u ^ 4 ≤ (maxUb e2Acc valB).ubOf * (u - uB) ^ 2 := by
  intro valB
  have hval_ok : valB.ok = true := (maxUb_ok_parts_s hm_ok).2
  have hdiff_pos : 0 < ulR - uB := B.pos_sound hpd (Bmem_sub hulB huB_m)
  have huh_ok : uhB.upperBall.ok = true := by
    have hno := (B_div_ok_parts (B_upperBall_ok_mp' hval_ok)).1
    exact B_powNat_ok_mp' (B_mul_ok_parts hno).2
  have huh_le : uhR ≤ uhB.upperBall.ubOf := B_upperBall_ge huhB huh_ok
  have huh_nn : 0 ≤ uhR := hul_pos.le.trans hle_lu
  have hnum_le : 0 < gUb.ubOf - mEff → (gUb.ubOf - mEff) * uhR ^ 4 ≤
      valB.ubOf * (ulR - uB) ^ 2 := fun hgp => by
    have hm_raw := B_upperBall_ge (Bmem_div
      (Bmem_mul (Bmem_sub (Bmem_ubOf gUb) hmEff_m) (Bmem_powNat (Bmem_ubOf uhB.upperBall) 4))
      (Bmem_sq (Bmem_sub hulB huB_m))) hval_ok
    have hsq_pos : 0 < (ulR - uB) ^ 2 := sq_pos_of_pos hdiff_pos
    have hmul_ub := (div_le_iff₀ hsq_pos).mp hm_raw
    have hpow_le : uhR ^ 4 ≤ uhB.upperBall.ubOf ^ 4 := pow_le_pow_left₀ huh_nn huh_le 4
    exact (mul_le_mul_of_nonneg_left hpow_le hgp.le).trans hmul_ub
  have hml : e2Acc.ubOf ≤ (maxUb e2Acc valB).ubOf := maxUb_ubOf_ge_left_s hm_ok
  have hmr : valB.ubOf ≤ (maxUb e2Acc valB).ubOf := maxUb_ubOf_ge_right_s hm_ok
  have hm_nn : 0 ≤ (maxUb e2Acc valB).ubOf := he2_nn.trans hml
  refine ⟨hm_nn, fun u hu1 hu2 => ?_⟩
  rcases le_or_gt u ulR with hlo | hhi
  · exact (hcov u hu1 hlo).trans (mul_le_mul_of_nonneg_right hml (sq_nonneg (u - uB)))
  · have hgl := hg_on u hhi hu2
    have hsub_nn : ulR - uB ≤ u - uB := by linarith
    have hsq_le : (ulR - uB) ^ 2 ≤ (u - uB) ^ 2 := pow_le_pow_left₀ hdiff_pos.le hsub_nn 2
    rcases le_or_gt (g_fk u s - mEff) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans
        (mul_nonneg hm_nn (sq_nonneg _))
    · have hgu_pos : 0 < gUb.ubOf - mEff := by linarith
      have hu_nn : 0 ≤ u := huB_pos.le.trans hu1.le
      calc (g_fk u s - mEff) * u ^ 4
          ≤ (gUb.ubOf - mEff) * u ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (gUb.ubOf - mEff) * uhR ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_nn hu2 4) hgu_pos.le
        _ ≤ valB.ubOf * (ulR - uB) ^ 2 := hnum_le hgu_pos
        _ ≤ (maxUb e2Acc valB).ubOf * (ulR - uB) ^ 2 :=
            mul_le_mul_of_nonneg_right hmr (sq_nonneg _)
        _ ≤ (maxUb e2Acc valB).ubOf * (u - uB) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hm_nn

private lemma splitExcessLoop_sound {uBB spanB sB mEffB : B} {uB span s mEff : ℝ}
    (huB_pos : 0 < uB) (hspan_pos : 0 ≤ span) (hs : Bmem sB s)
    (huB_m : Bmem uBB uB) (hspan_m : Bmem spanB span) (hmEff_m : Bmem mEffB mEff)
    (nK : ℕ) (fr : List QPair) :
    ∀ (prevQ : QPair) (e2Acc : B) (isFirst : Bool),
      qOk prevQ = true → 0 ≤ ratReal prevQ →
      (∀ u : ℝ, uB < u → u ≤ uB + span * ratReal prevQ →
        (g_fk u s - mEff) * u ^ 4 ≤ e2Acc.ubOf * (u - uB) ^ 2) →
      (e2Acc.ok = true ∧ 0 ≤ e2Acc.ubOf) →
      let res := splitExcessLoop uBB spanB sB mEffB nK prevQ e2Acc isFirst fr
      res.1.ok = true → res.2 = true → 0 ≤ res.1.ubOf ∧
        ∀ u : ℝ, uB < u → u ≤ uB + span →
          (g_fk u s - mEff) * u ^ 4 ≤ res.1.ubOf * (u - uB) ^ 2 := by
  induction fr with
  | nil =>
    intro prevQ e2Acc _ _ _ hcov ⟨_, henn⟩ res _ hok
    unfold res splitExcessLoop at hok ⊢
    have hp1 : ratReal prevQ = 1 := by
      have h := (qEq_sound hok).2.2; rwa [ratReal_one] at h
    exact ⟨henn, fun u hu1 hu2 => hcov u hu1 (by rw [hp1, mul_one]; exact hu2)⟩
  | cons fq rest ih =>
    intro prevQ e2Acc isFirst _ hpnn hcov ⟨heok, henn⟩ res hok1 hok2
    cases hst : band (qLe prevQ fq) (qLe fq qOne)
    · have : res.2 = false := by unfold res splitExcessLoop; rw [bsel_false_eq hst]
      exact absurd (this.symm.trans hok2) Bool.false_ne_true
    · obtain ⟨hle_pf, _⟩ := band_eq_true_iff.mp hst
      have ⟨_, hfq_ok, hpf⟩ := qLe_sound hle_pf
      have hfq_nn : 0 ≤ ratReal fq := hpnn.trans hpf
      set ulB := B.add uBB (B.mul spanB (qToB prevQ))
      set uhB := B.add uBB (B.mul spanB (qToB fq))
      set ulR := uB + span * ratReal prevQ
      set uhR := uB + span * ratReal fq
      have hulB : Bmem ulB ulR := Bmem_add huB_m (Bmem_mul hspan_m (Bmem_qToB prevQ))
      have huhB : Bmem uhB uhR := Bmem_add huB_m (Bmem_mul hspan_m (Bmem_qToB fq))
      have hul_pos : 0 < ulR := by dsimp [ulR]; nlinarith
      set gUb := (B.add (iBodyPanelUb ulB uhB sB) (iCosIntervalUb ulB uhB sB nK)).upperBall
      cases hgu_ok : gUb.ok
      · have : res.2 = false := by
          unfold res splitExcessLoop; rw [bsel_true_eq hst, bsel_false_eq hgu_ok]
        exact absurd (this.symm.trans hok2) Bool.false_ne_true
      · have hg_on : ∀ u : ℝ, ulR < u → u ≤ uhR → g_fk u s ≤ gUb.ubOf := by
          intro u hu1 hu2
          obtain ⟨hb_ok, hc_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hgu_ok)
          have hu_pos : 0 < u := hul_pos.trans hu1
          have hb_ub := BUb_iBodyPanelUb hu_pos (BLb_mono hu1.le (BLb_of_Bmem hulB))
            (BUb_mono hu2 (BUb_of_Bmem huhB)) (BLb_of_Bmem hs) hb_ok
          have hc_ub := BUb_iCosIntervalUb hu_pos
            (fun h => lt_of_le_of_lt ((Bin_iff_Icc _ _).mp (hulB h)).1 hu1)
            (BUb_mono hu2 (BUb_of_Bmem huhB)) (BLb_of_Bmem hs) nK hc_ok
          have hsum := B_upperBall_ge (Bmem_add (Bmem_ubOf (iBodyPanelUb ulB uhB sB))
            (Bmem_ubOf (iCosIntervalUb ulB uhB sB nK))) hgu_ok
          unfold g_fk; rw [add_div]; linarith
        cases hle_m : B.le gUb mEffB
        · cases hf : isFirst
          · cases hpd : B.pos (B.sub ulB uBB)
            · have : res.2 = false := by
                have : res = (badB, false) := by
                  unfold res splitExcessLoop; rw [bsel_true_eq hst, bsel_true_eq hgu_ok, bsel_false_eq hle_m, bsel_false_eq hf, bsel_false_eq hpd]
                exact congrArg Prod.snd this
              exact absurd (this.symm.trans hok2) Bool.false_ne_true
            · set diffB := B.sub ulB uBB
              set numB := B.mul (B.sub gUb mEffB) (B.powNat uhB.upperBall 4)
              set valB := (B.div numB (B.sq diffB)).upperBall
              have hrec_eq : res =
                  splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest := by
                change bsel (band (qLe prevQ fq) (qLe fq qOne)) _ _ = _
                rw [bsel_true_eq hst, bsel_true_eq hgu_ok, bsel_false_eq hle_m, bsel_false_eq hf, bsel_true_eq hpd]
              have hok1' : (splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest).1.ok = true :=
                hrec_eq ▸ hok1
              have hok2' : (splitExcessLoop uBB spanB sB mEffB nK fq (maxUb e2Acc valB) false rest).2 = true :=
                hrec_eq ▸ hok2
              have hm_ok : (maxUb e2Acc valB).ok = true :=
                splitExcessLoop_acc_ok rest fq (maxUb e2Acc valB) false hok1' hok2'
              have hle_lu : ulR ≤ uhR := by dsimp [ulR, uhR]; nlinarith [hspan_pos, hpf]
              obtain ⟨hm_nn, hcov'⟩ := splitExcessLoop_push_bound huB_pos huB_m hulB huhB
                hmEff_m hul_pos hle_lu hpd henn hcov hg_on hm_ok
              have hres := ih fq (maxUb e2Acc valB) false hfq_ok hfq_nn hcov' ⟨hm_ok, hm_nn⟩ hok1' hok2'
              rw [hrec_eq]; exact hres
          · have : res.2 = false := by
              have : res = (badB, false) := by
                unfold res splitExcessLoop; rw [bsel_true_eq hst, bsel_true_eq hgu_ok, bsel_false_eq hle_m, bsel_true_eq hf]
              exact congrArg Prod.snd this
            exact absurd (this.symm.trans hok2) Bool.false_ne_true
        · have hrec_eq : res = splitExcessLoop uBB spanB sB mEffB nK fq e2Acc false rest := by
            change bsel (band (qLe prevQ fq) (qLe fq qOne)) _ _ = _
            rw [bsel_true_eq hst, bsel_true_eq hgu_ok, bsel_true_eq hle_m]
          have hgm : gUb.ubOf ≤ mEff := B.le_sound hle_m (Bmem_ubOf gUb) hmEff_m
          have hcov' : ∀ u : ℝ, uB < u → u ≤ uhR →
              (g_fk u s - mEff) * u ^ 4 ≤ e2Acc.ubOf * (u - uB) ^ 2 := by
            intro u hu1 hu2
            rcases le_or_gt u ulR with hlo | hhi
            · exact hcov u hu1 hlo
            · have h1 := (hg_on u hhi hu2).trans hgm
              exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (by positivity)).trans
                (mul_nonneg henn (sq_nonneg _))
          have hres := ih fq e2Acc false hfq_ok hfq_nn hcov' ⟨heok, henn⟩
            (hrec_eq ▸ hok1) (hrec_eq ▸ hok2)
          rw [hrec_eq]; exact hres

/-- Soundness of `evalFreeSide` on any `F : (κ → Bool) → ℝ`, `c : κ → ℝ` with `|F| ≤ 1`,
`E[F · radSum c] = w = ∑ c² ≥ wLo`, `∀ i, |c i| ≤ mRawHi`. -/
theorem evalFreeSide_sound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) {wLoB mRawHiB : B} {sQ : QPair} {nK : ℕ}
    (hF : ∀ y, |F y| ≤ 1) (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hwlo : BLb wLoB (∑ i : κ, c i ^ 2))
    (hmcap : ∀ i : κ, BUb mRawHiB |c i|) :
    let sp := evalFreeSide wLoB mRawHiB sQ nK
    sp.ok = true →
      sp.cAUb.ok = true ∧ sp.mUb.ok = true ∧ sp.eUb = B.zero ∧ 0 < sp.mUb.ubOf ∧
      fPow52 sp.cAUb.ubOf (∑ i : κ, c i ^ 2) / sp.mUb.ubOf ≤ pow_sum c 4 := by
  intro sp hok
  cases h0 : band (band (B.pos wLoB) (B.nonneg mRawHiB)) (band (qPos sQ) (Nat.blt 0 nK))
  · have : sp.ok = false := by unfold sp evalFreeSide; rw [bsel_false_eq h0]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hbw, hsq⟩ := band_eq_true_iff.mp h0
    obtain ⟨hpw, hnnm⟩ := band_eq_true_iff.mp hbw
    obtain ⟨hps, _⟩ := band_eq_true_iff.mp hsq
    obtain ⟨hwlo_ok, hwlo_pos⟩ := B_pos_ok hpw
    obtain ⟨hm_ok, _⟩ := B_nonneg_ok hnnm
    have ⟨_, hs_pos⟩ := qPos_sound hps
    set sB := qToB sQ
    set dHi := (B.div mRawHiB (B.sqrt wLoB)).upperBall
    cases hpd : B.pos dHi
    · have : sp.ok = false := by
        unfold sp evalFreeSide; rw [bsel_true_eq h0, bsel_false_eq hpd]
      exact absurd (this.symm.trans hok) Bool.false_ne_true
    · obtain ⟨hd_ok, hdLo_pos⟩ := B_pos_ok hpd
      have hsp_eq : sp = ⟨(B.add B.sqrt2DivPiBall (aFreeUb dHi sB)).upperBall,
          mFreeUb dHi sB nK, B.zero,
          band (band (B.add B.sqrt2DivPiBall (aFreeUb dHi sB)).upperBall.ok
            (mFreeUb dHi sB nK).ok) (B.pos (mFreeUb dHi sB nK))⟩ := by
        unfold sp evalFreeSide; rw [bsel_true_eq h0, bsel_true_eq hpd]
      rw [hsp_eq] at hok ⊢
      obtain ⟨hcm, hpm⟩ := band_eq_true_iff.mp hok
      obtain ⟨hcA_ok, hmUb_ok⟩ := band_eq_true_iff.mp hcm
      have hm_pos : 0 < (mFreeUb dHi sB nK).ubOf :=
        (B_pos_ok hpm).2.trans_le (B_lbOf_le_ubOf _)
      refine ⟨hcA_ok, hmUb_ok, rfl, hm_pos, ?_⟩
      set w := ∑ i : κ, c i ^ 2
      have hw_ge : wLoB.lbOf ≤ w := hwlo hwlo_ok
      have hw_pos : 0 < w := hwlo_pos.trans_le hw_ge
      have hδ_pos : 0 < dHi.ubOf := hdLo_pos.trans_le (B_lbOf_le_ubOf dHi)
      have hcap : ∀ i : κ, |c i| / Real.sqrt w ≤ dHi.ubOf := fun i => by
        have h1 : |c i| ≤ mRawHiB.ubOf := hmcap i hm_ok
        have h2 : mRawHiB.ubOf / Real.sqrt wLoB.lbOf ≤ dHi.ubOf :=
          B_upperBall_ge (Bmem_div (Bmem_ubOf mRawHiB) (Bmem_sqrt (Bmem_lbOf wLoB))) hd_ok
        have hm_nn : 0 ≤ mRawHiB.ubOf := (abs_nonneg (c i)).trans h1
        calc |c i| / Real.sqrt w ≤ mRawHiB.ubOf / Real.sqrt w :=
              div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ ≤ mRawHiB.ubOf / Real.sqrt wLoB.lbOf :=
              div_le_div_of_nonneg_left hm_nn (Real.sqrt_pos.mpr hwlo_pos) (Real.sqrt_le_sqrt hw_ge)
          _ ≤ dHi.ubOf := h2
      have hg_ub : ∀ u : ℝ, 0 < u → u ≤ dHi.ubOf →
          g_fk u (ratReal sQ) ≤ (mFreeUb dHi sB nK).ubOf :=
        fun u hu0 hle => BUb_mFreeUb_abs hu0.ne'
          (BUb_mono (by rwa [abs_of_pos hu0]) (BUb_of_Bmem (Bmem_ubOf dHi)))
          (BLb_of_Bmem (Bmem_qToB sQ)) nK hmUb_ok
      have ha_ub : a0 + A_free dHi.ubOf (ratReal sQ) ≤
          (B.add B.sqrt2DivPiBall (aFreeUb dHi sB)).upperBall.ubOf := by
        obtain ⟨_, ha_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hcA_ok)
        have haF := BUb_aFreeUb hδ_pos (BUb_of_Bmem (Bmem_ubOf dHi)) (Bmem_qToB sQ) ha_ok
        have ha0B : Bmem B.sqrt2DivPiBall a0 := Bmem_sqrt2DivPiBall
        have hadd := B_upperBall_ge (Bmem_add ha0B (Bmem_ubOf (aFreeUb dHi sB))) hcA_ok
        linarith
      have hfree := free_s_S4_lower_bound F c hδ_pos hs_pos hw_pos hF hcorr hcap hg_ub
      rw [div_le_iff₀ hm_pos]
      unfold fPow52
      change pow_sum c 2 ^ 2 * Real.sqrt (pow_sum c 2) -
          (a0 + A_free dHi.ubOf (ratReal sQ)) * pow_sum c 2 ^ 2 ≤
          (mFreeUb dHi sB nK).ubOf * pow_sum c 4 at hfree
      have hpw : pow_sum c 2 = w := rfl
      rw [hpw] at hfree
      have hcA_le : w ^ 2 * Real.sqrt w -
          (B.add B.sqrt2DivPiBall (aFreeUb dHi sB)).upperBall.ubOf * w ^ 2 ≤
          w ^ 2 * Real.sqrt w - (a0 + A_free dHi.ubOf (ratReal sQ)) * w ^ 2 := by
        nlinarith [sq_nonneg w]
      linarith

private lemma evalSideBound_split_sound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) {wLoB wHiB bHiB mRawHiB xsHiB : B}
    (sQ multQ : QPair) (fracs : List QPair) (nK : ℕ)
    (hF : ∀ y, |F y| ≤ 1) (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hwlo : BLb wLoB (∑ i : κ, c i ^ 2))
    (hwhi : BUb wHiB (∑ i : κ, c i ^ 2))
    (hwle1 : ∑ i : κ, c i ^ 2 ≤ 1)
    (hb_cap : ∀ i : κ, BUb mRawHiB |c i|) :
    let sp := evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.split sQ multQ fracs nK)
    sp.ok = true →
      sp.cAUb.ok = true ∧ sp.mUb.ok = true ∧ sp.eUb.ok = true ∧
      0 < sp.mUb.ubOf ∧ 0 ≤ sp.eUb.ubOf ∧
      fPow52 sp.cAUb.ubOf (∑ i : κ, c i ^ 2) / sp.mUb.ubOf -
        sp.eUb.ubOf * (∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2) ≤ pow_sum c 4 := by
  set w := ∑ i : κ, c i ^ 2
  set xExc := ∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2
  have hx_nn : 0 ≤ xExc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro sp hok
  cases h0 : band (band (band (B.pos wLoB) (B.le wLoB wHiB)) (B.nonneg bHiB))
                  (band (B.pos mRawHiB) (band (qPos sQ) (band (qLe qOne multQ) (Nat.blt 0 nK))))
  · have : sp.ok = false := by change (evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.split sQ multQ fracs nK)).ok = false; dsimp only [evalSideBound]; rw [bsel_false_eq h0]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hL, hR⟩ := band_eq_true_iff.mp h0
    obtain ⟨hww, hnn_b⟩ := band_eq_true_iff.mp hL
    obtain ⟨hpw, hwle⟩ := band_eq_true_iff.mp hww
    obtain ⟨hpm, hsm⟩ := band_eq_true_iff.mp hR
    obtain ⟨hps, hmn⟩ := band_eq_true_iff.mp hsm
    obtain ⟨hm1, _⟩ := band_eq_true_iff.mp hmn
    obtain ⟨hwlo_ok, hwlo_pos⟩ := B_pos_ok hpw
    have hwhi_ok := (B_le_ok hwle).2
    obtain ⟨hb_ok, hb_nn0⟩ := B_nonneg_ok hnn_b
    have hb_nn : 0 ≤ bHiB.ubOf := hb_nn0.trans (B_lbOf_le_ubOf bHiB)
    obtain ⟨hm_ok, hm_lb_pos⟩ := B_pos_ok hpm
    have ⟨_, hs_pos⟩ := qPos_sound hps
    have hmult_ge1 : 1 ≤ ratReal multQ := by
      have h := (qLe_sound hm1).2.2; rwa [ratReal_one] at h
    have hw_ge : wLoB.lbOf ≤ w := hwlo hwlo_ok
    have hw_le : w ≤ wHiB.ubOf := hwhi hwhi_ok
    have hw_pos : 0 < w := hwlo_pos.trans_le hw_ge
    set sB := qToB sQ
    set sw := B.sqrt wLoB
    set dHi := (B.div mRawHiB sw).upperBall
    set uB := (B.div bHiB sw).upperBall
    set cAB := (B.add B.sqrt2DivPiBall (aFreeUb dHi sB)).upperBall
    have hcap_of : dHi.ok = true → ∀ i : κ, |c i| / Real.sqrt w ≤ dHi.ubOf := fun hdok i => by
      have hcap := hb_cap i hm_ok
      have hm_nn : 0 ≤ mRawHiB.ubOf := (abs_nonneg (c i)).trans hcap
      calc |c i| / Real.sqrt w ≤ mRawHiB.ubOf / Real.sqrt w :=
            div_le_div_of_nonneg_right hcap (Real.sqrt_nonneg _)
        _ ≤ mRawHiB.ubOf / Real.sqrt wLoB.lbOf :=
            div_le_div_of_nonneg_left hm_nn (Real.sqrt_pos.mpr hwlo_pos) (Real.sqrt_le_sqrt hw_ge)
        _ ≤ dHi.ubOf := B_upperBall_ge (Bmem_div (Bmem_ubOf mRawHiB) (Bmem_sqrt (Bmem_lbOf wLoB))) hdok
    cases hdle : B.le dHi uB
    · -- Proper split (`uB < dHi`, needs `B.pos uB = true`):
      cases hpu : B.pos uB
      · have : sp.ok = false := by
          change (evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.split sQ multQ fracs nK)).ok = false; dsimp only [evalSideBound]; rw [bsel_true_eq h0, bsel_false_eq hdle, bsel_false_eq hpu]
        exact absurd (this.symm.trans hok) Bool.false_ne_true
      · obtain ⟨huB_ok, huB_lb_pos⟩ := B_pos_ok hpu
        set mB := mFreeUb uB sB nK
        set mEff := (B.mul mB (qToB multQ)).upperBall
        set span := B.sub dHi uB
        cases fracs with
        | nil =>
          have : sp.ok = false := by
            change (evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.split sQ multQ [] nK)).ok = false
            dsimp only [evalSideBound]
            rw [bsel_true_eq h0, bsel_false_eq hdle, bsel_true_eq hpu]
            have bf : ∀ (x y z : B) (a b c : Bool),
                (SideParams.mk x y z (band (band a (band b false)) c)).ok = false := by
              intro _ _ _ a b c; cases a <;> cases b <;> cases c <;> rfl
            exact bf _ _ _ _ _ _
          exact absurd (this.symm.trans hok) Bool.false_ne_true
        | cons f0 rest =>
          cases hf0 : qEq f0 qZero
          · have : sp.ok = false := by
              change (evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.split sQ multQ (f0 :: rest) nK)).ok = false
              dsimp only [evalSideBound]
              rw [bsel_true_eq h0, bsel_false_eq hdle, bsel_true_eq hpu, bsel_false_eq hf0]
              have bf : ∀ (x y z : B) (a b c : Bool),
                  (SideParams.mk x y z (band (band a (band b false)) c)).ok = false := by
                intro _ _ _ a b c; cases a <;> cases b <;> cases c <;> rfl
              exact bf _ _ _ _ _ _
            exact absurd (this.symm.trans hok) Bool.false_ne_true
          · have hf0_ok : qOk f0 = true := (qEq_sound hf0).1
            have hf0_eq : ratReal f0 = 0 := by
              have h := (qEq_sound hf0).2.2; rwa [ratReal_zero] at h
            rcases hlp : splitExcessLoop uB span sB mEff nK f0 B.zero true rest with ⟨e2, loopOk⟩
            set wCap := (B.min wHiB B.one).upperBall
            set eUb := (B.div (B.mul wCap e2) mEff).upperBall
            have hsp_eq : sp = ⟨cAB, mEff, eUb,
                band (band (band cAB.ok mEff.ok) (band (B.pos mEff) loopOk))
                     (band e2.ok (band wCap.ok eUb.ok))⟩ := by
              change evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.split sQ multQ (f0 :: rest) nK) = _; dsimp only [evalSideBound]; rw [bsel_true_eq h0, bsel_false_eq hdle, bsel_true_eq hpu, bsel_true_eq hf0, hlp]
            rw [hsp_eq] at hok ⊢
            obtain ⟨hA, hB⟩ := band_eq_true_iff.mp hok
            obtain ⟨hcm, hpm_lp⟩ := band_eq_true_iff.mp hA
            obtain ⟨hcA_ok, hmEff_ok⟩ := band_eq_true_iff.mp hcm
            obtain ⟨hpmEff, hloop_true⟩ := band_eq_true_iff.mp hpm_lp
            obtain ⟨he2_ok, hwe_ok⟩ := band_eq_true_iff.mp hB
            obtain ⟨hwCap_ok, heUb_ok⟩ := band_eq_true_iff.mp hwe_ok
            have hmEff_pos : 0 < mEff.ubOf := (B_pos_ok hpmEff).2.trans_le (B_lbOf_le_ubOf mEff)
            have huB_ge : bHiB.ubOf / Real.sqrt wLoB.lbOf ≤ uB.ubOf :=
              B_upperBall_ge (Bmem_div (Bmem_ubOf bHiB) (Bmem_sqrt (Bmem_lbOf wLoB))) huB_ok
            have hmB_ok : mB.ok = true := (B_mul_ok_parts (B_upperBall_ok_mp' hmEff_ok)).1
            have huB_pos : 0 < uB.ubOf := huB_lb_pos.trans_le (B_lbOf_le_ubOf uB)
            have hfree_on : ∀ u : ℝ, 0 < u → u ≤ uB.ubOf → g_fk u (ratReal sQ) ≤ mEff.ubOf := by
              intro u hu0 huu
              have h1 := BUb_mFreeUb_abs hu0.ne' (BUb_mono (by rwa [abs_of_pos hu0]) (BUb_of_Bmem (Bmem_ubOf uB)))
                (BLb_of_Bmem (Bmem_qToB sQ)) nK hmB_ok
              have hmb_nn : 0 ≤ mB.ubOf := by
                have hgn : 0 ≤ g_fk u (ratReal sQ) := by
                  unfold g_fk; exact div_nonneg (add_nonneg (I_body_nonneg hu0.ne') (I_cos_nonneg _ _)) (by positivity)
                exact hgn.trans h1
              have hm_ge : mB.ubOf ≤ mB.ubOf * ratReal multQ := le_mul_of_one_le_right hmb_nn hmult_ge1
              exact h1.trans (hm_ge.trans (B_upperBall_ge (Bmem_mul (Bmem_ubOf mB) (Bmem_qToB multQ)) hmEff_ok))
            have hd_ok : dHi.ok = true := by
              obtain ⟨_, ha_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hcA_ok)
              unfold aFreeUb at ha_ok
              cases hco : band (B.pos dHi) (B.nonneg sB)
              · rw [bsel_false_eq hco] at ha_ok; cases ha_ok
              · exact (B_pos_ok (band_eq_true_iff.mp hco).1).1
            have hd_lb_ge : mRawHiB.ubOf / Real.sqrt wLoB.lbOf ≤ dHi.ubOf :=
              B_upperBall_ge (Bmem_div (Bmem_ubOf mRawHiB) (Bmem_sqrt (Bmem_lbOf wLoB))) hd_ok
            have hd_pos' : 0 < dHi.ubOf :=
              lt_of_lt_of_le (div_pos (hm_lb_pos.trans_le (B_lbOf_le_ubOf mRawHiB))
                (Real.sqrt_pos.mpr hwlo_pos)) hd_lb_ge
            set uBR := bHiB.ubOf / Real.sqrt wLoB.lbOf
            have huBR_nn : 0 ≤ uBR := div_nonneg hb_nn (Real.sqrt_nonneg _)
            have hloop_res : 0 ≤ e2.ubOf ∧ ∀ u : ℝ, uB.ubOf < u → u ≤ dHi.ubOf →
                (g_fk u (ratReal sQ) - mEff.ubOf) * u ^ 4 ≤ e2.ubOf * (u - uB.ubOf) ^ 2 := by
              rcases le_or_gt (dHi.ubOf - uB.ubOf) 0 with hsp_le | hsp_pos
              · -- Trivial if `dHi.ubOf ≤ uB.ubOf`
                refine ⟨?_, fun u hu1 hu2 => by linarith⟩
                have hmono := splitExcessLoop_e2_mono (uBB := uB) (spanB := span) (sB := sB)
                  (mEffB := mEff) (nK := nK) rest f0 B.zero true
                  (by rw [hlp]; exact he2_ok) (by rw [hlp]; exact hloop_true)
                rw [hlp, B.zero_exact.2.2] at hmono
                exact hmono
              · have hsp_m : Bmem span (dHi.ubOf - uB.ubOf) := Bmem_sub (Bmem_ubOf dHi) (Bmem_ubOf uB)
                have hcov0 : ∀ u : ℝ, uB.ubOf < u → u ≤ uB.ubOf + (dHi.ubOf - uB.ubOf) * ratReal f0 →
                    (g_fk u (ratReal sQ) - mEff.ubOf) * u ^ 4 ≤ B.zero.ubOf * (u - uB.ubOf) ^ 2 := by
                  intro u hu1 hu2; rw [hf0_eq, mul_zero, add_zero] at hu2; linarith
                have hs_l := splitExcessLoop_sound huB_pos hsp_pos.le (Bmem_qToB sQ)
                  (Bmem_ubOf uB) hsp_m (Bmem_ubOf mEff) nK rest f0 B.zero true
                  hf0_ok (by rw [hf0_eq]) hcov0 ⟨rfl, by rw [B.zero_exact.2.2]⟩
                rw [hlp] at hs_l
                have hr := hs_l he2_ok hloop_true
                exact ⟨hr.1, fun u hu1 hu2 => hr.2 u hu1 (by linarith)⟩
            have he2_nn : 0 ≤ e2.ubOf := hloop_res.1
            have hminw_le : min wHiB.ubOf 1 ≤ wCap.ubOf :=
              B_upperBall_ge (Bmem_min (Bmem_ubOf wHiB) Bmem_one) hwCap_ok
            have hwcap_ge : w ≤ wCap.ubOf := (le_min hw_le hwle1).trans hminw_le
            have heUb_ge : wCap.ubOf * e2.ubOf / mEff.ubOf ≤ eUb.ubOf :=
              B_upperBall_ge (Bmem_div (Bmem_mul (Bmem_ubOf wCap) (Bmem_ubOf e2)) (Bmem_ubOf mEff)) heUb_ok
            have heUb_nn : 0 ≤ eUb.ubOf :=
              (div_nonneg (mul_nonneg (hw_pos.le.trans hwcap_ge) he2_nn) hmEff_pos.le).trans heUb_ge
            refine ⟨hcA_ok, hmEff_ok, heUb_ok, hmEff_pos, heUb_nn, ?_⟩
            have hex_on : ∀ u : ℝ, uBR < u → u ≤ dHi.ubOf →
                (g_fk u (ratReal sQ) - mEff.ubOf) * u ^ 4 ≤ e2.ubOf * (u - uBR) ^ 2 := by
              intro u hu1 hu2
              rcases le_or_gt u uB.ubOf with hle | hgt
              · have hup : 0 < u := lt_of_le_of_lt huBR_nn hu1
                have hf := hfree_on u hup hle
                exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) (by positivity)).trans
                  (mul_nonneg he2_nn (sq_nonneg _))
              · have h1 := hloop_res.2 u hgt hu2
                have hsq : (u - uB.ubOf) ^ 2 ≤ (u - uBR) ^ 2 :=
                  pow_le_pow_left₀ (by linarith) (by linarith) 2
                exact h1.trans (mul_le_mul_of_nonneg_left hsq he2_nn)
            have ha_ub : a0 + A_free dHi.ubOf (ratReal sQ) ≤ cAB.ubOf := by
              obtain ⟨_, ha_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hcA_ok)
              have haF := BUb_aFreeUb hd_pos' (BUb_of_Bmem (Bmem_ubOf dHi)) (Bmem_qToB sQ) ha_ok
              have hadd := B_upperBall_ge (Bmem_add Bmem_sqrt2DivPiBall (Bmem_ubOf (aFreeUb dHi sB))) hcA_ok
              unfold a0; linarith
            have hbase := split_S4_lower_bound F c (B_hi := bHiB.ubOf) (w_lo := wLoB.lbOf)
              (w_hi := wCap.ubOf) (δ := dHi.ubOf) (s := ratReal sQ)
              (M_eff := mEff.ubOf) (E₂ := e2.ubOf)
              hb_nn hwlo_pos hw_ge hwcap_ge hd_pos' hs_pos hmEff_pos he2_nn
              hF hcorr (hcap_of hd_ok) (fun u hu0 hu => hfree_on u hu0 (hu.trans huB_ge)) hex_on
            unfold fPow52
            have h1 : (w ^ 2 * Real.sqrt w - cAB.ubOf * w ^ 2) / mEff.ubOf ≤
                (w ^ 2 * Real.sqrt w - (a0 + A_free dHi.ubOf (ratReal sQ)) * w ^ 2) / mEff.ubOf :=
              div_le_div_of_nonneg_right (by nlinarith [sq_nonneg w]) hmEff_pos.le
            have h2 : (wCap.ubOf * e2.ubOf / mEff.ubOf) * xExc ≤ eUb.ubOf * xExc :=
              mul_le_mul_of_nonneg_right heUb_ge hx_nn
            linarith
    · -- `dHi ≤ uB`: reduces cleanly to `free_s_S4_lower_bound` with `eUb = 0`!
      set mB := bsel (B.pos uB) (mFreeUb uB sB nK) (mFreeUb dHi sB nK)
      have hsp_eq : sp = ⟨cAB, mB, B.zero, band (band cAB.ok mB.ok) (B.pos mB)⟩ := by
        change evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.split sQ multQ fracs nK) = _; dsimp only [evalSideBound]; rw [bsel_true_eq h0, bsel_true_eq hdle]
      rw [hsp_eq] at hok ⊢
      obtain ⟨hcm, hpmB⟩ := band_eq_true_iff.mp hok
      obtain ⟨hcA_ok, hmB_ok⟩ := band_eq_true_iff.mp hcm
      have hmB_pos : 0 < mB.ubOf := (B_pos_ok hpmB).2.trans_le (B_lbOf_le_ubOf mB)
      have hd_le_u : dHi.ubOf ≤ uB.ubOf := B.le_sound hdle (Bmem_ubOf dHi) (Bmem_ubOf uB)
      have hd_ok : dHi.ok = true := (B_le_ok hdle).1
      have hd_pos' : 0 < dHi.ubOf :=
        lt_of_lt_of_le (div_pos (hm_lb_pos.trans_le (B_lbOf_le_ubOf mRawHiB))
          (Real.sqrt_pos.mpr hwlo_pos))
          (B_upperBall_ge (Bmem_div (Bmem_ubOf mRawHiB) (Bmem_sqrt (Bmem_lbOf wLoB))) hd_ok)
      have hg_ub : ∀ u : ℝ, 0 < u → u ≤ dHi.ubOf →
          g_fk u (ratReal sQ) ≤ mB.ubOf := fun u hu0 hle => by
        refine BUb_bsel (fun _ => ?_) (fun _ => ?_) hmB_ok
        · exact BUb_mFreeUb_abs hu0.ne' (BUb_mono (by rw [abs_of_pos hu0]; exact hle.trans hd_le_u) (BUb_of_Bmem (Bmem_ubOf uB)))
            (BLb_of_Bmem (Bmem_qToB sQ)) nK
        · exact BUb_mFreeUb_abs hu0.ne' (BUb_mono (by rwa [abs_of_pos hu0]) (BUb_of_Bmem (Bmem_ubOf dHi)))
            (BLb_of_Bmem (Bmem_qToB sQ)) nK
      have ha_ub : a0 + A_free dHi.ubOf (ratReal sQ) ≤ cAB.ubOf := by
        obtain ⟨_, ha_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hcA_ok)
        have haF := BUb_aFreeUb hd_pos' (BUb_of_Bmem (Bmem_ubOf dHi)) (Bmem_qToB sQ) ha_ok
        have hadd := B_upperBall_ge (Bmem_add Bmem_sqrt2DivPiBall (Bmem_ubOf (aFreeUb dHi sB))) hcA_ok
        unfold a0; linarith
      have hfree := free_s_S4_lower_bound F c hd_pos' hs_pos hw_pos hF hcorr (hcap_of hd_ok) hg_ub
      have hpw : pow_sum c 2 = w := rfl
      rw [hpw] at hfree
      refine ⟨hcA_ok, hmB_ok, rfl, hmB_pos, by rw [B.zero_exact.2.2], ?_⟩
      rw [B.zero_exact.2.2, zero_mul, sub_zero, div_le_iff₀ hmB_pos]
      unfold fPow52
      have hdrop : w ^ 2 * Real.sqrt w - cAB.ubOf * w ^ 2 ≤
          w ^ 2 * Real.sqrt w - (a0 + A_free dHi.ubOf (ratReal sQ)) * w ^ 2 :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right ha_ub (sq_nonneg w)) _
      rw [mul_comm (pow_sum c 4) mB.ubOf]
      exact hdrop.trans hfree
private lemma evalSideBound_mbig_core {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) (B_big : Finset κ)
    {sQ : QPair} {nK : ℕ} {dHi hHi wSmLo : B}
    (hs_pos : 0 < ratReal sQ)
    (hδ_pos : 0 < dHi.ubOf) (hh_pos : 0 < hHi.ubOf)
    (hw_pos : 0 < ∑ i : κ, c i ^ 2) (hwsm_pos : 0 < wSmLo.lbOf)
    (hF : ∀ y, |F y| ≤ 1) (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hcap_d : ∀ i : κ, |c i| / Real.sqrt (∑ i : κ, c i ^ 2) ≤ dHi.ubOf)
    (hwsm_ge : wSmLo.lbOf ≤ (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / (∑ i : κ, c i ^ 2))
    (hsm_cap : ∀ i ∈ Finset.univ \ B_big, |c i| / Real.sqrt (∑ i : κ, c i ^ 2) ≤ hHi.ubOf)
    (bHiB : B) :
    let sB := qToB sQ
    let sqWsm := B.sqrt wSmLo
    let hEff := (B.div hHi sqWsm).upperBall
    let tCut := B.div B.halfPiBall dHi
    let s2 := B.sq sB
    let sig2 := B.add B.one s2
    let cAB := (B.add (B.mul B.sqrt2DivPiBall (B.sqrt sig2))
                      (B.add (iExpUb tCut sig2) (iExpUb tCut (B.add wSmLo s2)))).upperBall
    let mBody := iBodyUb5 dHi sB
    let sP := B.div sB sqWsm
    let cCos := iCosIntervalUb B.zero hEff sP nK
    let mCosSm := (B.div cCos (B.mul wSmLo sqWsm)).upperBall
    let mUb := (B.add mBody mCosSm).upperBall
    let sp : SideParams := ⟨cAB, mUb, B.zero, band (band cAB.ok mUb.ok) (B.pos mUb)⟩
    sp.ok = true →
      sp.cAUb.ok = true ∧ sp.mUb.ok = true ∧ sp.eUb.ok = true ∧
      0 < sp.mUb.ubOf ∧ 0 ≤ sp.eUb.ubOf ∧
      fPow52 sp.cAUb.ubOf (∑ i : κ, c i ^ 2) / sp.mUb.ubOf -
        sp.eUb.ubOf * (∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2) ≤ pow_sum c 4 := by
  intro sB sqWsm hEff tCut s2 sig2 cAB mBody sP cCos mCosSm mUb sp hok
  rw [show sp = SideParams.mk cAB mUb B.zero (band (band cAB.ok mUb.ok) (B.pos mUb)) from rfl] at hok ⊢
  rw [sp_mk_ok_eq] at hok
  rw [sp_mk_cA_eq, sp_mk_m_eq, sp_mk_e_eq]
  obtain ⟨hcm_ok, hpmUb⟩ := band_eq_true_iff.mp hok
  obtain ⟨hcA_ok, hmUb_ok⟩ := band_eq_true_iff.mp hcm_ok
  have hmUb_pos : 0 < mUb.ubOf := (B_pos_ok hpmUb).2.trans_le (B_lbOf_le_ubOf mUb)
  refine ⟨hcA_ok, hmUb_ok, B.zero_exact.1, hmUb_pos, by rw [B.zero_exact.2.2], ?_⟩
  rw [B.zero_exact.2.2, zero_mul, sub_zero]
  set δ := dHi.ubOf
  set w := ∑ i : κ, c i ^ 2
  obtain ⟨hmb_ok, hmc_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hmUb_ok)
  obtain ⟨hcCos_ok, _⟩ := B_div_ok_parts (B_upperBall_ok_mp' hmc_ok)
  have hMbody : ∀ u : ℝ, 0 < u → u ≤ δ → I_body u (ratReal sQ) / u ^ 4 ≤ mBody.ubOf :=
    fun u hu0 huδ => BUb_iBodyUb5 hu0 (fun _ => huδ) (BLb_of_Bmem (Bmem_qToB sQ)) hmb_ok
  have hCcos : ∀ u_hat : ℝ, 0 < u_hat → u_hat ≤ hHi.ubOf / Real.sqrt wSmLo.lbOf →
      I_cos u_hat (ratReal sQ / Real.sqrt wSmLo.lbOf) / u_hat ^ 4 ≤ cCos.ubOf := by
    intro uhat hu0 huh
    refine BUb_iCosIntervalUb hu0 (fun _ => by rw [B.zero_exact.2.1]; exact hu0) ?_ ?_ nK hcCos_ok
    · intro hok'; exact huh.trans (B_upperBall_ge
        (Bmem_div (Bmem_ubOf hHi) (Bmem_sqrt (Bmem_lbOf wSmLo))) hok')
    · exact BLb_of_Bmem (Bmem_div (Bmem_qToB sQ) (Bmem_sqrt (Bmem_lbOf wSmLo)))
  have hCcos_nn : 0 ≤ cCos.ubOf := by
    have hu := div_pos hh_pos (Real.sqrt_pos.mpr hwsm_pos)
    exact (div_nonneg (I_cos_nonneg _ _) (pow_nonneg hu.le 4)).trans (hCcos _ hu le_rfl)
  have hbase := mbig_S4_lower_bound_bodyUb F c B_big hδ_pos hs_pos hw_pos hwsm_pos
    hF hcorr hcap_d hwsm_ge hsm_cap hMbody hCcos hCcos_nn
  obtain ⟨_, hie_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp' hcA_ok)
  obtain ⟨he1_ok, he2_ok⟩ := B_add_ok_parts hie_ok
  have htCut_m : Bmem tCut (Real.pi / (2 * δ)) := by
    have h := Bmem_div Bmem_halfPiBall (Bmem_ubOf dHi)
    rwa [show Real.pi / 2 / δ = Real.pi / (2 * δ) by ring] at h
  have hsig2_m : Bmem sig2 (1 + ratReal sQ ^ 2) := Bmem_add Bmem_one (Bmem_sq (Bmem_qToB sQ))
  have hwsm2_m : Bmem (B.add wSmLo s2) (wSmLo.lbOf + ratReal sQ ^ 2) :=
    Bmem_add (Bmem_lbOf wSmLo) (Bmem_sq (Bmem_qToB sQ))
  have hcA_ge : a0 * Real.sqrt (1 + ratReal sQ ^ 2) +
      I_exp (Real.pi / (2 * δ)) (1 + ratReal sQ ^ 2) +
      I_exp (Real.pi / (2 * δ)) (wSmLo.lbOf + ratReal sQ ^ 2) ≤ cAB.ubOf := by
    have h1 := BUb_iExpUb htCut_m hsig2_m he1_ok
    have h2 := BUb_iExpUb htCut_m hwsm2_m he2_ok
    have htot := B_upperBall_ge (Bmem_add (Bmem_mul Bmem_sqrt2DivPiBall (Bmem_sqrt hsig2_m))
      (Bmem_add (Bmem_ubOf _) (Bmem_ubOf _))) hcA_ok
    unfold a0; linarith
  have hmCosSm_ge : cCos.ubOf / (wSmLo.lbOf * Real.sqrt wSmLo.lbOf) ≤ mCosSm.ubOf :=
    B_upperBall_ge (Bmem_div (Bmem_ubOf cCos)
      (Bmem_mul (Bmem_lbOf wSmLo) (Bmem_sqrt (Bmem_lbOf wSmLo)))) hmc_ok
  have hmUb_ge : mBody.ubOf + cCos.ubOf / (wSmLo.lbOf * Real.sqrt wSmLo.lbOf) ≤ mUb.ubOf :=
    (add_le_add le_rfl hmCosSm_ge).trans
      (B_upperBall_ge (Bmem_add (Bmem_ubOf mBody) (Bmem_ubOf mCosSm)) hmUb_ok)
  have hpow_nn : 0 ≤ pow_sum c 4 := by
    unfold pow_sum; exact Finset.sum_nonneg fun i _ =>
      pow_nonneg (sq_nonneg (c i)) 2 |> fun h => by rwa [show (c i ^ 2) ^ 2 = c i ^ 4 by ring] at h
  rw [div_le_iff₀ hmUb_pos]
  unfold fPow52
  calc w ^ 2 * Real.sqrt w - cAB.ubOf * w ^ 2
      ≤ w ^ 2 * Real.sqrt w - (a0 * Real.sqrt (1 + ratReal sQ ^ 2) +
          I_exp (Real.pi / (2 * δ)) (1 + ratReal sQ ^ 2) +
          I_exp (Real.pi / (2 * δ)) (wSmLo.lbOf + ratReal sQ ^ 2)) * w ^ 2 :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hcA_ge (sq_nonneg w)) _
    _ ≤ (mBody.ubOf + cCos.ubOf / (wSmLo.lbOf * Real.sqrt wSmLo.lbOf)) * pow_sum c 4 := hbase
    _ ≤ mUb.ubOf * pow_sum c 4 := mul_le_mul_of_nonneg_right hmUb_ge hpow_nn
    _ = pow_sum c 4 * mUb.ubOf := mul_comm _ _

private lemma evalSideBound_mbig_sound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) {wLoB wHiB bHiB mRawHiB xsHiB : B}
    (m : ℕ) (sQ : QPair) (nK : ℕ)
    (hF : ∀ y, |F y| ≤ 1) (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hwlo : BLb wLoB (∑ i : κ, c i ^ 2))
    (hb2_cap : ∀ i : κ, |c i| ≤ 2 * bHiB.ubOf)
    (hxs : BUb xsHiB (∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2)) :
    let sp := evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.mbig m sQ nK)
    sp.ok = true →
      sp.cAUb.ok = true ∧ sp.mUb.ok = true ∧ sp.eUb.ok = true ∧
      0 < sp.mUb.ubOf ∧ 0 ≤ sp.eUb.ubOf ∧
      fPow52 sp.cAUb.ubOf (∑ i : κ, c i ^ 2) / sp.mUb.ubOf -
        sp.eUb.ubOf * (∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2) ≤ pow_sum c 4 := by
  set w := ∑ i : κ, c i ^ 2
  set xExc := ∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2
  have hx_nn : 0 ≤ xExc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro sp hok
  cases hm0 : Nat.beq m 0
  · -- `m ≥ 1`:
    have hm_pos : 0 < m := by
      rcases m with _ | m'
      · simp at hm0
      · omega
    cases h0 : band (band (B.pos wLoB) (B.nonneg bHiB))
        (band (B.nonneg xsHiB) (band (qPos sQ) (Nat.blt 0 nK)))
    · have hsp_bad : sp = ⟨badB, badB, badB, false⟩ :=
        (bsel_false_eq hm0).trans (bsel_false_eq h0)
      have hbad : (SideParams.mk badB badB badB false).ok = true := hsp_bad ▸ hok
      rw [sp_mk_ok_eq] at hbad; cases hbad
    · obtain ⟨hbw, hxs_q⟩ := band_eq_true_iff.mp h0
      obtain ⟨hpw, hnn_b⟩ := band_eq_true_iff.mp hbw
      obtain ⟨hnn_xs, hsq⟩ := band_eq_true_iff.mp hxs_q
      obtain ⟨hps, _⟩ := band_eq_true_iff.mp hsq
      obtain ⟨hwlo_ok, hwlo_pos⟩ := B_pos_ok hpw
      obtain ⟨hb_ok, hb_nn0⟩ := B_nonneg_ok hnn_b
      have hb_nn : 0 ≤ bHiB.ubOf := hb_nn0.trans (B_lbOf_le_ubOf bHiB)
      obtain ⟨hxs_ok, _⟩ := B_nonneg_ok hnn_xs
      have ⟨_, hs_pos⟩ := qPos_sound hps
      set sB := qToB sQ
      set sw := B.sqrt wLoB
      set mRB := B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg xsHiB))
      set dHi := (B.div mRB sw).upperBall
      set hRB := B.min (B.scalePow2 bHiB 1)
        (B.add bHiB (B.sqrtNonneg (B.div xsHiB (B.ofInt (Int.ofNat (Nat.add m 1))))))
      set hHi := (B.div hRB sw).upperBall
      set mB := B.ofInt (Int.ofNat m)
      set vb1 := B.mul (B.ofInt (Int.ofNat (Nat.mul 4 m))) (B.sq bHiB)
      set vb2 := B.sq (B.add (B.mul (B.sqrt mB) bHiB) (B.sqrtNonneg xsHiB))
      set vbRaw := bestUb vb1 vb2
      set wSmLo := (B.sub B.one (B.div vbRaw wLoB)).lowerBall
      cases hcond : band (band (B.pos dHi) (B.pos hHi)) (B.pos wSmLo)
      · have hsp_bad : sp = ⟨badB, badB, badB, false⟩ :=
          (bsel_false_eq hm0).trans ((bsel_true_eq h0).trans (bsel_false_eq hcond))
        have hbad : (SideParams.mk badB badB badB false).ok = true := hsp_bad ▸ hok
        rw [sp_mk_ok_eq] at hbad; cases hbad
      · obtain ⟨hdh, hpwsm⟩ := band_eq_true_iff.mp hcond
        obtain ⟨hpd, hph⟩ := band_eq_true_iff.mp hdh
        obtain ⟨hd_ok, hd_lb_pos⟩ := B_pos_ok hpd
        obtain ⟨hh_ok, hh_lb_pos⟩ := B_pos_ok hph
        obtain ⟨hwsm_ok, hwsm_pos⟩ := B_pos_ok hpwsm
        have hvb_div_ok : (B.div vbRaw wLoB).ok = true :=
          (B_sub_ok_parts (B_lowerBall_ok_mp' hwsm_ok)).2
        have hvb_ok : vbRaw.ok = true := (B_div_ok_parts hvb_div_ok).1
        have hw_ge : wLoB.lbOf ≤ w := hwlo hwlo_ok
        have hw_pos : 0 < w := hwlo_pos.trans_le hw_ge
        have hx_ub : xExc ≤ xsHiB.ubOf := hxs hxs_ok
        have hxs_nn : 0 ≤ xsHiB.ubOf := hx_nn.trans hx_ub
        have hvb_ub : min (4 * (m : ℝ) * bHiB.ubOf ^ 2)
            ((Real.sqrt m * bHiB.ubOf + Real.sqrt xExc) ^ 2) ≤ vbRaw.ubOf := by
          have h1 : BUb vb1 (4 * (m : ℝ) * bHiB.ubOf ^ 2) := by
            have hm4 := Bmem_mul (Bmem_natCast (4 * m)) (Bmem_sq (Bmem_ubOf bHiB))
            have hcast : ((4 * m : ℕ) : ℝ) * bHiB.ubOf ^ 2 = 4 * (m : ℝ) * bHiB.ubOf ^ 2 := by
              push_cast; ring
            rw [hcast] at hm4; exact BUb_of_Bmem hm4
          have h2 : BUb vb2 ((Real.sqrt m * bHiB.ubOf + Real.sqrt xExc) ^ 2) := by
            have hle : (Real.sqrt m * bHiB.ubOf + Real.sqrt xExc) ^ 2 ≤
                (Real.sqrt m * bHiB.ubOf + Real.sqrt xsHiB.ubOf) ^ 2 :=
              pow_le_pow_left₀
                (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb_nn) (Real.sqrt_nonneg _))
                (add_le_add le_rfl (Real.sqrt_le_sqrt hx_ub)) 2
            refine BUb_mono hle (BUb_of_Bmem (Bmem_sq (Bmem_add
              (Bmem_mul (Bmem_sqrt (Bmem_natCast m)) (Bmem_ubOf bHiB))
              (Bmem_sqrtNonneg_sound hxs_nn (Bmem_ubOf xsHiB)))))
          exact BUb_bestUb (BUb_mono (min_le_left _ _) h1) (BUb_mono (min_le_right _ _) h2) hvb_ok
        have hwsm_le : wSmLo.lbOf ≤ 1 - vbRaw.ubOf / wLoB.lbOf :=
          B_lowerBall_le (Bmem_sub Bmem_one (Bmem_div (Bmem_ubOf vbRaw) (Bmem_lbOf wLoB))) hwsm_ok
        have hvb_lt_w : vbRaw.ubOf < w := by
          have : 0 < 1 - vbRaw.ubOf / wLoB.lbOf := hwsm_pos.trans_le hwsm_le
          have : vbRaw.ubOf < wLoB.lbOf := (div_lt_one hwlo_pos).mp (by linarith)
          linarith
        have hm_le_card : m ≤ Fintype.card κ := by
          by_contra hlt
          push Not at hlt
          have hv_all := mbig_v_big_le c Finset.univ (m := m) (B_hi := bHiB.ubOf)
            (by simpa using hlt.le) hb_nn hb2_cap
          linarith [hv_all.trans hvb_ub]
        obtain ⟨B_big, hBcard, hBtop⟩ := exists_top_m_finset c hm_le_card
        have hv_big := mbig_v_big_le c B_big (m := m) (B_hi := bHiB.ubOf) hBcard.le hb_nn hb2_cap
        have hwsm_ge : wSmLo.lbOf ≤ (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / w := by
          have hsum_split : ∑ i ∈ B_big, c i ^ 2 + ∑ i ∈ Finset.univ \ B_big, c i ^ 2 = w := by
            rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ B_big)
          have h1 : (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / w =
              1 - (∑ i ∈ B_big, c i ^ 2) / w := by
            rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hw_pos.ne']; linarith
          rw [h1]
          have h2 : (∑ i ∈ B_big, c i ^ 2) / w ≤ vbRaw.ubOf / wLoB.lbOf := by
            have hvb_nn : 0 ≤ vbRaw.ubOf :=
              (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hv_big.trans hvb_ub)
            calc (∑ i ∈ B_big, c i ^ 2) / w ≤ vbRaw.ubOf / w :=
                  div_le_div_of_nonneg_right (hv_big.trans hvb_ub) hw_pos.le
              _ ≤ vbRaw.ubOf / wLoB.lbOf :=
                  div_le_div_of_nonneg_left hvb_nn hwlo_pos hw_ge
          linarith
        set sqWsm := B.sqrt wSmLo
        set hEff := (B.div hHi sqWsm).upperBall
        set tCut := B.div B.halfPiBall dHi
        set s2 := B.sq sB
        set sig2 := B.add B.one s2
        set cAB := (B.add (B.mul B.sqrt2DivPiBall (B.sqrt sig2))
                          (B.add (iExpUb tCut sig2) (iExpUb tCut (B.add wSmLo s2)))).upperBall
        set mBody := iBodyUb5 dHi sB
        set sP := B.div sB sqWsm
        set cCos := iCosIntervalUb B.zero hEff sP nK
        set mCosSm := (B.div cCos (B.mul wSmLo sqWsm)).upperBall
        set mUb := (B.add mBody mCosSm).upperBall
        have hsp_eq : sp = ⟨cAB, mUb, B.zero, band (band cAB.ok mUb.ok) (B.pos mUb)⟩ :=
          (bsel_false_eq hm0).trans ((bsel_true_eq h0).trans (bsel_true_eq hcond))
        have hδ_pos : 0 < dHi.ubOf := hd_lb_pos.trans_le (B_lbOf_le_ubOf dHi)
        have hh_pos : 0 < hHi.ubOf := hh_lb_pos.trans_le (B_lbOf_le_ubOf hHi)
        have hcap_d : ∀ i : κ, |c i| / Real.sqrt w ≤ dHi.ubOf := fun i => by
          have hci : |c i| ≤ min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt xsHiB.ubOf) := by
            refine le_min (hb2_cap i) ?_
            have hp : YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2 ≤ xExc :=
              Finset.single_le_sum (f := fun j => YuQ9.Fourier.posPart (|c j| - bHiB.ubOf) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            have hsq : YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ≤ Real.sqrt xExc := by
              have hnn : 0 ≤ YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) := le_max_right _ _
              rw [← Real.sqrt_sq hnn]
              exact Real.sqrt_le_sqrt hp
            have : |c i| - bHiB.ubOf ≤ YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) := le_max_left _ _
            linarith [Real.sqrt_le_sqrt hx_ub]
          have hmR : Bmem mRB (min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt xsHiB.ubOf)) :=
            Bmem_min (Bmem_double (Bmem_ubOf bHiB))
              (Bmem_add (Bmem_ubOf bHiB) (Bmem_sqrtNonneg_sound hxs_nn (Bmem_ubOf xsHiB)))
          have hle := B_upperBall_ge (Bmem_div hmR (Bmem_sqrt (Bmem_lbOf wLoB))) hd_ok
          calc |c i| / Real.sqrt w ≤
                min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt xsHiB.ubOf) / Real.sqrt w :=
              div_le_div_of_nonneg_right hci (Real.sqrt_nonneg _)
            _ ≤ min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt xsHiB.ubOf) / Real.sqrt wLoB.lbOf :=
              div_le_div_of_nonneg_left
                (le_min (mul_nonneg zero_le_two hb_nn) (add_nonneg hb_nn (Real.sqrt_nonneg _)))
                (Real.sqrt_pos.mpr hwlo_pos) (Real.sqrt_le_sqrt hw_ge)
            _ ≤ dHi.ubOf := hle
        have hsm_cap : ∀ i ∈ Finset.univ \ B_big, |c i| / Real.sqrt w ≤ hHi.ubOf := fun i hi => by
          have hni : i ∉ B_big := (Finset.mem_sdiff.mp hi).2
          have hsm := mbig_small_cap_le c B_big hBcard hni (fun j hj => hBtop i hni j hj) hb2_cap
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_pos m
          have hle_xs : Real.sqrt (xExc / ((m : ℝ) + 1)) ≤ Real.sqrt (xsHiB.ubOf / ((m : ℝ) + 1)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx_ub hm1_pos.le)
          have hdivB : Bmem (B.div xsHiB (B.ofInt (Int.ofNat (m + 1)))) (xsHiB.ubOf / ((m : ℝ) + 1)) := by
            have h := Bmem_div (Bmem_ubOf xsHiB) (Bmem_natCast (m + 1))
            rwa [Nat.cast_add, Nat.cast_one] at h
          have hhR : Bmem hRB (min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt (xsHiB.ubOf / ((m : ℝ) + 1)))) :=
            Bmem_min (Bmem_double (Bmem_ubOf bHiB))
              (Bmem_add (Bmem_ubOf bHiB) (Bmem_sqrtNonneg_sound (div_nonneg hxs_nn hm1_pos.le) hdivB))
          have hle := B_upperBall_ge (Bmem_div hhR (Bmem_sqrt (Bmem_lbOf wLoB))) hh_ok
          calc |c i| / Real.sqrt w ≤
                min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt (xsHiB.ubOf / ((m : ℝ) + 1))) / Real.sqrt w :=
              div_le_div_of_nonneg_right (hsm.trans (min_le_min_left _ (by linarith))) (Real.sqrt_nonneg _)
            _ ≤ min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt (xsHiB.ubOf / ((m : ℝ) + 1))) / Real.sqrt wLoB.lbOf :=
              div_le_div_of_nonneg_left
                (le_min (mul_nonneg zero_le_two hb_nn) (add_nonneg hb_nn (Real.sqrt_nonneg _)))
                (Real.sqrt_pos.mpr hwlo_pos) (Real.sqrt_le_sqrt hw_ge)
            _ ≤ hHi.ubOf := hle
        rw [hsp_eq] at hok ⊢
        exact evalSideBound_mbig_core F c B_big (sQ := sQ) (nK := nK)
          hs_pos hδ_pos hh_pos hw_pos hwsm_pos hF hcorr hcap_d hwsm_ge hsm_cap bHiB hok
  · -- `m = 0`: reduces directly to `evalFreeSide` with `mRaw := min(2 bHi, bHi + √xsHi)`
    have hcap0 : ∀ i : κ, BUb (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg xsHiB))) |c i| := by
      intro i hok_m
      obtain ⟨_, h2_ok⟩ := B_min_ok_parts hok_m
      obtain ⟨_, hsq_ok⟩ := B_add_ok_parts h2_ok
      have hxs_ok : xsHiB.ok = true := by
        have heq : (B.sqrtNonneg xsHiB).ok = band xsHiB.ok (B.sqrtNonnegV xsHiB) := rfl
        rw [heq] at hsq_ok; exact (band_eq_true_iff.mp hsq_ok).1
      have hx_ub : xExc ≤ xsHiB.ubOf := hxs hxs_ok
      have hxs_nn : 0 ≤ xsHiB.ubOf := hx_nn.trans hx_ub
      have hci : |c i| ≤ min (2 * bHiB.ubOf) (bHiB.ubOf + Real.sqrt xsHiB.ubOf) := by
        refine le_min (hb2_cap i) ?_
        have hp : YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2 ≤ xExc :=
          Finset.single_le_sum (f := fun j => YuQ9.Fourier.posPart (|c j| - bHiB.ubOf) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq : YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ≤ Real.sqrt xExc := by
          have hnn : 0 ≤ YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) := le_max_right _ _
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt hp
        have : |c i| - bHiB.ubOf ≤ YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) := le_max_left _ _
        linarith [Real.sqrt_le_sqrt hx_ub]
      have hm := Bmem_min (Bmem_double (Bmem_ubOf bHiB))
        (Bmem_add (Bmem_ubOf bHiB) (Bmem_sqrtNonneg_sound hxs_nn (Bmem_ubOf xsHiB))) hok_m
      exact hci.trans ((Bin_iff_Icc _ _).mp hm).2
    have hsp_eq : sp = evalFreeSide wLoB
        (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg xsHiB))) sQ nK := by
      change evalSideBound wLoB wHiB bHiB mRawHiB xsHiB (.mbig m sQ nK) = _
      dsimp only [evalSideBound]; rw [bsel_true_eq hm0]
    rw [hsp_eq] at hok ⊢
    have hf := evalFreeSide_sound F c hF hcorr hwlo hcap0 hok
    refine ⟨hf.1, hf.2.1, ?_, hf.2.2.2.1, ?_, ?_⟩
    · rw [hf.2.2.1]; rfl
    · rw [hf.2.2.1, B.zero_exact.2.2]
    · rw [hf.2.2.1, B.zero_exact.2.2, zero_mul, sub_zero]; exact hf.2.2.2.2

/-- Soundness of `evalSideBound` covering ALL 3 constructors (`free`, `split`, `mbig`)! -/
theorem evalSideBound_sound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) {wLoB wHiB bHiB mRawHiB xsHiB : B}
    (cert : SideCert)
    (hF : ∀ y, |F y| ≤ 1) (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hwlo : BLb wLoB (∑ i : κ, c i ^ 2))
    (hwhi : BUb wHiB (∑ i : κ, c i ^ 2))
    (hwle1 : ∑ i : κ, c i ^ 2 ≤ 1)
    (hb_cap : ∀ i : κ, BUb mRawHiB |c i|)
    (hb2_cap : ∀ i : κ, |c i| ≤ 2 * bHiB.ubOf)
    (hxs : BUb xsHiB (∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2)) :
    let sp := evalSideBound wLoB wHiB bHiB mRawHiB xsHiB cert
    sp.ok = true →
      sp.cAUb.ok = true ∧ sp.mUb.ok = true ∧ sp.eUb.ok = true ∧
      0 < sp.mUb.ubOf ∧ 0 ≤ sp.eUb.ubOf ∧
      fPow52 sp.cAUb.ubOf (∑ i : κ, c i ^ 2) / sp.mUb.ubOf -
        sp.eUb.ubOf * (∑ i : κ, YuQ9.Fourier.posPart (|c i| - bHiB.ubOf) ^ 2) ≤ pow_sum c 4 := by
  cases cert with
  | free sQ nK =>
    intro sp hok
    have hf := evalFreeSide_sound F c hF hcorr hwlo hb_cap hok
    have hsp_e : sp.eUb = B.zero := hf.2.2.1
    refine ⟨hf.1, hf.2.1, ?_, hf.2.2.2.1, ?_, ?_⟩
    · rw [hsp_e]; exact B.zero_exact.1
    · rw [hsp_e, B.zero_exact.2.2]
    · rw [hsp_e, B.zero_exact.2.2, zero_mul, sub_zero]; exact hf.2.2.2.2
  | split sQ multQ fracs nK =>
    exact evalSideBound_split_sound F c sQ multQ fracs nK hF hcorr hwlo hwhi hwle1 hb_cap
  | mbig m sQ nK =>
    exact evalSideBound_mbig_sound F c m sQ nK hF hcorr hwlo hb2_cap hxs

/-! ## 5. Pair Combiners (`combineSymPair`, `combineAsymPair`, `evalSingleSideAt`, `poly5MaxUb`) -/

theorem Bmem_fPow52B {cAB uB : B} {cA u : ℝ} (hc : Bmem cAB cA) (hu : Bmem uB u) :
    Bmem (fPow52B cAB uB) (fPow52 cA u) := by
  unfold fPow52B fPow52
  have h := Bmem_mul (Bmem_sq hu) (Bmem_sub (Bmem_sqrt hu) hc)
  rwa [show u ^ 2 * (Real.sqrt u - cA) = u ^ 2 * Real.sqrt u - cA * u ^ 2 by ring] at h

theorem Bmem_fPow52DerivB {cAB uB : B} {cA u : ℝ} (hc : Bmem cAB cA) (hu : Bmem uB u) :
    Bmem (fPow52DerivB cAB uB) (fPow52_deriv cA u) := by
  unfold fPow52DerivB fPow52_deriv
  have h1 := Bmem_mul (Bmem_mul Bmem_q5_2B hu) (Bmem_sqrt hu)
  have h2 := Bmem_double (Bmem_mul hc hu)
  have hsub := Bmem_sub h1 h2
  rwa [show 5 / 2 * u * Real.sqrt u - 2 * (cA * u) = (5 / 2 : ℝ) * u * Real.sqrt u - 2 * cA * u by ring] at hsub

theorem fPow52ConvexOk_sound {cAB uLoB : B} {cA uLo : ℝ}
    (hchk : fPow52ConvexOk cAB uLoB = true) (hc : Bmem cAB cA) (hu : Bmem uLoB uLo) :
    0 < uLo ∧ 2 * cA ≤ (15 / 4 : ℝ) * Real.sqrt uLo := by
  unfold fPow52ConvexOk at hchk
  obtain ⟨hp, hle⟩ := band_eq_true_iff.mp hchk
  refine ⟨B.pos_sound hp hu, ?_⟩
  exact B.le_sound hle (Bmem_double hc) (Bmem_mul Bmem_q15_4B (Bmem_sqrt hu))

theorem combineSymPair_sound {wLoB d0B d1B cAB mUbB eUbB : B} {wLo d0 d1 cA mUb w Δ : ℝ}
    (hwLo : Bmem wLoB wLo) (hd0 : Bmem d0B d0) (hd1 : Bmem d1B d1)
    (hcA : Bmem cAB cA) (hm : Bmem mUbB mUb)
    (hw : wLo ≤ w) (hΔ0 : d0 ≤ |Δ|) (hΔ1 : |Δ| ≤ d1) :
    let p := combineSymPair wLoB d0B d1B cAB mUbB eUbB
    p.ok = true →
      p.l0Lb.ok = true ∧ p.swLb.ok = true ∧ p.eMax.ok = true ∧
      p.l0Lb.lbOf + p.swLb.lbOf * (w - wLo) ≤
        (fPow52 cA (w + Δ) + fPow52 cA (w - Δ)) / mUb := by
  intro p hok
  cases h0 : band (band (B.nonneg d0B) (B.le d0B d1B))
      (band (B.pos mUbB) (fPow52ConvexOk cAB (B.sub wLoB d1B)))
  · have : p.ok = false := by unfold p combineSymPair; rw [bsel_false_eq h0]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hD, hM⟩ := band_eq_true_iff.mp h0
    obtain ⟨hD0_b, hD01_b⟩ := band_eq_true_iff.mp hD
    obtain ⟨hm_pos_b, hconv_b⟩ := band_eq_true_iff.mp hM
    have hd0_nn : 0 ≤ d0 := B.nonneg_sound hD0_b hd0
    have hd01 : d0 ≤ d1 := B.le_sound hD01_b hd0 hd1
    have hm_pos : 0 < mUb := B.pos_sound hm_pos_b hm
    obtain ⟨huLo_pos, hconv⟩ := fPow52ConvexOk_sound hconv_b hcA (Bmem_sub hwLo hd1)
    have hsym := convex_tangent_pair_sym huLo_pos hd0_nn hd01 le_rfl hconv hw hΔ0 hΔ1
    have hsym_div := div_le_div_of_nonneg_right hsym hm_pos.le
    rw [add_div, mul_div_right_comm] at hsym_div
    have hp_eq : p =
        ⟨(B.div (B.add (fPow52B cAB (B.add wLoB d0B)) (fPow52B cAB (B.sub wLoB d0B))) mUbB).lowerBall,
         (B.div (B.add (fPow52DerivB cAB (B.add wLoB d0B)) (fPow52DerivB cAB (B.sub wLoB d0B))) mUbB).lowerBall,
         eUbB, false,
         band (band (B.div (B.add (fPow52B cAB (B.add wLoB d0B)) (fPow52B cAB (B.sub wLoB d0B))) mUbB).lowerBall.ok
           (B.div (B.add (fPow52DerivB cAB (B.add wLoB d0B)) (fPow52DerivB cAB (B.sub wLoB d0B))) mUbB).lowerBall.ok)
           eUbB.ok⟩ := by
      unfold p combineSymPair; rw [bsel_true_eq h0]
    rw [hp_eq] at hok ⊢
    obtain ⟨h12, he_ok⟩ := band_eq_true_iff.mp hok
    obtain ⟨hl0_ok, hsw_ok⟩ := band_eq_true_iff.mp h12
    refine ⟨hl0_ok, hsw_ok, he_ok, ?_⟩
    have hl0_le := B_lowerBall_le (Bmem_div (Bmem_add (Bmem_fPow52B hcA (Bmem_add hwLo hd0))
      (Bmem_fPow52B hcA (Bmem_sub hwLo hd0))) hm) hl0_ok
    have hsw_le := B_lowerBall_le (Bmem_div (Bmem_add (Bmem_fPow52DerivB hcA (Bmem_add hwLo hd0))
      (Bmem_fPow52DerivB hcA (Bmem_sub hwLo hd0))) hm) hsw_ok
    have hsym' : (fPow52 cA (wLo + d0) + fPow52 cA (wLo - d0)) / mUb +
        (fPow52_deriv cA (wLo + d0) + fPow52_deriv cA (wLo - d0)) / mUb * (w - wLo) ≤
        (fPow52 cA (w + Δ) + fPow52 cA (w - Δ)) / mUb := by
      have hm_le := div_le_div_of_nonneg_right hsym hm_pos.le
      rw [add_div, mul_div_right_comm] at hm_le
      exact hm_le
    exact (add_le_add hl0_le (mul_le_mul_of_nonneg_right hsw_le (sub_nonneg.mpr hw))).trans hsym'

theorem combineAsymPair_sound {wLoB d0B d1B dsB cApB mPB cAmB mMB eMaxB : B}
    {wLo d0 d1 ds cAp mP cAm mM w Δ : ℝ}
    (hwLo : Bmem wLoB wLo) (hd0 : Bmem d0B d0) (hd1 : Bmem d1B d1) (hds : Bmem dsB ds)
    (hcAp : Bmem cApB cAp) (hmP : Bmem mPB mP) (hcAm : Bmem cAmB cAm) (hmM : Bmem mMB mM)
    (hw : wLo ≤ w) (hΔ0 : d0 ≤ Δ) (hΔ1 : Δ ≤ d1) :
    let p := combineAsymPair wLoB d0B d1B dsB cApB mPB cAmB mMB eMaxB
    p.ok = true →
      p.l0Lb.ok = true ∧ p.swLb.ok = true ∧ p.eMax.ok = true ∧
      p.l0Lb.lbOf + p.swLb.lbOf * (w - wLo) ≤
        fPow52 cAp (w + Δ) / mP + fPow52 cAm (w - Δ) / mM := by
  intro p hok
  cases h0 : band (band (B.le d0B dsB) (B.le dsB d1B))
      (band (band (B.pos mPB) (B.pos mMB))
            (band (fPow52ConvexOk cApB (B.add wLoB d0B)) (fPow52ConvexOk cAmB (B.sub wLoB d1B))))
  · have : p.ok = false := by unfold p combineAsymPair; rw [bsel_false_eq h0]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hD, hM⟩ := band_eq_true_iff.mp h0
    obtain ⟨hds0_b, hds1_b⟩ := band_eq_true_iff.mp hD
    obtain ⟨hMP, hconv⟩ := band_eq_true_iff.mp hM
    obtain ⟨hmP_b, hmM_b⟩ := band_eq_true_iff.mp hMP
    obtain ⟨hcp_b, hcm_b⟩ := band_eq_true_iff.mp hconv
    have hds0 : d0 ≤ ds := B.le_sound hds0_b hd0 hds
    have hds1 : ds ≤ d1 := B.le_sound hds1_b hds hd1
    have hmP_pos : 0 < mP := B.pos_sound hmP_b hmP
    have hmM_pos : 0 < mM := B.pos_sound hmM_b hmM
    obtain ⟨hwp_pos, hcp⟩ := fPow52ConvexOk_sound hcp_b hcAp (Bmem_add hwLo hd0)
    obtain ⟨hwm_pos, hcm⟩ := fPow52ConvexOk_sound hcm_b hcAm (Bmem_sub hwLo hd1)
    have hasym := convex_tangent_pair_asym hds0 hds1 hmP_pos hmM_pos hwp_pos hwm_pos hcp hcm hw hΔ0 hΔ1
    set up := B.add wLoB dsB; set um := B.sub wLoB dsB
    set sp := B.div (fPow52DerivB cApB up) mPB
    set sm := B.div (fPow52DerivB cAmB um) mMB
    set sd := B.sub sp sm
    set dMin := B.min (B.mul sd (B.sub d0B dsB)) (B.mul sd (B.sub d1B dsB))
    set l0 := (B.add (B.add (B.div (fPow52B cApB up) mPB) (B.div (fPow52B cAmB um) mMB)) dMin).lowerBall
    set sw := (B.add sp sm).lowerBall
    have hp_eq : p = ⟨l0, sw, eMaxB, false, band (band l0.ok sw.ok) eMaxB.ok⟩ := by
      unfold p combineAsymPair; rw [bsel_true_eq h0]
    rw [hp_eq] at hok ⊢
    obtain ⟨h12, he_ok⟩ := band_eq_true_iff.mp hok
    obtain ⟨hl0_ok, hsw_ok⟩ := band_eq_true_iff.mp h12
    refine ⟨hl0_ok, hsw_ok, he_ok, ?_⟩
    have hup := Bmem_add hwLo hds; have hum := Bmem_sub hwLo hds
    have hsp := Bmem_div (Bmem_fPow52DerivB hcAp hup) hmP
    have hsm := Bmem_div (Bmem_fPow52DerivB hcAm hum) hmM
    have hsd := Bmem_sub hsp hsm
    have hdMin := Bmem_min (Bmem_mul hsd (Bmem_sub hd0 hds)) (Bmem_mul hsd (Bmem_sub hd1 hds))
    have hl0_le := B_lowerBall_le (Bmem_add (Bmem_add (Bmem_div (Bmem_fPow52B hcAp hup) hmP)
      (Bmem_div (Bmem_fPow52B hcAm hum) hmM)) hdMin) hl0_ok
    have hsw_le := B_lowerBall_le (Bmem_add hsp hsm) hsw_ok
    dsimp only at hasym
    exact (add_le_add hl0_le (mul_le_mul_of_nonneg_right hsw_le (sub_nonneg.mpr hw))).trans hasym

theorem evalSingleSideAt_sound {uLoB cAB mUbB : B} {uLo cA mUb u : ℝ}
    (hm_pos : 0 < mUb) (huLo : Bmem uLoB uLo) (hcA : Bmem cAB cA) (hm : Bmem mUbB mUb)
    (hu : uLo ≤ u) {p : ℝ} (hp_nn : 0 ≤ p) (hp_ge : fPow52 cA u / mUb ≤ p) :
    let r := evalSingleSideAt uLoB cAB mUbB
    r.2.2 = true → r.1.ok = true ∧ r.2.1.ok = true ∧ r.1.lbOf + r.2.1.lbOf * (u - uLo) ≤ p := by
  intro r hok
  cases hconv : fPow52ConvexOk cAB uLoB
  · have : r = (B.zero, B.zero, true) := by unfold r evalSingleSideAt; rw [bsel_false_eq hconv]
    rw [this]; refine ⟨rfl, rfl, ?_⟩; rw [B.zero_exact.2.1]; linarith
  · obtain ⟨huLo_pos, hc⟩ := fPow52ConvexOk_sound hconv hcA huLo
    cases hnn : B.nonneg (B.div (fPow52DerivB cAB uLoB) mUbB)
    · have : r = (B.zero, B.zero, true) := by
        unfold r evalSingleSideAt; rw [bsel_true_eq hconv, bsel_false_eq hnn]
      rw [this]; refine ⟨rfl, rfl, ?_⟩; rw [B.zero_exact.2.1]; linarith
    · have hr_eq : r = ((B.div (fPow52B cAB uLoB) mUbB).lowerBall,
          (B.div (fPow52DerivB cAB uLoB) mUbB).lowerBall,
          band (B.div (fPow52B cAB uLoB) mUbB).ok (B.div (fPow52DerivB cAB uLoB) mUbB).ok) := by
        unfold r evalSingleSideAt; rw [bsel_true_eq hconv, bsel_true_eq hnn]
      rw [hr_eq] at hok ⊢
      obtain ⟨hf0_ok, hfp_ok⟩ := band_eq_true_iff.mp hok
      have hf0l_ok : (B.div (fPow52B cAB uLoB) mUbB).lowerBall.ok = true := by
        rw [(B.lowerBall_spec _).1]; exact hf0_ok
      have hfpl_ok : (B.div (fPow52DerivB cAB uLoB) mUbB).lowerBall.ok = true := by
        rw [(B.lowerBall_spec _).1]; exact hfp_ok
      refine ⟨hf0l_ok, hfpl_ok, ?_⟩
      have hf0_le := B_lowerBall_le (Bmem_div (Bmem_fPow52B hcA huLo) hm) hf0l_ok
      have hfp_le := B_lowerBall_le (Bmem_div (Bmem_fPow52DerivB hcA huLo) hm) hfpl_ok
      have htng := div_le_div_of_nonneg_right
        (fPow52_tangent_le huLo_pos hc (u₀ := uLo) (u := u) le_rfl hu) hm_pos.le
      rw [add_div, mul_div_right_comm] at htng
      nlinarith [sub_nonneg.mpr hu]

private lemma evalSingleSideAt_slope_nonneg_aux (convOk : Bool) (f0 fp : B) :
    0 ≤ (bsel convOk
      (bsel (B.nonneg fp) (f0.lowerBall, fp.lowerBall, band f0.ok fp.ok) (B.zero, B.zero, true))
      (B.zero, B.zero, true)).2.1.lbOf := by
  cases convOk
  · change 0 ≤ B.zero.lbOf; rw [B.zero_exact.2.1]
  · cases hnn : B.nonneg fp
    · change 0 ≤ B.zero.lbOf; rw [B.zero_exact.2.1]
    · change 0 ≤ fp.lowerBall.lbOf
      rw [(B.lowerBall_spec fp).2.1]; exact (B_nonneg_ok hnn).2

theorem evalSingleSideAt_slope_nonneg {uLoB cAB mUbB : B}
    (_hok : (evalSingleSideAt uLoB cAB mUbB).2.2 = true) :
    0 ≤ (evalSingleSideAt uLoB cAB mUbB).2.1.lbOf :=
  evalSingleSideAt_slope_nonneg_aux (fPow52ConvexOk cAB uLoB)
    (B.div (fPow52B cAB uLoB) mUbB) (B.div (fPow52DerivB cAB uLoB) mUbB)

theorem BUb_poly5MaxUb {xaQ xbQ dwMaxQ : QPair} (hxa_ok : qOk xaQ = true)
    (hxb_ok : qOk xbQ = true) (hdw_ok : qOk dwMaxQ = true) (hxa_nn : 0 ≤ ratReal xaQ)
    {c0B cxB cyB : B} {c0 cx cy x dw : ℝ}
    (hc0 : BUb c0B c0) (hcx : BUb cxB cx) (hcy : BUb cyB cy)
    (hx_lo : ratReal xaQ ≤ x) (hx_hi : x ≤ ratReal xbQ)
    (hdw0 : 0 ≤ dw) (hdw_hi : dw ≤ min (ratReal dwMaxQ) x) :
    BUb (poly5MaxUb xaQ xbQ dwMaxQ c0B cxB cyB) (c0 + cx * (x - ratReal xaQ) + cy * dw) := by
  have hxab : ratReal xaQ ≤ ratReal xbQ := hx_lo.trans hx_hi
  have hlin := poly5_max_linear (c₀ := c0) (c_x := cx) (c_y := cy) hxab hx_lo hx_hi hdw0 hdw_hi
  unfold poly5MaxUb
  have heval : ∀ (xQ yQ : QPair), ratReal xaQ ≤ ratReal xQ → 0 ≤ ratReal yQ →
      BUb (B.add (B.add c0B (B.mul cxB (B.sub (qToB xQ) (qToB xaQ)))) (B.mul cyB (qToB yQ)))
        (c0 + cx * (ratReal xQ - ratReal xaQ) + cy * ratReal yQ) := by
    intro xQ yQ hge hy0 hok
    obtain ⟨hL_ok, hR_ok⟩ := B_add_ok_parts hok
    obtain ⟨h0_ok, hX_ok⟩ := B_add_ok_parts hL_ok
    obtain ⟨hcx_ok, _⟩ := B_mul_ok_parts hX_ok
    obtain ⟨hcy_ok, _⟩ := B_mul_ok_parts hR_ok
    have hcx_le : cx * (ratReal xQ - ratReal xaQ) ≤ cxB.ubOf * (ratReal xQ - ratReal xaQ) :=
      mul_le_mul_of_nonneg_right (hcx hcx_ok) (sub_nonneg.mpr hge)
    have hcy_le : cy * ratReal yQ ≤ cyB.ubOf * ratReal yQ :=
      mul_le_mul_of_nonneg_right (hcy hcy_ok) hy0
    have hmem := Bmem_add (Bmem_add (Bmem_ubOf c0B)
      (Bmem_mul (Bmem_ubOf cxB) (Bmem_sub (Bmem_qToB xQ) (Bmem_qToB xaQ))))
      (Bmem_mul (Bmem_ubOf cyB) (Bmem_qToB yQ)) hok
    have h1 := ((Bin_iff_Icc _ _).mp hmem).2
    linarith [hc0 h0_ok]
  have hdwMax_nn : 0 ≤ ratReal dwMaxQ := hdw0.trans (hdw_hi.trans (min_le_left _ _))
  have h1 := heval xaQ qZero le_rfl (by rw [ratReal_zero])
  have h2 := heval xbQ qZero hxab (by rw [ratReal_zero])
  have h3 := heval xaQ (qMin xaQ dwMaxQ) le_rfl
    (by rw [ratReal_min hxa_ok hdw_ok]; exact le_min hxa_nn hdwMax_nn)
  have h4 := heval xbQ (qMin xbQ dwMaxQ) hxab
    (by rw [ratReal_min hxb_ok hdw_ok]; exact le_min (hxa_nn.trans hxab) hdwMax_nn)
  rw [ratReal_zero] at h1 h2
  rw [ratReal_min hxa_ok hdw_ok] at h3
  rw [ratReal_min hxb_ok hdw_ok] at h4
  refine BUb_bsel (fun hcond => ?_) (fun hcond => ?_)
  · obtain ⟨h5a, h5b⟩ := band_eq_true_iff.mp hcond
    have hlt1 := (qLt_sound h5a).2.2
    have hlt2 := (qLt_sound h5b).2.2
    have h5 := heval dwMaxQ dwMaxQ hlt1.le hdwMax_nn
    have hlin' : c0 + cx * (x - ratReal xaQ) + cy * dw ≤
        max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * 0)
          (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * 0)
            (max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * min (ratReal xaQ) (ratReal dwMaxQ))
              (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * min (ratReal xbQ) (ratReal dwMaxQ))
                (c0 + cx * (ratReal dwMaxQ - ratReal xaQ) + cy * ratReal dwMaxQ)))) := by
      dsimp only at hlin; rwa [if_pos ⟨hlt1, hlt2⟩] at hlin
    exact BUb_mono (hlin'.trans (max_le
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (max_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
            (le_max_right _ _))))))
      (BUb_maxUb (BUb_maxUb (BUb_maxUb h1 h2) (BUb_maxUb h3 h4)) h5)
  · have hnot : ¬ (ratReal xaQ < ratReal dwMaxQ ∧ ratReal dwMaxQ < ratReal xbQ) := by
      intro ⟨h1', h2'⟩
      have hb1 := qLt_of_lt' hxa_ok hdw_ok h1'
      have hb2 := qLt_of_lt' hdw_ok hxb_ok h2'
      rw [hb1, hb2] at hcond; cases hcond
    have hlin' : c0 + cx * (x - ratReal xaQ) + cy * dw ≤
        max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * 0)
          (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * 0)
            (max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * min (ratReal xaQ) (ratReal dwMaxQ))
              (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * min (ratReal xbQ) (ratReal dwMaxQ))
                (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * 0)))) := by
      dsimp only at hlin; rwa [if_neg hnot] at hlin
    exact BUb_mono (hlin'.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
      (max_le ((le_max_right _ _).trans (le_max_left _ _))
        (max_le ((le_max_left _ _).trans (le_max_right _ _))
          (max_le ((le_max_right _ _).trans (le_max_right _ _))
            ((le_max_left _ _).trans (le_max_left _ _)))))))
      (BUb_maxUb (BUb_maxUb h1 h2) (BUb_maxUb h3 h4))

end YuQ9.Cert.FourierSound


