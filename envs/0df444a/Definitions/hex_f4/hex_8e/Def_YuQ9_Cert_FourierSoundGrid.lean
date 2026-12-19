-- Prove2me | Definitions.hex_f4.hex_8e.Def_YuQ9_Cert_FourierSoundGrid
-- name    : YuQ9_Cert_FourierSoundGrid
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T16:32:42.588337+00:00
-- url     : https://prove2.me/theorems/f48e874a-65b3-5d14-b788-b2d3962f00dc
-- title:
--   Upstream lift: YuQ9.Cert.FourierSoundGrid
-- statement:
--   Verbatim lift of the upstream file YuQ9.Cert.FourierSoundGrid from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Soundness of ONE sub-cell exclusion certificate (`checkCellExcl`). -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_c6.hex_9f.Def_YuQ9_Cert_FourierSoundFiber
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

Soundness of the sub-cell envelope checkers and 2D rectangular grid partition
in `YuQ9.Cert.FourierEval`:
- `checkCellExcl_sound`
- `evalD0Flat_sound`
- `evalW1dCell_sound`
- `evalCoupledCell_sound`
- `checkRetiltCell_sound`
- `checkFourierCut_sound_section`
- `checkFourierExcl_sound_section`
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma bsel_tg {α : Type} {c : Bool} {a b : α} (h : c = true) : bsel c a b = a := by
  rw [h]; rfl

private lemma bsel_fg {α : Type} {c : Bool} {a b : α} (h : c = false) : bsel c a b = b := by
  rw [h]; rfl

private lemma B_up_ok_g {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h

private lemma B_lo_ok_g {x : B} (h : x.lowerBall.ok = true) : x.ok = true := by
  rw [(B.lowerBall_spec x).1] at h; exact h

private lemma B_up_ge_g {x : B} {v : ℝ} (h : Bmem x v) (hok : x.upperBall.ok = true) :
    v ≤ x.upperBall.ubOf := by
  rw [(B.upperBall_spec x).2.2]
  exact ((Bin_iff_Icc x v).mp (h (B_up_ok_g hok))).2

private lemma B_lo_le_g {x : B} {v : ℝ} (h : Bmem x v) (hok : x.lowerBall.ok = true) :
    x.lowerBall.lbOf ≤ v := by
  rw [(B.lowerBall_spec x).2.1]
  exact ((Bin_iff_Icc x v).mp (h (B_lo_ok_g hok))).1

private lemma bsel_ok_g (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by cases c <;> simp [bsel, hx, hy]

private lemma B_max_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.max a b).ok = true := by
  have heq : (B.max a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma B_scalePow2_ok_of {a : B} (ha : a.ok = true) :
    (B.scalePow2 a 1).ok = true := ha

private lemma B_mul_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.mul a b).ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k := fun _ _ _ => rfl
  have h1 : ∀ k, (B.mulR a b k).ok = k := fun k => by unfold B.mulR; exact hmk _ _ k
  have h2 : ∀ k, (B.mulNonnegR a b k).ok = k := fun k => by
    unfold B.mulNonnegR; exact bsel_ok_g _ _ _ k (hmk _ _ k) (hf _ _ k)
  unfold B.mul
  rw [bsel_ok_g _ _ _ (band a.ok b.ok) (h2 _) (h1 _), ha, hb]; rfl

private lemma evalS4Direct_flat_gZero_aux (c1 c2 c3 c4 : Bool) (d0 : B) (bad exOut : DirectCOut)
    (hbad : bad.ok = false) (hex : exOut.excluded = true) :
    let out := bsel c1 (bsel c2 exOut (bsel c3 (bsel c4 exOut ⟨d0, B.zero, B.zero, false, d0.ok⟩) bad)) bad
    out.ok = true → out.excluded = false → out.gBLb = B.zero ∧ out.gVLb = B.zero := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
    simp [bsel, hbad, hex]

private lemma evalS4Direct_flat_gZero {bLoQ bHiQ vLoQ vHiQ : QPair} {spec : S4ModelSpec}
    {s0 s1 : QPair} {useCap : Bool}
    (hok : (evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap true).ok = true)
    (hex : (evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap true).excluded = false) :
    (evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap true).gBLb = B.zero ∧
    (evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap true).gVLb = B.zero :=
  evalS4Direct_flat_gZero_aux _ _ _ _ _ ⟨badB, badB, badB, false, false⟩
    ⟨B.zero, B.zero, B.zero, true, true⟩ rfl rfl hok hex

private lemma a_le_one_sub_β {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (j : ι) : S.a j ≤ 1 - S.β := by
  have h1 : S.a j = E (fun z => S.c z * chi {j} z) := rfl
  have hchi : ∀ z, |chi ({j} : Finset ι) z| = 1 := fun z => by
    rw [chi_singleton]; cases z j <;> simp [sgn]
  have h2 : ∀ z, S.c z * chi {j} z ≤ |S.c z| := fun z => by
    calc S.c z * chi {j} z ≤ |S.c z * chi {j} z| := le_abs_self _
      _ = |S.c z| * |chi {j} z| := abs_mul _ _
      _ = |S.c z| := by rw [hchi z, mul_one]
  calc S.a j = E (fun z => S.c z * chi {j} z) := h1
    _ ≤ E (fun z => |S.c z|) := E_mono h2
    _ = 1 - S.β := S.E_abs_c

private lemma directC_np_S {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) :
    ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, S.a j ^ 2 →
      Real.sqrt (∑ j : ι, S.a j ^ 2) ≤ (1 - S.β) * μ +
        E (fun z => Phi2pt μ Δ τ (radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))) := by
  intro μ Δ τ hτ hvp
  have hsv_pos : 0 < Real.sqrt (∑ j : ι, S.a j ^ 2) := Real.sqrt_pos.mpr hvp
  have hc_eq : E (fun z => S.c z * (radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))) =
      Real.sqrt (∑ j : ι, S.a j ^ 2) := by
    have h1 : E (fun z => S.c z * radSum S.a z) = ∑ j : ι, S.a j ^ 2 := by
      unfold radSum
      simp_rw [Finset.mul_sum]
      rw [E_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun z => S.c z * (S.a j * sgn (z j))) =
          fun z => S.a j * (S.c z * chi {j} z) := funext fun z => by
        rw [chi_singleton]; ring
      rw [this, E_smul]; change S.a j * S.a j = S.a j ^ 2; ring
    have h2 : (fun z => S.c z * (radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))) =
        fun z => (1 / Real.sqrt (∑ j : ι, S.a j ^ 2)) * (S.c z * radSum S.a z) :=
      funext fun z => by ring
    rw [h2, E_smul, h1, one_div_mul_eq_div]
    field_simp [hsv_pos.ne']
    exact (Real.sq_sqrt hvp.le).symm
  have hle := E_mul_le_Phi2pt S.c (fun z => radSum S.a z / Real.sqrt (∑ j : ι, S.a j ^ 2))
    S.hc_vals μ Δ τ
  rw [hc_eq, S.E_abs_c] at hle
  exact hle

/-- Soundness of ONE sub-cell exclusion certificate (`checkCellExcl`). -/
theorem checkCellExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair}
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    {ce : CellExclCert}
    (hchk : checkCellExcl bLoQ bHiQ vLoQ vHiQ ce = true) : False := by
  cases ce with
  | parseval =>
    unfold checkCellExcl at hchk
    obtain ⟨hoks, hlt⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hbl_ok, hvl_ok⟩ := band_eq_true_iff.mp hoks
    have hltR := (qLt_sound hlt).2.2
    rw [ratReal_one, ratReal_add hbl_ok hvl_ok] at hltR
    have hbv := S.β_add_v_le_one
    linarith
  | cos2pi kCerts =>
    unfold checkCellExcl at hchk
    have hc := checkCos2Pi_sound S hchk hBlo hBhi hVlo hVhi
    simp at hc
  | directC c =>
    unfold checkCellExcl at hchk
    obtain ⟨hok, hex⟩ := band_eq_true_iff.mp hchk
    have hd := evalDirectC_sound S hBlo hBhi hVlo hok
    change if (evalDirectC bLoQ bHiQ vLoQ c).excluded = true then False else _ at hd
    rw [hex, if_pos rfl] at hd
    exact hd
  | s4Direct spec =>
    unfold checkCellExcl at hchk
    dsimp only at hchk
    cases hbox : band (band (qNonneg bLoQ) (band (qLe bLoQ bHiQ) (qLe bHiQ qOne)))
        (band (qPos vLoQ) (qLe vLoQ vHiQ))
    · rw [bsel_fg hbox] at hchk; cases hchk
    · rw [bsel_tg hbox] at hchk
      obtain ⟨hB, hV⟩ := band_eq_true_iff.mp hbox
      obtain ⟨hbl_nn_b, hbl_hi⟩ := band_eq_true_iff.mp hB
      obtain ⟨hble_b, _⟩ := band_eq_true_iff.mp hbl_hi
      obtain ⟨hvl_pos_b, _⟩ := band_eq_true_iff.mp hV
      have hbl_ok := (qNonneg_sound hbl_nn_b).1
      have hbh_ok := (qLe_sound hble_b).2.1
      have hv_pos : 0 < S.v := (qPos_sound hvl_pos_b).2.trans_le hVlo
      set amaxQ := qMin bHiQ (qSub qOne bLoQ)
      have hamax_ok : qOk amaxQ = true := qOk_min hbh_ok (qOk_sub qOk_one hbl_ok)
      have hamax_eq : ratReal amaxQ = min (ratReal bHiQ) (1 - ratReal bLoQ) := by
        rw [ratReal_min hbh_ok (qOk_sub qOk_one hbl_ok), ratReal_sub qOk_one hbl_ok, ratReal_one]
      cases ha0 : qLe amaxQ qZero
      · rw [bsel_fg ha0] at hchk
        have hcap : ∀ j : ι, |S.a j| ≤ (qToB amaxQ).ubOf := fun j => by
          have ha_abs : |S.a j| = S.a j := abs_of_nonneg (S.a_nonneg j)
          have hle : S.a j ≤ ratReal amaxQ := by
            rw [hamax_eq]
            exact le_min ((S.a_le_β j).trans hBhi) ((a_le_one_sub_β S j).trans (by linarith))
          rw [ha_abs]
          exact hle.trans ((Bin_iff_Icc _ _).mp
            (Bmem_qToB amaxQ ((qToB_ok_iff amaxQ).mpr hamax_ok))).2
        exact checkS4SideExcl_sound S.a (BLb_mono hBlo (BLb_of_Bmem (Bmem_qToB bLoQ)))
          (BLb_mono hVlo (BLb_of_Bmem (Bmem_qToB vLoQ))) hcap (directC_np_S S) hchk
      · have hle0 : min (ratReal bHiQ) (1 - ratReal bLoQ) ≤ 0 := by
          have h := (qLe_sound ha0).2.2; rwa [hamax_eq, ratReal_zero] at h
        have ha0_eq : ∀ j : ι, S.a j = 0 := fun j =>
          le_antisymm ((le_min ((S.a_le_β j).trans hBhi)
            ((a_le_one_sub_β S j).trans (by linarith))).trans hle0) (S.a_nonneg j)
        have hv0 : S.v = 0 := by
          unfold FourierSection.v pow_sum; simp [ha0_eq]
        linarith
  | xtildeAll panels =>
    unfold checkCellExcl at hchk
    obtain ⟨hbox, hrest⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hB, hV⟩ := band_eq_true_iff.mp hbox
    obtain ⟨hbl_nn_b, hB_le⟩ := band_eq_true_iff.mp hB
    obtain ⟨hble_b, hbh_le1_b⟩ := band_eq_true_iff.mp hB_le
    obtain ⟨hvl_nn_b, hV_le⟩ := band_eq_true_iff.mp hV
    obtain ⟨hvle_b, _⟩ := band_eq_true_iff.mp hV_le
    have ⟨hbl_ok, hbl_nn⟩ := qNonneg_sound hbl_nn_b
    have ⟨_, hbh_ok, _⟩ := qLe_sound hble_b
    have hbh_le1 : ratReal bHiQ ≤ 1 := by simpa [ratReal_one] using (qLe_sound hbh_le1_b).2.2
    have ⟨hvl_ok, hvl_nn⟩ := qNonneg_sound hvl_nn_b
    have ⟨_, hvh_ok, _⟩ := qLe_sound hvle_b
    have ⟨_, hx_ub⟩ := trivXtildeMaxQ_sound S hbl_ok hbh_ok hvl_ok hvh_ok hBlo hBhi hVlo hVhi
    have hx_nn : 0 ≤ S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) := by
      have hsq : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hbl_nn hBlo 2
      linarith [w1d_nonneg S]
    cases hneg : qLt (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) qZero
    · rw [bsel_fg hneg] at hrest
      cases hp : panels with
      | nil => rw [hp] at hrest; cases hrest
      | cons p0 pr =>
        rw [hp] at hrest
        exact checkXtildeExclLoop_sound S hbl_ok hbh_ok hvl_ok hvh_ok hbl_nn hvl_nn
          hBlo hBhi hVlo hVhi hx_ub (p0 :: pr) (xPrevQ := qZero) (by rwa [ratReal_zero])
          (Or.inl (List.cons_ne_nil _ _)) hrest
    · have hlt := (qLt_sound hneg).2.2; rw [ratReal_zero] at hlt; linarith
  | xtildeVAll panels =>
    unfold checkCellExcl at hchk
    obtain ⟨hbox, hrest⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hB, hV⟩ := band_eq_true_iff.mp hbox
    obtain ⟨hbl_nn_b, hB_le⟩ := band_eq_true_iff.mp hB
    obtain ⟨hble_b, _⟩ := band_eq_true_iff.mp hB_le
    obtain ⟨hvl_pos_b, hV_le⟩ := band_eq_true_iff.mp hV
    obtain ⟨hvle_b, _⟩ := band_eq_true_iff.mp hV_le
    have ⟨hbl_ok, hbl_nn⟩ := qNonneg_sound hbl_nn_b
    have ⟨_, hbh_ok, _⟩ := qLe_sound hble_b
    have ⟨hvl_ok, hvl_pos⟩ := qPos_sound hvl_pos_b
    have ⟨_, hvh_ok, _⟩ := qLe_sound hvle_b
    have ⟨_, hx_ub⟩ := trivXtildeVMaxQ_sound S hbl_ok hbh_ok hvl_ok hvh_ok hbl_nn hBlo hBhi hVlo hVhi
    have hx_nn : 0 ≤ S.W1d + (S.v - ratReal vLoQ) := by linarith [w1d_nonneg S]
    cases hneg : qLt (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) qZero
    · rw [bsel_fg hneg] at hrest
      cases hp : panels with
      | nil => rw [hp] at hrest; cases hrest
      | cons p0 pr =>
        rw [hp] at hrest
        exact checkXtildeVExclLoop_sound S hbl_ok hbh_ok hvl_ok hvh_ok hbl_nn hvl_pos.le
          hBlo hBhi hVlo hVhi hx_ub (p0 :: pr) qZero (by rwa [ratReal_zero])
          (Or.inl (List.cons_ne_nil _ _)) hrest
    · have hlt := (qLt_sound hneg).2.2; rw [ratReal_zero] at hlt; linarith

/-- Soundness of flat `2 S₄(c)` lower bound `evalD0Flat`. -/
theorem evalD0Flat_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair}
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (cert : D0FlatCert) :
    let res := evalD0Flat bLoQ bHiQ vLoQ vHiQ cert
    res.2 = true → res.1.ok = true ∧ res.1.lbOf ≤ 2 * S.S4c := by
  intro res hok
  have hS4_nn : 0 ≤ S.S4c := Finset.sum_nonneg fun _ _ => by positivity
  cases cert with
  | zero =>
    change B.zero.ok = true ∧ B.zero.lbOf ≤ 2 * S.S4c
    refine ⟨B.zero_exact.1, ?_⟩
    rw [B.zero_exact.2.1]; linarith
  | cos2pi s4Min kCerts =>
    unfold res evalD0Flat at hok ⊢
    obtain ⟨hnn, hc⟩ := band_eq_true_iff.mp hok
    have h4 : ratReal s4Min ≤ S.S4c := by
      have := checkCos2Pi_sound S hc hBlo hBhi hVlo hVhi
      simpa using this
    have hms_ok : (B.scalePow2 (qToB s4Min) 1).lowerBall.ok = true := by
      rw [(B.lowerBall_spec _).1]
      exact B_scalePow2_ok_of ((qToB_ok_iff s4Min).mpr (qNonneg_sound hnn).1)
    refine ⟨hms_ok, ?_⟩
    have hle := B_lo_le_g (Bmem_double (Bmem_qToB s4Min)) hms_ok
    linarith
  | directC c =>
    unfold res evalD0Flat at hok ⊢
    dsimp only at hok ⊢
    set out := evalDirectC bLoQ bHiQ vLoQ c
    cases hco : band out.ok (bsel out.excluded false (B.nonneg out.d0Lb))
    · rw [bsel_fg hco] at hok; cases hok
    · change out.d0Lb.ok = true ∧ out.d0Lb.lbOf ≤ 2 * S.S4c
      obtain ⟨hout_ok, hrest⟩ := band_eq_true_iff.mp hco
      cases hex : out.excluded
      · rw [bsel_fg hex] at hrest
        have hd := evalDirectC_sound S hBlo hBhi hVlo hout_ok
        change if out.excluded = true then False else _ at hd
        rw [hex, if_neg (by decide)] at hd
        exact ⟨hd.1, hd.2.2.2.2⟩
      · rw [bsel_tg hex] at hrest; cases hrest
  | s4Direct spec s0 s1 useCap =>
    unfold res evalD0Flat at hok ⊢
    dsimp only at hok ⊢
    set out := evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap true
    cases hco : band out.ok (bsel out.excluded false (B.nonneg out.d0Lb))
    · rw [bsel_fg hco] at hok; cases hok
    · change out.d0Lb.ok = true ∧ out.d0Lb.lbOf ≤ 2 * S.S4c
      obtain ⟨hout_ok, hrest⟩ := band_eq_true_iff.mp hco
      cases hex : out.excluded
      · rw [bsel_fg hex] at hrest
        have hd := evalS4Direct_sound S hBlo hBhi hVlo hVhi hout_ok
        change if out.excluded = true then False else _ at hd
        rw [hex, if_neg (by decide)] at hd
        obtain ⟨hgB0, hgV0⟩ := evalS4Direct_flat_gZero hout_ok hex
        refine ⟨hd.1, ?_⟩
        have hbd := hd.2.2.2
        rw [hgB0, hgV0, B.zero_exact.2.1, zero_mul, zero_mul, add_zero, add_zero] at hbd
        exact hbd
      · rw [bsel_tg hex] at hrest; cases hrest

/-- Soundness of local `W₁(d)` upper bound `evalW1dCell`. -/
theorem evalW1dCell_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (_hbHi_le1 : ratReal bHiQ ≤ 1)
    (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (cert : W1dCellCert) :
    let r := evalW1dCell bLoQ bHiQ vLoQ vHiQ cert
    r.2.2.2 = true →
      r.1.ok = true ∧ r.2.1.ok = true ∧ r.2.2.1.ok = true ∧
      S.W1d + r.2.1.lbOf * (S.β - ratReal bLoQ) + r.2.2.1.lbOf * (S.v - ratReal vLoQ) ≤ r.1.ubOf := by
  intro r hok
  cases cert with
  | triv =>
    unfold r evalW1dCell at hok ⊢
    dsimp only at hok ⊢
    set uQ := qMin (b1mbMaxQ bLoQ bHiQ) (qSub qOne (qAdd (qSq bLoQ) vLoQ))
    have h1 := b1mb_le_maxQ hbLo_ok hbHi_ok hBlo hBhi
    have h2 : S.W1d ≤ 1 - (ratReal bLoQ ^ 2 + ratReal vLoQ) := by
      have hsq : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hbLo_nn hBlo 2
      have hbud := S.abs_Delta_le_budget
      linarith [abs_nonneg S.Delta]
    have hW1 : S.W1d ≤ ratReal uQ := by
      have hm_ok : qOk (b1mbMaxQ bLoQ bHiQ) = true := h1.1
      have h2_ok : qOk (qSub qOne (qAdd (qSq bLoQ) vLoQ)) = true :=
        qOk_sub qOk_one (qOk_add (qOk_sq hbLo_ok) hvLo_ok)
      rw [ratReal_min hm_ok h2_ok, ratReal_sub qOk_one (qOk_add (qOk_sq hbLo_ok) hvLo_ok),
          ratReal_one, ratReal_add (qOk_sq hbLo_ok) hvLo_ok, ratReal_sq]
      exact le_min ((w1d_le_beta_mul_one_sub S).trans h1.2) h2
    have hu_ok : (posPartB (qToB uQ)).upperBall.ok = true := by
      rw [(B.upperBall_spec _).1]
      unfold posPartB; exact B_max_ok_of ((qToB_ok_iff uQ).mpr hok) B.zero_exact.1
    refine ⟨hu_ok, B.zero_exact.1, B.zero_exact.1, ?_⟩
    rw [B.zero_exact.2.1, zero_mul, zero_mul, add_zero, add_zero]
    exact (hW1.trans (le_max_left _ 0)).trans (B_up_ge_g (Bmem_posPartB (Bmem_qToB uQ)) hu_ok)
  | xtildeCap uT tilted tail =>
    unfold r evalW1dCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hokU, huB_gB⟩ := band_eq_true_iff.mp hok
    obtain ⟨huB_ok, hgB_ok⟩ := band_eq_true_iff.mp huB_gB
    obtain ⟨_, htail_ok⟩ := band_eq_true_iff.mp hokU
    have htri := (trivXtildeMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hBlo hBhi hVlo hVhi).2
    have hx_le : S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal uT := by
      cases hq : qLe (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) uT
      · rw [bsel_fg hq] at htail_ok
        by_contra hgt
        push Not at hgt
        exact checkXtildeExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
          hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tail (xPrevQ := uT) hgt.le (Or.inr hgt) htail_ok
      · exact htri.trans (qLe_sound hq).2.2
    have hu_ub : ratReal uT ≤ (qToB uT).upperBall.ubOf :=
      B_up_ge_g (Bmem_qToB uT) huB_ok
    have hsq_ge : 2 * ratReal bLoQ * (S.β - ratReal bLoQ) ≤ S.β ^ 2 - ratReal bLoQ ^ 2 := by
      nlinarith [sq_nonneg (S.β - ratReal bLoQ)]
    cases tilted
    · simp only [bsel] at hgB_ok ⊢
      refine ⟨huB_ok, B.zero_exact.1, B.zero_exact.1, ?_⟩
      rw [B.zero_exact.2.1, zero_mul, zero_mul, add_zero, add_zero]
      have h1 : 0 ≤ S.β ^ 2 - ratReal bLoQ ^ 2 := by
        nlinarith [sub_nonneg.mpr hBlo, hbLo_nn]
      linarith
    · simp only [bsel] at hgB_ok ⊢
      have hgB_le : (qToB (qMul (2, 1) bLoQ)).lowerBall.lbOf ≤ 2 * ratReal bLoQ := by
        have h := B_lo_le_g (Bmem_qToB (qMul (2, 1) bLoQ)) hgB_ok
        rwa [ratReal_mul, show ratReal (2, 1) = 2 by norm_num [ratReal]] at h
      refine ⟨huB_ok, hgB_ok, B.one_exact.1, ?_⟩
      rw [B.one_exact.2.1, one_mul]
      have hdB_le : (qToB (qMul (2, 1) bLoQ)).lowerBall.lbOf * (S.β - ratReal bLoQ) ≤
          2 * ratReal bLoQ * (S.β - ratReal bLoQ) :=
        mul_le_mul_of_nonneg_right hgB_le (sub_nonneg.mpr hBlo)
      linarith
  | xtildeVCap uTV tilted tail =>
    unfold r evalW1dCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hokU, huB_ok⟩ := band_eq_true_iff.mp hok
    obtain ⟨_, htail_ok⟩ := band_eq_true_iff.mp hokU
    have htri := (trivXtildeVMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn
      hBlo hBhi hVlo hVhi).2
    have hx_le : S.W1d + (S.v - ratReal vLoQ) ≤ ratReal uTV := by
      cases hq : qLe (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) uTV
      · rw [bsel_fg hq] at htail_ok
        by_contra hgt
        push Not at hgt
        exact checkXtildeVExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
          hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tail uTV hgt.le (Or.inr hgt) htail_ok
      · exact htri.trans (qLe_sound hq).2.2
    have hu_ub : ratReal uTV ≤ (qToB uTV).upperBall.ubOf := B_up_ge_g (Bmem_qToB uTV) huB_ok
    cases tilted
    · simp only [bsel]
      refine ⟨huB_ok, B.zero_exact.1, B.zero_exact.1, ?_⟩
      rw [B.zero_exact.2.1, zero_mul, zero_mul, add_zero, add_zero]
      linarith
    · simp only [bsel]
      refine ⟨huB_ok, B.zero_exact.1, B.one_exact.1, ?_⟩
      rw [B.zero_exact.2.1, B.one_exact.2.1, zero_mul, add_zero, one_mul]
      linarith

/-- Soundness of local coupled objective `evalCoupledCell` (`m W₁(d) - 2 S₄(c) + gB(β - bLo) + gV(v - vLo) ≤ uLoc`). -/
theorem evalCoupledCell_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ mQ : QPair}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hbHi_le1 : ratReal bHiQ ≤ 1)
    (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (cert : CoupledCellCert) :
    let r := evalCoupledCell bLoQ bHiQ vLoQ vHiQ mQ cert
    r.2.2.2 = true →
      r.1.ok = true ∧ r.2.1.ok = true ∧ r.2.2.1.ok = true ∧
      ratReal mQ * S.W1d - 2 * S.S4c +
        r.2.1.lbOf * (S.β - ratReal bLoQ) + r.2.2.1.lbOf * (S.v - ratReal vLoQ) ≤ r.1.ubOf := by
  intro r hok
  have hS4_nn : 0 ≤ S.S4c := Finset.sum_nonneg fun _ _ => by positivity
  have hdB_nn : 0 ≤ S.β - ratReal bLoQ := sub_nonneg.mpr hBlo
  have hdV_nn : 0 ≤ S.v - ratReal vLoQ := sub_nonneg.mpr hVlo
  cases cert with
  | splitZero wCap =>
    unfold r evalCoupledCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hm_nn_b, hokw⟩ := band_eq_true_iff.mp hok
    have ⟨hm_ok, hm_nn⟩ := qNonneg_sound hm_nn_b
    have hm_okB : (qToB mQ).ok = true := (qToB_ok_iff mQ).mpr hm_ok
    have hw := evalW1dCell_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn hbHi_le1 hvLo_nn
      hBlo hBhi hVlo hVhi wCap hokw
    set wc := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    have hu_ok : (B.mul (qToB mQ) wc.1).upperBall.ok = true := by
      rw [(B.upperBall_spec _).1]; exact B_mul_ok_of hm_okB hw.1
    have hgb_ok : (B.mul (qToB mQ) wc.2.1).lowerBall.ok = true := by
      rw [(B.lowerBall_spec _).1]; exact B_mul_ok_of hm_okB hw.2.1
    have hgv_ok : (B.mul (qToB mQ) wc.2.2.1).lowerBall.ok = true := by
      rw [(B.lowerBall_spec _).1]; exact B_mul_ok_of hm_okB hw.2.2.1
    refine ⟨hu_ok, hgb_ok, hgv_ok, ?_⟩
    have hu_le : ratReal mQ * wc.1.ubOf ≤ (B.mul (qToB mQ) wc.1).upperBall.ubOf :=
      B_up_ge_g (Bmem_mul (Bmem_qToB mQ) (Bmem_ubOf wc.1)) hu_ok
    have hgb_le : (B.mul (qToB mQ) wc.2.1).lowerBall.lbOf ≤ ratReal mQ * wc.2.1.lbOf :=
      B_lo_le_g (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.1)) hgb_ok
    have hgv_le : (B.mul (qToB mQ) wc.2.2.1).lowerBall.lbOf ≤ ratReal mQ * wc.2.2.1.lbOf :=
      B_lo_le_g (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.2.1)) hgv_ok
    have hmul := mul_le_mul_of_nonneg_left hw.2.2.2 hm_nn
    nlinarith [mul_le_mul_of_nonneg_right hgb_le hdB_nn, mul_le_mul_of_nonneg_right hgv_le hdV_nn]
  | splitCos2Pi s4Min kCerts wCap =>
    unfold r evalCoupledCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hok
    obtain ⟨hm_nn_b, hokw⟩ := band_eq_true_iff.mp h1
    obtain ⟨hokc, hu_ok⟩ := band_eq_true_iff.mp h2
    obtain ⟨_, hc_ok⟩ := band_eq_true_iff.mp hokc
    have ⟨hm_ok, hm_nn⟩ := qNonneg_sound hm_nn_b
    have hm_okB : (qToB mQ).ok = true := (qToB_ok_iff mQ).mpr hm_ok
    have hw := evalW1dCell_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn hbHi_le1 hvLo_nn
      hBlo hBhi hVlo hVhi wCap hokw
    set wc := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    have hs4 : ratReal s4Min ≤ S.S4c := by
      have := checkCos2Pi_sound S hc_ok hBlo hBhi hVlo hVhi; simpa using this
    set d0 := (B.scalePow2 (qToB s4Min) 1).lowerBall
    have hd0_ok : d0.ok = true := (B_sub_ok_parts (B_up_ok_g hu_ok)).2
    have hd0_le : d0.lbOf ≤ 2 * ratReal s4Min := B_lo_le_g (Bmem_double (Bmem_qToB s4Min)) hd0_ok
    have hgb_ok : (B.mul (qToB mQ) wc.2.1).lowerBall.ok = true := by
      rw [(B.lowerBall_spec _).1]; exact B_mul_ok_of hm_okB hw.2.1
    have hgv_ok : (B.mul (qToB mQ) wc.2.2.1).lowerBall.ok = true := by
      rw [(B.lowerBall_spec _).1]; exact B_mul_ok_of hm_okB hw.2.2.1
    refine ⟨hu_ok, hgb_ok, hgv_ok, ?_⟩
    have hu_ge : ratReal mQ * wc.1.ubOf - d0.lbOf ≤
        (B.sub (B.mul (qToB mQ) wc.1) d0).upperBall.ubOf :=
      B_up_ge_g (Bmem_sub (Bmem_mul (Bmem_qToB mQ) (Bmem_ubOf wc.1)) (Bmem_lbOf d0)) hu_ok
    have hgb_le : (B.mul (qToB mQ) wc.2.1).lowerBall.lbOf ≤ ratReal mQ * wc.2.1.lbOf :=
      B_lo_le_g (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.1)) hgb_ok
    have hgv_le : (B.mul (qToB mQ) wc.2.2.1).lowerBall.lbOf ≤ ratReal mQ * wc.2.2.1.lbOf :=
      B_lo_le_g (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.2.1)) hgv_ok
    have hmul := mul_le_mul_of_nonneg_left hw.2.2.2 hm_nn
    nlinarith [mul_le_mul_of_nonneg_right hgb_le hdB_nn, mul_le_mul_of_nonneg_right hgv_le hdV_nn]
  | splitDirectC c wCap =>
    unfold r evalCoupledCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hok
    obtain ⟨hm_nn_b, hokw⟩ := band_eq_true_iff.mp h1
    obtain ⟨hokd, h3⟩ := band_eq_true_iff.mp h2
    obtain ⟨hu_ok, h4⟩ := band_eq_true_iff.mp h3
    obtain ⟨hgb_ok, hgv_ok⟩ := band_eq_true_iff.mp h4
    obtain ⟨hd_ok, hd_nex⟩ := band_eq_true_iff.mp hokd
    have hd_ex_f : (evalDirectC bLoQ bHiQ vLoQ c).excluded = false := by
      cases h : (evalDirectC bLoQ bHiQ vLoQ c).excluded
      · rfl
      · rw [bsel_tg h] at hd_nex; cases hd_nex
    have ⟨_, hm_nn⟩ := qNonneg_sound hm_nn_b
    have hw := evalW1dCell_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn hbHi_le1 hvLo_nn
      hBlo hBhi hVlo hVhi wCap hokw
    have hd := evalDirectC_sound S hBlo hBhi hVlo hd_ok
    change if (evalDirectC bLoQ bHiQ vLoQ c).excluded = true then False else _ at hd
    rw [hd_ex_f, if_neg (by decide)] at hd
    set wc := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    set d := evalDirectC bLoQ bHiQ vLoQ c
    refine ⟨hu_ok, hgb_ok, hgv_ok, ?_⟩
    have hu_ge : ratReal mQ * wc.1.ubOf - d.d0Lb.lbOf ≤
        (B.sub (B.mul (qToB mQ) wc.1) d.d0Lb).upperBall.ubOf :=
      B_up_ge_g (Bmem_sub (Bmem_mul (Bmem_qToB mQ) (Bmem_ubOf wc.1)) (Bmem_lbOf d.d0Lb)) hu_ok
    have hgb_le : (B.add (B.mul (qToB mQ) wc.2.1) d.gBLb).lowerBall.lbOf ≤
        ratReal mQ * wc.2.1.lbOf + d.gBLb.lbOf :=
      B_lo_le_g (Bmem_add (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.1)) (Bmem_lbOf d.gBLb)) hgb_ok
    have hgv_le : (B.add (B.mul (qToB mQ) wc.2.2.1) d.gVLb).lowerBall.lbOf ≤
        ratReal mQ * wc.2.2.1.lbOf + d.gVLb.lbOf :=
      B_lo_le_g (Bmem_add (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.2.1)) (Bmem_lbOf d.gVLb)) hgv_ok
    have hmul := mul_le_mul_of_nonneg_left hw.2.2.2 hm_nn
    nlinarith [hd.2.2.2.1, mul_le_mul_of_nonneg_right hgb_le hdB_nn,
               mul_le_mul_of_nonneg_right hgv_le hdV_nn]
  | splitS4Direct spec s0 s1 useCap useFlat wCap =>
    unfold r evalCoupledCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hok
    obtain ⟨hm_nn_b, hokw⟩ := band_eq_true_iff.mp h1
    obtain ⟨hokd, h3⟩ := band_eq_true_iff.mp h2
    obtain ⟨hu_ok, h4⟩ := band_eq_true_iff.mp h3
    obtain ⟨hgb_ok, hgv_ok⟩ := band_eq_true_iff.mp h4
    obtain ⟨hd_ok, hd_nex⟩ := band_eq_true_iff.mp hokd
    have hd_ex_f : (evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap useFlat).excluded = false := by
      cases h : (evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap useFlat).excluded
      · rfl
      · rw [bsel_tg h] at hd_nex; cases hd_nex
    have ⟨_, hm_nn⟩ := qNonneg_sound hm_nn_b
    have hw := evalW1dCell_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn hbHi_le1 hvLo_nn
      hBlo hBhi hVlo hVhi wCap hokw
    have hd := evalS4Direct_sound S hBlo hBhi hVlo hVhi hd_ok
    change if (evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap useFlat).excluded = true then False else _ at hd
    rw [hd_ex_f, if_neg (by decide)] at hd
    set wc := evalW1dCell bLoQ bHiQ vLoQ vHiQ wCap
    set d := evalS4Direct bLoQ bHiQ vLoQ vHiQ spec s0 s1 useCap useFlat
    refine ⟨hu_ok, hgb_ok, hgv_ok, ?_⟩
    have hu_ge : ratReal mQ * wc.1.ubOf - d.d0Lb.lbOf ≤
        (B.sub (B.mul (qToB mQ) wc.1) d.d0Lb).upperBall.ubOf :=
      B_up_ge_g (Bmem_sub (Bmem_mul (Bmem_qToB mQ) (Bmem_ubOf wc.1)) (Bmem_lbOf d.d0Lb)) hu_ok
    have hgb_le : (B.add (B.mul (qToB mQ) wc.2.1) d.gBLb).lowerBall.lbOf ≤
        ratReal mQ * wc.2.1.lbOf + d.gBLb.lbOf :=
      B_lo_le_g (Bmem_add (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.1)) (Bmem_lbOf d.gBLb)) hgb_ok
    have hgv_le : (B.add (B.mul (qToB mQ) wc.2.2.1) d.gVLb).lowerBall.lbOf ≤
        ratReal mQ * wc.2.2.1.lbOf + d.gVLb.lbOf :=
      B_lo_le_g (Bmem_add (Bmem_mul (Bmem_qToB mQ) (Bmem_lbOf wc.2.2.1)) (Bmem_lbOf d.gVLb)) hgv_ok
    have hmul := mul_le_mul_of_nonneg_left hw.2.2.2 hm_nn
    nlinarith [hd.2.2.2, mul_le_mul_of_nonneg_right hgb_le hdB_nn,
               mul_le_mul_of_nonneg_right hgv_le hdV_nn]
  | xtildePanels gLoc uLoc uT d0Base linPanels tailExcl =>
    unfold r evalCoupledCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hokAll, hgb_gv⟩ := band_eq_true_iff.mp hok
    obtain ⟨hgb_ok, hgv_ok⟩ := band_eq_true_iff.mp hgb_gv
    obtain ⟨hp, hrest⟩ := band_eq_true_iff.mp hokAll
    obtain ⟨hmg, hu⟩ := band_eq_true_iff.mp hp
    obtain ⟨_, hgl_nn_b⟩ := band_eq_true_iff.mp hmg
    obtain ⟨huLoc_ok, _⟩ := band_eq_true_iff.mp hu
    obtain ⟨hokD0, htl⟩ := band_eq_true_iff.mp hrest
    obtain ⟨hokTail, hokLin⟩ := band_eq_true_iff.mp htl
    have ⟨_, hgl_nn⟩ := qNonneg_sound hgl_nn_b
    have huLim_ok : (qToB uLoc).upperBall.ok = true := by
      rw [(B.upperBall_spec _).1]; exact (qToB_ok_iff uLoc).mpr huLoc_ok
    have hd0 := evalD0Flat_sound S hBlo hBhi hVlo hVhi d0Base hokD0
    have htri := (trivXtildeMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hBlo hBhi hVlo hVhi).2
    have hx_le : S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal uT := by
      cases hq : qLe (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) uT
      · rw [bsel_fg hq] at hokTail
        by_contra hgt
        push Not at hgt
        exact checkXtildeExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
          hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tailExcl (xPrevQ := uT) hgt.le (Or.inr hgt) hokTail
      · exact htri.trans (qLe_sound hq).2.2
    have hlin_bd : ratReal mQ * S.W1d - 2 * S.S4c +
        ratReal gLoc * ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal uLoc := by
      cases hlp : linPanels with
      | nil => rw [hlp] at hokLin; cases hokLin
      | cons p0 pr =>
        rw [hlp] at hokLin
        have hx_nn : 0 ≤ S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) := by
          have hsq : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hbLo_nn hBlo 2
          linarith [w1d_nonneg S]
        exact checkXtildeLinLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
          hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi
          hd0.2 (Bmem_qToB uLoc) hx_le (p0 :: pr) (xPrevQ := qZero) qOk_zero
          (by rw [ratReal_zero]) (by rw [ratReal_zero]; exact hx_nn)
          (Or.inl (List.cons_ne_nil _ _)) hokLin
    have hgb_le : (qToB (qMul (qMul (2, 1) bLoQ) gLoc)).lowerBall.lbOf ≤
        2 * ratReal bLoQ * ratReal gLoc := by
      have h := B_lo_le_g (Bmem_qToB (qMul (qMul (2, 1) bLoQ) gLoc)) hgb_ok
      rwa [ratReal_mul, ratReal_mul, show ratReal (2, 1) = 2 by norm_num [ratReal]] at h
    have hgv_le : (qToB gLoc).lowerBall.lbOf ≤ ratReal gLoc := B_lo_le_g (Bmem_qToB gLoc) hgv_ok
    have hu_ub : ratReal uLoc ≤ (qToB uLoc).upperBall.ubOf := B_up_ge_g (Bmem_qToB uLoc) huLim_ok
    have hsq_ge : 2 * ratReal bLoQ * (S.β - ratReal bLoQ) ≤ S.β ^ 2 - ratReal bLoQ ^ 2 := by
      nlinarith [sq_nonneg (S.β - ratReal bLoQ)]
    refine ⟨huLim_ok, hgb_ok, hgv_ok, ?_⟩
    have hmul_b : ratReal gLoc * (2 * ratReal bLoQ * (S.β - ratReal bLoQ)) ≤
        ratReal gLoc * (S.β ^ 2 - ratReal bLoQ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_ge hgl_nn
    nlinarith [mul_le_mul_of_nonneg_right hgb_le hdB_nn, mul_le_mul_of_nonneg_right hgv_le hdV_nn]
  | xtildeVPanels gBLoc gVLoc uLoc uTV d0Base linPanels tailExcl =>
    unfold r evalCoupledCell at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hokAll, hgb_gv⟩ := band_eq_true_iff.mp hok
    obtain ⟨hgb_ok, hgv_ok⟩ := band_eq_true_iff.mp hgb_gv
    obtain ⟨hp, hrest⟩ := band_eq_true_iff.mp hokAll
    obtain ⟨hmg, hgu⟩ := band_eq_true_iff.mp hp
    obtain ⟨_, _⟩ := band_eq_true_iff.mp hmg
    obtain ⟨_, hu⟩ := band_eq_true_iff.mp hgu
    obtain ⟨huLoc_ok, _⟩ := band_eq_true_iff.mp hu
    obtain ⟨hokD0, htl⟩ := band_eq_true_iff.mp hrest
    obtain ⟨hokTail, hokLin⟩ := band_eq_true_iff.mp htl
    have huLim_ok : (qToB uLoc).upperBall.ok = true := by
      rw [(B.upperBall_spec _).1]; exact (qToB_ok_iff uLoc).mpr huLoc_ok
    have hd0 := evalD0Flat_sound S hBlo hBhi hVlo hVhi d0Base hokD0
    have htri := (trivXtildeVMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn
      hBlo hBhi hVlo hVhi).2
    set x := S.W1d + (S.v - ratReal vLoQ)
    have hx_le : x ≤ ratReal uTV := by
      cases hq : qLe (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) uTV
      · rw [bsel_fg hq] at hokTail
        by_contra hgt
        push Not at hgt
        exact checkXtildeVExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
          hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tailExcl uTV hgt.le (Or.inr hgt) hokTail
      · exact htri.trans (qLe_sound hq).2.2
    have hlin_bd : ratReal mQ * S.W1d - 2 * S.S4c +
        ratReal gBLoc * (S.β - ratReal bLoQ) + ratReal gVLoc * (S.v - ratReal vLoQ) ≤ ratReal uLoc := by
      cases hlp : linPanels with
      | nil => rw [hlp] at hokLin; cases hokLin
      | cons p0 pr =>
        rw [hlp] at hokLin
        have hx_nn : 0 ≤ x := by linarith [w1d_nonneg S]
        exact checkXtildeVLinLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
          hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi
          (BLb_of_Bmem (Bmem_lbOf (evalD0Flat bLoQ bHiQ vLoQ vHiQ d0Base).1)) hd0.2
          (Bmem_qToB gBLoc) (BLb_of_Bmem (Bmem_qToB uLoc)) hx_le
          (p0 :: pr) qZero qOk_zero (by rw [ratReal_zero])
          (by rw [ratReal_zero]; exact hx_nn) (Or.inl (List.cons_ne_nil _ _)) hokLin
    have hgb_le : (qToB gBLoc).lbOf ≤ ratReal gBLoc :=
      ((Bin_iff_Icc _ _).mp (Bmem_qToB gBLoc hgb_ok)).1
    have hgv_le : (qToB gVLoc).lbOf ≤ ratReal gVLoc :=
      ((Bin_iff_Icc _ _).mp (Bmem_qToB gVLoc hgv_ok)).1
    have hu_ub : ratReal uLoc ≤ (qToB uLoc).upperBall.ubOf := B_up_ge_g (Bmem_qToB uLoc) huLim_ok
    refine ⟨huLim_ok, hgb_ok, hgv_ok, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hgb_le hdB_nn, mul_le_mul_of_nonneg_right hgv_le hdV_nn]

/-- Exact 2D plane re-tilting on a sub-cell `[bi, bi1] × [vj, vj1]` (`Engines.fit_2d_plane_cell_le`). -/
theorem checkRetiltCell_sound {bLoG vLoG bi bi1 vj vj1 gBG gVG uGlob : QPair}
    {uLoc gBLoc gVLoc : B} {f β v : ℝ}
    (hbLoG_ok : qOk bLoG = true) (hvLoG_ok : qOk vLoG = true)
    (hbi_ok : qOk bi = true) (hbi1_ok : qOk bi1 = true)
    (hvj_ok : qOk vj = true) (hvj1_ok : qOk vj1 = true)
    (hβ_lo : ratReal bi ≤ β) (hβ_hi : β ≤ ratReal bi1)
    (hv_lo : ratReal vj ≤ v) (hv_hi : v ≤ ratReal vj1)
    (hloc : f + gBLoc.lbOf * (β - ratReal bi) + gVLoc.lbOf * (v - ratReal vj) ≤ uLoc.ubOf)
    (hchk : checkRetiltCell bLoG vLoG bi bi1 vj vj1 gBG gVG uGlob uLoc gBLoc gVLoc = true) :
    f + ratReal gBG * (β - ratReal bLoG) + ratReal gVG * (v - ratReal vLoG) ≤ ratReal uGlob := by
  unfold checkRetiltCell at hchk
  have h1 := fit_2d_plane_cell_le (F := fun _ _ => f)
    { b_lo := ratReal bi, b_hi := ratReal bi1, v_lo := ratReal vj, v_hi := ratReal vj1,
      U_loc := uLoc.ubOf, g_B_loc := gBLoc.lbOf, g_V_loc := gVLoc.lbOf }
    (B_lo := ratReal bLoG) (V_lo := ratReal vLoG)
    (g_B := ratReal gBG) (g_V := ratReal gVG)
    hβ_lo hβ_hi hv_lo hv_hi hloc
  dsimp only [YuQ9.Fourier.posPart] at h1
  have hbi_s : Bmem (qToB (qSub bi bLoG)) (ratReal bi - ratReal bLoG) := by
    rw [← ratReal_sub hbi_ok hbLoG_ok]; exact Bmem_qToB _
  have hvj_s : Bmem (qToB (qSub vj vLoG)) (ratReal vj - ratReal vLoG) := by
    rw [← ratReal_sub hvj_ok hvLoG_ok]; exact Bmem_qToB _
  have hdb : Bmem (qToB (qSub bi1 bi)) (ratReal bi1 - ratReal bi) := by
    rw [← ratReal_sub hbi1_ok hbi_ok]; exact Bmem_qToB _
  have hdv : Bmem (qToB (qSub vj1 vj)) (ratReal vj1 - ratReal vj) := by
    rw [← ratReal_sub hvj1_ok hvj_ok]; exact Bmem_qToB _
  have hrhs : Bmem (B.add (B.add (B.add uLoc (B.mul (qToB gBG) (qToB (qSub bi bLoG))))
        (B.mul (qToB gVG) (qToB (qSub vj vLoG))))
      (B.add (B.mul (posPartB (B.sub (qToB gBG) gBLoc)) (qToB (qSub bi1 bi)))
             (B.mul (posPartB (B.sub (qToB gVG) gVLoc)) (qToB (qSub vj1 vj)))))
      (uLoc.ubOf + ratReal gBG * (ratReal bi - ratReal bLoG) +
        ratReal gVG * (ratReal vj - ratReal vLoG) +
        (max (ratReal gBG - gBLoc.lbOf) 0 * (ratReal bi1 - ratReal bi) +
         max (ratReal gVG - gVLoc.lbOf) 0 * (ratReal vj1 - ratReal vj))) := by
    have hadd := Bmem_add
      (Bmem_add (Bmem_add (Bmem_ubOf uLoc) (Bmem_mul (Bmem_qToB gBG) hbi_s))
        (Bmem_mul (Bmem_qToB gVG) hvj_s))
      (Bmem_add (Bmem_mul (Bmem_posPartB (Bmem_sub (Bmem_qToB gBG) (Bmem_lbOf gBLoc))) hdb)
        (Bmem_mul (Bmem_posPartB (Bmem_sub (Bmem_qToB gVG) (Bmem_lbOf gVLoc))) hdv))
    simpa [add_assoc] using hadd
  have hle := B.le_sound hchk hrhs (Bmem_qToB uGlob)
  linarith

private lemma lastCutEq_ok_and_hi : ∀ (cuts : List QPair) (lo hi : QPair),
    qOk lo = true → lastCutEq lo hi cuts = true →
      cuts ≠ [] ∧ (∀ x ∈ cuts, qOk x = true) ∧
      ∃ r, ratReal lo ≤ r ∧ r = ratReal hi := by
  intro cuts
  induction cuts with
  | nil => intro _ _ _ h; unfold lastCutEq at h; cases h
  | cons c rest ih =>
    intro lo hi hlo h
    cases rest with
    | nil =>
      unfold lastCutEq at h
      obtain ⟨hle, heq⟩ := band_eq_true_iff.mp h
      have ⟨_, hc_ok, hle_r⟩ := qLe_sound hle
      have heq_r := (qEq_sound heq).2.2
      exact ⟨List.cons_ne_nil _ _, fun x hx => by simp at hx; rwa [hx],
        ratReal hi, hle_r.trans_eq heq_r, rfl⟩
    | cons c2 r2 =>
      unfold lastCutEq at h
      obtain ⟨hle, hrest⟩ := band_eq_true_iff.mp h
      have ⟨_, hc_ok, hle_r⟩ := qLe_sound hle
      obtain ⟨_, hmem, y, hy1, hy2⟩ := ih c hi hc_ok hrest
      refine ⟨List.cons_ne_nil _ _, fun x hx => ?_, y, hle_r.trans hy1, hy2⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc_ok
      · exact hmem x hx'

private lemma lastCutEq_last_le : ∀ (cuts : List QPair) (lo hi : QPair) {v : ℝ},
    lastCutEq lo hi cuts = true → ratReal lo ≤ v → v ≤ ratReal hi →
    ∃ k : QPair, k ∈ cuts ∧ v ≤ ratReal k := by
  intro cuts
  induction cuts with
  | nil => intro _ _ _ h; cases h
  | cons c rest ih =>
    intro lo hi v h hlo hhi
    cases rest with
    | nil =>
      unfold lastCutEq at h
      obtain ⟨_, heq⟩ := band_eq_true_iff.mp h
      exact ⟨c, by simp, by linarith [(qEq_sound heq).2.2]⟩
    | cons c2 r2 =>
      unfold lastCutEq at h
      obtain ⟨_, hrest⟩ := band_eq_true_iff.mp h
      rcases le_or_gt v (ratReal c) with hc | hgt
      · exact ⟨c, by simp, hc⟩
      · obtain ⟨k, hk, hvk⟩ := ih c hi hrest hgt.le hhi
        exact ⟨k, List.mem_cons_of_mem _ hk, hvk⟩

private lemma checkCutRow_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (obj : FourierObj)
    (bLoG vLoG bi bi1 gBG gVG uGlob : QPair)
    (hbLoG_ok : qOk bLoG = true) (hvLoG_ok : qOk vLoG = true)
    (hbi_ok : qOk bi = true) (hbi1_ok : qOk bi1 = true)
    (hbi_nn : 0 ≤ ratReal bi) (hbi1_le1 : ratReal bi1 ≤ 1)
    (hβ_lo : ratReal bi ≤ S.β) (hβ_hi : S.β ≤ ratReal bi1)
    (vHiG : QPair) (hv_hi_G : S.v ≤ ratReal vHiG) :
    ∀ (vCuts : List QPair) (row : List CutCellCert) (vPrev : QPair),
      qOk vPrev = true → 0 ≤ ratReal vPrev →
      lastCutEq vPrev vHiG vCuts = true →
      ratReal vPrev ≤ S.v →
      checkCutRow obj bLoG vLoG bi bi1 gBG gVG uGlob vPrev vCuts row = true →
      match obj with
      | .w1d => S.W1d + ratReal gBG * (S.β - ratReal bLoG) +
          ratReal gVG * (S.v - ratReal vLoG) ≤ ratReal uGlob
      | .coupled mQ => ratReal mQ * S.W1d - 2 * S.S4c +
          ratReal gBG * (S.β - ratReal bLoG) +
          ratReal gVG * (S.v - ratReal vLoG) ≤ ratReal uGlob := by
  intro vCuts
  induction vCuts with
  | nil => intro row vPrev _ _ hspan _ hc; cases row <;> cases hspan
  | cons vNext vRest ih =>
    intro row vPrev hvPrev_ok hvPrev_nn hspan hlo hc
    cases row with
    | nil => cases vRest <;> cases hc
    | cons cell cRest =>
      cases vRest with
      | nil =>
        cases cRest with
        | nil =>
          unfold lastCutEq at hspan
          obtain ⟨hle_s, heq_s⟩ := band_eq_true_iff.mp hspan
          have hvNext_ok : qOk vNext = true := (qLe_sound hle_s).2.1
          have hv_le : S.v ≤ ratReal vNext := by linarith [(qEq_sound heq_s).2.2]
          unfold checkCutRow at hc
          obtain ⟨_, hbody⟩ := band_eq_true_iff.mp hc
          cases obj with
          | w1d =>
            cases cell with
            | excluded ce => exact (checkCellExcl_sound S hβ_lo hβ_hi hlo hv_le hbody).elim
            | w1d cw =>
              obtain ⟨hokw, hret⟩ := band_eq_true_iff.mp hbody
              have hw := evalW1dCell_sound S hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hbi_nn hbi1_le1 hvPrev_nn hβ_lo hβ_hi hlo hv_le cw hokw
              exact checkRetiltCell_sound hbLoG_ok hvLoG_ok hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hβ_lo hβ_hi hlo hv_le hw.2.2.2 hret
            | coupled _ => cases hbody
          | coupled mQ =>
            cases cell with
            | excluded ce => exact (checkCellExcl_sound S hβ_lo hβ_hi hlo hv_le hbody).elim
            | coupled cc =>
              obtain ⟨hokc, hret⟩ := band_eq_true_iff.mp hbody
              have hcp := evalCoupledCell_sound S hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hbi_nn hbi1_le1 hvPrev_nn hβ_lo hβ_hi hlo hv_le cc hokc
              exact checkRetiltCell_sound hbLoG_ok hvLoG_ok hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hβ_lo hβ_hi hlo hv_le hcp.2.2.2 hret
            | w1d _ => cases hbody
        | cons _ _ =>
          unfold checkCutRow at hc
          exact absurd (band_eq_true_iff.mp hc).2 (by simp [checkCutRow])
      | cons v2 vr2 =>
        unfold lastCutEq at hspan
        obtain ⟨hle_s, hspan'⟩ := band_eq_true_iff.mp hspan
        have ⟨_, hvNext_ok, hle_r⟩ := qLe_sound hle_s
        unfold checkCutRow at hc
        obtain ⟨hokCell, hrest⟩ := band_eq_true_iff.mp hc
        obtain ⟨_, hbody⟩ := band_eq_true_iff.mp hokCell
        rcases le_or_gt S.v (ratReal vNext) with hv_le | hv_gt
        · cases obj with
          | w1d =>
            cases cell with
            | excluded ce => exact (checkCellExcl_sound S hβ_lo hβ_hi hlo hv_le hbody).elim
            | w1d cw =>
              obtain ⟨hokw, hret⟩ := band_eq_true_iff.mp hbody
              have hw := evalW1dCell_sound S hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hbi_nn hbi1_le1 hvPrev_nn hβ_lo hβ_hi hlo hv_le cw hokw
              exact checkRetiltCell_sound hbLoG_ok hvLoG_ok hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hβ_lo hβ_hi hlo hv_le hw.2.2.2 hret
            | coupled _ => cases hbody
          | coupled mQ =>
            cases cell with
            | excluded ce => exact (checkCellExcl_sound S hβ_lo hβ_hi hlo hv_le hbody).elim
            | coupled cc =>
              obtain ⟨hokc, hret⟩ := band_eq_true_iff.mp hbody
              have hcp := evalCoupledCell_sound S hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hbi_nn hbi1_le1 hvPrev_nn hβ_lo hβ_hi hlo hv_le cc hokc
              exact checkRetiltCell_sound hbLoG_ok hvLoG_ok hbi_ok hbi1_ok hvPrev_ok hvNext_ok
                hβ_lo hβ_hi hlo hv_le hcp.2.2.2 hret
            | w1d _ => cases hbody
        · exact ih cRest vNext hvNext_ok (hvPrev_nn.trans hle_r) hspan' hv_gt.le hrest

private lemma checkCutGrid_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (obj : FourierObj)
    (bLoG bHiG vLoG vHiG gBG gVG uGlob : QPair)
    (vCuts : List QPair)
    (hbLoG_ok : qOk bLoG = true) (hvLoG_ok : qOk vLoG = true)
    (hvLoG_nn : 0 ≤ ratReal vLoG)
    (hVspan : lastCutEq vLoG vHiG vCuts = true)
    (hVlo : ratReal vLoG ≤ S.v) (hVhi : S.v ≤ ratReal vHiG)
    (hbHi_le1 : ratReal bHiG ≤ 1) (hBhi : S.β ≤ ratReal bHiG) :
    ∀ (bCuts : List QPair) (grid : List (List CutCellCert)) (bPrev : QPair),
      qOk bPrev = true → 0 ≤ ratReal bPrev →
      lastCutEq bPrev bHiG bCuts = true →
      ratReal bPrev ≤ S.β →
      checkCutGrid obj bLoG vLoG gBG gVG uGlob vCuts bPrev bCuts grid = true →
      match obj with
      | .w1d => S.W1d + ratReal gBG * (S.β - ratReal bLoG) +
          ratReal gVG * (S.v - ratReal vLoG) ≤ ratReal uGlob
      | .coupled mQ => ratReal mQ * S.W1d - 2 * S.S4c +
          ratReal gBG * (S.β - ratReal bLoG) +
          ratReal gVG * (S.v - ratReal vLoG) ≤ ratReal uGlob := by
  intro bCuts
  induction bCuts with
  | nil => intro _ _ _ _ hspan _ _; cases hspan
  | cons bNext bRest ih =>
    intro grid bPrev hbPrev_ok hbPrev_nn hspan hlo hc
    cases grid with
    | nil => unfold checkCutGrid at hc; cases hc
    | cons row rRest =>
      unfold checkCutGrid at hc
      obtain ⟨hrow_all, hrest⟩ := band_eq_true_iff.mp hc
      obtain ⟨hle_b, hrow⟩ := band_eq_true_iff.mp hrow_all
      have ⟨_, hbNext_ok, hle_r⟩ := qLe_sound hle_b
      have hbNext_le_hi : ratReal bNext ≤ ratReal bHiG := by
        cases bRest with
        | nil =>
          unfold lastCutEq at hspan
          exact ((qEq_sound (band_eq_true_iff.mp hspan).2).2.2).le
        | cons _ _ =>
          unfold lastCutEq at hspan
          have h := (lastCutEq_ok_and_hi _ bNext bHiG hbNext_ok (band_eq_true_iff.mp hspan).2).2.2
          obtain ⟨y, hy1, hy2⟩ := h; linarith
      rcases le_or_gt S.β (ratReal bNext) with hb_le | hb_gt
      · exact checkCutRow_sound S obj bLoG vLoG bPrev bNext gBG gVG uGlob
          hbLoG_ok hvLoG_ok hbPrev_ok hbNext_ok hbPrev_nn (hbNext_le_hi.trans hbHi_le1)
          hlo hb_le vHiG hVhi vCuts row vLoG hvLoG_ok hvLoG_nn hVspan hVlo hrow
      · cases bRest with
        | nil =>
          unfold lastCutEq at hspan
          have heq := (qEq_sound (band_eq_true_iff.mp hspan).2).2.2
          linarith
        | cons b2 br2 =>
          unfold lastCutEq at hspan
          exact ih rRest bNext hbNext_ok (hbPrev_nn.trans hle_r)
            (band_eq_true_iff.mp hspan).2 hb_gt.le hrest

/-- **Top-Level Soundness for `checkFourierCut` on `FourierSection`!**
Works uniformly for BOTH pure `W₁(d)` (`.w1d`, rows `98, 115, 116`) and coupled
`m W₁(d) - 2 S₄(c)` (`.coupled m`, rows `117, 118..132`) across ALL tilt modes `0..4`. -/
theorem checkFourierCut_sound_section {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {cert : FourierCutCert}
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    match cert.obj with
    | .w1d => S.W1d + ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob
    | .coupled mQ => ratReal mQ * S.W1d - 2 * S.S4c +
        ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob := by
  unfold checkFourierCut at hchk
  obtain ⟨hhdr, hgrid⟩ := band_eq_true_iff.mp hchk
  obtain ⟨hbo, hps⟩ := band_eq_true_iff.mp hhdr
  obtain ⟨hbox, _⟩ := band_eq_true_iff.mp hbo
  obtain ⟨_, hspan⟩ := band_eq_true_iff.mp hps
  obtain ⟨hB, hV⟩ := band_eq_true_iff.mp hbox
  obtain ⟨hbl_nn_b, hB_le⟩ := band_eq_true_iff.mp hB
  obtain ⟨_, hbh_le1_b⟩ := band_eq_true_iff.mp hB_le
  obtain ⟨hvl_nn_b, _⟩ := band_eq_true_iff.mp hV
  obtain ⟨hbSpan, hvSpan⟩ := band_eq_true_iff.mp hspan
  have ⟨hbl_ok, hbl_nn⟩ := qNonneg_sound hbl_nn_b
  have ⟨hvl_ok, hvl_nn⟩ := qNonneg_sound hvl_nn_b
  have hbh_le1 : ratReal cert.bHi ≤ 1 := by simpa [ratReal_one] using (qLe_sound hbh_le1_b).2.2
  exact checkCutGrid_sound S cert.obj cert.bLo cert.bHi cert.vLo cert.vHi cert.gB cert.gV
    cert.uGlob cert.vCuts hbl_ok hvl_ok hvl_nn hvSpan hVlo hVhi hbh_le1 hBhi
    cert.bCuts cert.grid cert.bLo hbl_ok hbl_nn hbSpan hBlo hgrid

private lemma checkExclRow_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (bi bi1 vHiG : QPair)
    (hβ_lo : ratReal bi ≤ S.β) (hβ_hi : S.β ≤ ratReal bi1) (hv_hi : S.v ≤ ratReal vHiG) :
    ∀ (vCuts : List QPair) (row : List CellExclCert) (vPrev : QPair),
      lastCutEq vPrev vHiG vCuts = true →
      ratReal vPrev ≤ S.v →
      checkExclRow bi bi1 vPrev vCuts row = true → False := by
  intro vCuts
  induction vCuts with
  | nil => intro _ _ hspan _ _; cases hspan
  | cons vNext vRest ih =>
    intro row vPrev hspan hlo hc
    cases row with
    | nil => unfold checkExclRow at hc; cases hc
    | cons ce cRest =>
      unfold checkExclRow at hc
      obtain ⟨hcell, hrest⟩ := band_eq_true_iff.mp hc
      obtain ⟨_, hce⟩ := band_eq_true_iff.mp hcell
      rcases le_or_gt S.v (ratReal vNext) with hv_le | hv_gt
      · exact checkCellExcl_sound S hβ_lo hβ_hi hlo hv_le hce
      · cases vRest with
        | nil =>
          unfold lastCutEq at hspan
          have heq := (qEq_sound (band_eq_true_iff.mp hspan).2).2.2
          linarith
        | cons _ _ =>
          unfold lastCutEq at hspan
          exact ih cRest vNext (band_eq_true_iff.mp hspan).2 hv_gt.le hrest

private lemma checkExclGrid_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (bHiG vLoG vHiG : QPair) (vCuts : List QPair)
    (hVspan : lastCutEq vLoG vHiG vCuts = true)
    (hVlo : ratReal vLoG ≤ S.v) (hVhi : S.v ≤ ratReal vHiG) (hBhi : S.β ≤ ratReal bHiG) :
    ∀ (bCuts : List QPair) (grid : List (List CellExclCert)) (bPrev : QPair),
      lastCutEq bPrev bHiG bCuts = true →
      ratReal bPrev ≤ S.β →
      checkExclGrid vCuts vLoG bPrev bCuts grid = true → False := by
  intro bCuts
  induction bCuts with
  | nil => intro _ _ hspan _ _; cases hspan
  | cons bNext bRest ih =>
    intro grid bPrev hspan hlo hc
    cases grid with
    | nil => unfold checkExclGrid at hc; cases hc
    | cons row rRest =>
      unfold checkExclGrid at hc
      obtain ⟨hrow_all, hrest⟩ := band_eq_true_iff.mp hc
      obtain ⟨_, hrow⟩ := band_eq_true_iff.mp hrow_all
      rcases le_or_gt S.β (ratReal bNext) with hb_le | hb_gt
      · exact checkExclRow_sound S bPrev bNext vHiG hlo hb_le hVhi vCuts row vLoG hVspan hVlo hrow
      · cases bRest with
        | nil =>
          unfold lastCutEq at hspan
          have heq := (qEq_sound (band_eq_true_iff.mp hspan).2).2.2
          linarith
        | cons _ _ =>
          unfold lastCutEq at hspan
          exact ih rRest bNext (band_eq_true_iff.mp hspan).2 hb_gt.le hrest

/-- **Top-Level Soundness for `checkFourierExcl` on `FourierSection` (`fourier_w1d` box exclusion)!** -/
theorem checkFourierExcl_sound_section {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {cert : FourierExclCert}
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierExcl cert = true) : False := by
  unfold checkFourierExcl at hchk
  obtain ⟨hhdr, hgrid⟩ := band_eq_true_iff.mp hchk
  obtain ⟨_, hspan⟩ := band_eq_true_iff.mp hhdr
  obtain ⟨hbSpan, hvSpan⟩ := band_eq_true_iff.mp hspan
  exact checkExclGrid_sound S cert.bHi cert.vLo cert.vHi cert.vCuts hvSpan hVlo hVhi hBhi
    cert.bCuts cert.grid cert.bLo hbSpan hBlo hgrid

end YuQ9.Cert.FourierSound


