-- Prove2me | Definitions.hex_e1.hex_8d.Def_YuQ9_Cert_FourierSoundCos
-- name    : YuQ9_Cert_FourierSoundCos
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:05:19.767614+00:00
-- url     : https://prove2.me/theorems/e18d0b94-6792-5e23-9232-d1902aa6931a
-- title:
--   Upstream lift: YuQ9.Cert.FourierSoundCos
-- statement:
--   Verbatim lift of the upstream file YuQ9.Cert.FourierSoundCos from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: `z ↦ cos z * exp (z² / 2)` is antitone on `[0, π / 2]`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_6a.hex_1f.Def_OAIQ852BL003
import Definitions.hex_51.hex_fc.Def_YuQ9_Cert_Base97EvalRows
import Definitions.hex_c2.hex_09.Def_YuQ9_Cert_FourierSoundCore
import Definitions.hex_72.hex_21.Def_YuQ9_Ell_Ball48
import Definitions.hex_7a.hex_29.Def_YuQ9_Fourier_NewCAuxClean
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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

Soundness of the cosine-tail quadrature (`I_cos / u⁴`, `I_cos_cubic / u⁴`),
`mFreeUb`, and `aFreeUb` from `YuQ9.Cert.FourierEvalCore`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators Topology
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier

private lemma BUb_maxUb_left {a b : B} {y : ℝ} (ha : BUb a y) : BUb (maxUb a b) y :=
  BUb_mono (le_max_left y b.ubOf) (BUb_maxUb ha (fun _ => le_rfl))

private lemma BUb_maxUb_right {a b : B} {y : ℝ} (hb : BUb b y) : BUb (maxUb a b) y :=
  BUb_mono (le_max_right a.ubOf y) (BUb_maxUb (fun _ => le_rfl) hb)

private lemma Bmem_half_const : Bmem B.half (1 / 2 : ℝ) :=
  fun _ => (Bin_iff_Icc B.half (1 / 2 : ℝ)).mpr
    ⟨le_of_eq B.half_exact.2.1, le_of_eq B.half_exact.2.2.symm⟩

private lemma Bmem_ofNat (n : ℕ) : Bmem (B.ofInt (Int.ofNat n)) (n : ℝ) := by
  have h := Bmem_ofInt (Int.ofNat n)
  have heq : ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) := by simp
  rwa [heq] at h

/-! ## 1. Elementary Calculus Helpers for Cosine Lobes -/

/-- `z ↦ cos z * exp (z² / 2)` is antitone on `[0, π / 2]`. -/
private lemma cos_mul_exp_sq_antitone :
    AntitoneOn (fun z : ℝ => Real.cos z * Real.exp (z ^ 2 / 2)) (Icc 0 (Real.pi / 2)) := by
  have hdiff : ∀ z : ℝ, HasDerivAt (fun x : ℝ => Real.cos x * Real.exp (x ^ 2 / 2))
      ((z * Real.cos z - Real.sin z) * Real.exp (z ^ 2 / 2)) z := by
    intro z
    have h1 := Real.hasDerivAt_cos z
    have harg : HasDerivAt (fun x : ℝ => x ^ 2 / 2) z z := by
      have := (hasDerivAt_pow 2 z).div_const (2 : ℝ)
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (Real.exp (z ^ 2 / 2) * z) z :=
      (Real.hasDerivAt_exp _).comp z harg
    exact (h1.mul h2).congr_deriv (by ring)
  have hsin_ge : ∀ z ∈ Icc (0 : ℝ) (Real.pi / 2), z * Real.cos z ≤ Real.sin z := by
    intro z hz
    have hmono : MonotoneOn (fun x : ℝ => Real.sin x - x * Real.cos x) (Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      · exact (by fun_prop : Continuous fun x : ℝ => Real.sin x - x * Real.cos x).continuousOn
      · exact (by fun_prop : Differentiable ℝ fun x : ℝ => Real.sin x - x * Real.cos x).differentiableOn
      · intro x hx
        have hx' : x ∈ Ioo 0 (Real.pi / 2) := by
          rwa [interior_Icc] at hx
        have hd : HasDerivAt (fun t : ℝ => Real.sin t - t * Real.cos t) (x * Real.sin x) x := by
          have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
          exact this.congr_deriv (by dsimp only [id_eq]; ring)
        rw [hd.deriv]
        exact mul_nonneg hx'.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1.le
          (hx'.2.le.trans (by linarith [Real.pi_pos])))
    have h0 := hmono ⟨le_rfl, (by positivity : (0 : ℝ) ≤ Real.pi / 2)⟩ hz hz.1
    simp only [Real.sin_zero, zero_mul, sub_zero] at h0
    linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
  · exact (by fun_prop : Continuous fun z : ℝ => Real.cos z * Real.exp (z ^ 2 / 2)).continuousOn
  · exact (by fun_prop : Differentiable ℝ fun z : ℝ => Real.cos z * Real.exp (z ^ 2 / 2)).differentiableOn
  · intro x hx
    rw [(hdiff x).deriv]
    have hx' : x ∈ Icc 0 (Real.pi / 2) := interior_subset hx
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsin_ge x hx')) (Real.exp_pos _).le

/-- On `[-π/2, π/2]`, `0 ≤ cos z * exp (z² / 2) ≤ 1`. -/
private lemma cos_mul_exp_sq_mem_Icc {z : ℝ} (hz : z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ Real.cos z * Real.exp (z ^ 2 / 2) ∧ Real.cos z * Real.exp (z ^ 2 / 2) ≤ 1 := by
  have hcos : 0 ≤ Real.cos z := Real.cos_nonneg_of_mem_Icc hz
  have hpos : 0 ≤ Real.cos z * Real.exp (z ^ 2 / 2) :=
    mul_nonneg hcos (Real.exp_pos (z ^ 2 / 2)).le
  have hle : Real.cos z * Real.exp (z ^ 2 / 2) ≤ 1 := by
    have h1 := cos_mul_exp_sq_antitone
      ⟨le_rfl, (by positivity : (0 : ℝ) ≤ Real.pi / 2)⟩
      ⟨abs_nonneg z, abs_le.mpr hz⟩ (abs_nonneg z)
    dsimp only at h1
    rw [Real.cos_zero, show (0 : ℝ) ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one] at h1
    simpa [Real.cos_abs, sq_abs] using h1
  exact ⟨hpos, hle⟩

/-- Secant line majorizes `x ↦ 1 / x ^ 2` directly by elementary factorization. -/
private lemma inv_sq_secant_le' {p q x : ℝ} (hp : 0 < p) (hpq : p < q)
    (hpx : p ≤ x) (hxq : x ≤ q) :
    (1 / x ^ 2 : ℝ) ≤ 1 / p ^ 2 + ((1 / q ^ 2 - 1 / p ^ 2) / (q - p)) * (x - p) := by
  have hq : 0 < q := hp.trans hpq
  have hx : 0 < x := lt_of_lt_of_le hp hpx
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hdif : 1 / p ^ 2 + ((1 / q ^ 2 - 1 / p ^ 2) / (q - p)) * (x - p) - 1 / x ^ 2 =
      ((x - p) * (q - x) * (p * q + p * x + q * x)) / (p ^ 2 * q ^ 2 * x ^ 2) := by
    have hp_ne : p ≠ 0 := hp.ne'; have hq_ne : q ≠ 0 := hq.ne'
    have hx_ne : x ≠ 0 := hx.ne'; have hqp_ne : q - p ≠ 0 := hqp.ne'
    field_simp [hp_ne, hq_ne, hx_ne, hqp_ne]; ring
  rw [← sub_nonneg, hdif]
  have h1 : 0 ≤ x - p := sub_nonneg.mpr hpx
  have h2 : 0 ≤ q - x := sub_nonneg.mpr hxq
  have h3 : 0 ≤ p * q + p * x + q * x := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (by positivity)

/-- Secant line majorizes `x ↦ 1 / x ^ 3` directly by elementary factorization! -/
private lemma inv_cube_secant_le {p q x : ℝ} (hp : 0 < p) (hpq : p < q)
    (hpx : p ≤ x) (hxq : x ≤ q) :
    (1 / x ^ 3 : ℝ) ≤ 1 / p ^ 3 + ((1 / q ^ 3 - 1 / p ^ 3) / (q - p)) * (x - p) := by
  have hq : 0 < q := hp.trans hpq
  have hx : 0 < x := lt_of_lt_of_le hp hpx
  have hqp : 0 < q - p := sub_pos.mpr hpq
  -- `(1/p³)(q-x) + (1/q³)(x-p) - (1/x³)(q-p)` multiplied by `p³ q³ x³`:
  -- Use `(q³-x³)/(q-x)` vs `(x³-p³)/(x-p)`: actually direct check:
  -- `(q - p)/x³ ≤ (q - x)/p³ + (x - p)/q³` iff
  -- `(q - x)(x³ - p³)/(p³ x³) ≥ (x - p)(q³ - x³)/(q³ x³)` wait!
  -- Actually `q³ x³ (q-x)(x³-p³) - p³ x³ (x-p)(q³-x³)` has factor `x³(q-x)(x-p)`:
  -- divide by `x³(q-x)(x-p) ≥ 0`: `q³(x²+xp+p²) - p³(q²+qx+x²) ≥ 0` since `q > p`? Wait check!
  -- Wait at `p=1, q=2, x=1.5`: `8(2.25+1.5+1) = 38`, `1(4+3+2.25) = 9.25` ≥ 0!
  -- Rewrite: `q³(x²+xp+p²) - p³(q²+qx+x²) = (q-p)(...)`!
  have hpoly : q ^ 3 * (x ^ 2 + x * p + p ^ 2) - p ^ 3 * (q ^ 2 + q * x + x ^ 2) =
      x ^ 2 * (q ^ 3 - p ^ 3) + p * q * (q ^ 2 * x - p ^ 2 * x) + p ^ 2 * q ^ 2 * (q - p) := by ring
  have hmain : 0 ≤ q ^ 3 * (x ^ 2 + x * p + p ^ 2) - p ^ 3 * (q ^ 2 + q * x + x ^ 2) := by
    rw [hpoly]
    have h1 : 0 ≤ q ^ 3 - p ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hp.le hpq.le 3)
    have h2 : 0 ≤ q ^ 2 * x - p ^ 2 * x := by
      have : p ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hp.le hpq.le 2
      nlinarith
    have h3 : 0 ≤ q - p := hqp.le
    positivity
  have hrew : (1 / p ^ 3 + ((1 / q ^ 3 - 1 / p ^ 3) / (q - p)) * (x - p) - 1 / x ^ 3) *
      (p ^ 3 * q ^ 3 * x ^ 3 * (q - p)) =
      (q - x) * (x - p) * (q ^ 3 * (x ^ 2 + x * p + p ^ 2) - p ^ 3 * (q ^ 2 + q * x + x ^ 2)) := by
    field_simp [hp.ne', hq.ne', hx.ne', hqp.ne']; ring
  rw [← sub_nonneg]
  have hden : 0 < p ^ 3 * q ^ 3 * x ^ 3 * (q - p) := by positivity
  rw [← mul_nonneg_iff_left_nonneg_of_pos hden, hrew]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hxq) (sub_nonneg.mpr hpx)) hmain

/-- Gaussian integral identity `∫_{Ioc za zb} exp(-(z - z₀)² / (2 v²)) dz`. -/
private lemma integral_Ioc_gauss_shifted {v z0 za zb : ℝ} (hv : 0 < v) (hab : za ≤ zb) :
    ∫ z in Ioc za zb, Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) =
      Real.sqrt (Real.pi / 2) * v *
        (erfReal ((zb - z0) / (Real.sqrt 2 * v)) - erfReal ((za - z0) / (Real.sqrt 2 * v))) := by
  have hs2v : 0 < Real.sqrt 2 * v := by positivity
  rw [← intervalIntegral.integral_of_le hab]
  have hd : ∀ z : ℝ, HasDerivAt
      (fun x : ℝ => Real.sqrt (Real.pi / 2) * v * erfReal ((x - z0) / (Real.sqrt 2 * v)))
      (Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) z := by
    intro z
    have harg : HasDerivAt (fun x : ℝ => (x - z0) / (Real.sqrt 2 * v)) (1 / (Real.sqrt 2 * v)) z := by
      simpa using ((hasDerivAt_id z).sub_const z0).div_const (Real.sqrt 2 * v)
    have herf := (hasDerivAt_erfReal _).comp z harg
    refine (herf.const_mul (Real.sqrt (Real.pi / 2) * v)).congr_deriv ?_
    have hexp : -(((z - z0) / (Real.sqrt 2 * v)) ^ 2) = -((z - z0) ^ 2) / (2 * v ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hexp]
    have hfac : Real.sqrt (Real.pi / 2) * v * (2 / Real.sqrt Real.pi * (1 / (Real.sqrt 2 * v))) = 1 := by
      rw [Real.sqrt_div Real.pi_pos.le]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsp, hs2, hv.ne']
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt (Real.pi / 2) * v *
          (2 / Real.sqrt Real.pi * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) * (1 / (Real.sqrt 2 * v)))
        = (Real.sqrt (Real.pi / 2) * v * (2 / Real.sqrt Real.pi * (1 / (Real.sqrt 2 * v)))) *
            Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := by ring
      _ = Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := by rw [hfac, one_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (Continuous.intervalIntegrable (by fun_prop) za zb)
  rw [hftc]; ring

/-- First moment Gaussian integral identity `∫_{Ioc za zb} (z - z₀) exp(-(z - z₀)² / (2 v²)) dz`. -/
private lemma integral_Ioc_lin_gauss_shifted {v z0 za zb : ℝ} (hv : 0 < v) (hab : za ≤ zb) :
    ∫ z in Ioc za zb, (z - z0) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) =
      v ^ 2 * (Real.exp (-((za - z0) ^ 2) / (2 * v ^ 2)) -
        Real.exp (-((zb - z0) ^ 2) / (2 * v ^ 2))) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hd : ∀ z : ℝ, HasDerivAt
      (fun x : ℝ => -(v ^ 2) * Real.exp (-((x - z0) ^ 2) / (2 * v ^ 2)))
      ((z - z0) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) z := by
    intro z
    have harg : HasDerivAt (fun x : ℝ => -((x - z0) ^ 2) / (2 * v ^ 2))
        (-(z - z0) / v ^ 2) z := by
      have hsq := ((hasDerivAt_id z).sub_const z0).pow 2
      have h1 := (hsq.neg.div_const (2 * v ^ 2))
      exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [hv.ne']; ring)
    have hexp := (Real.hasDerivAt_exp _).comp z harg
    refine (hexp.const_mul (-(v ^ 2))).congr_deriv ?_
    field_simp [hv.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (Continuous.intervalIntegrable (by fun_prop) za zb)
  rw [hftc]; ring

/-- Completing the square for the cosine lobe exponent. -/
private lemma lobe_complete_sq (s u kPi z : ℝ) (hu : u ≠ 0) :
    -(s ^ 2 * (kPi + z) ^ 2) / (2 * u ^ 2) + -(z ^ 2) / (2 * u ^ 2) =
      -(s ^ 2 * kPi ^ 2) / (2 * (1 + s ^ 2) * u ^ 2) +
        -((z - (-(s ^ 2 * kPi) / (1 + s ^ 2))) ^ 2) / (2 * (u ^ 2 / (1 + s ^ 2))) := by
  have hsig : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hu, hsig]; ring

/-- On `[za, zb] ⊆ [-π/2, π/2]`, `|cos (kπ + z)| = cos z`. -/
private lemma abs_cos_kPi_add {k : ℕ} {z : ℝ}
    (hz : z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.cos (↑k * Real.pi + z)| = Real.cos z := by
  have h := abs_cos_add_int_mul_pi z (k : ℤ)
  rw [show z + (k : ℤ) * Real.pi = ↑k * Real.pi + z by push_cast; ring] at h
  rw [h, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hz)]

/-- Gaussian-attenuation `lobeCorrFactor` upper bound. -/
private lemma BUb_lobeCorrFactor {zaB zbB invU2B : B} {za zb u z : ℝ}
    (hu : 0 < u) (hza : Bmem zaB za) (hzb : Bmem zbB zb) (hinv : Bmem invU2B (1 / u ^ 2))
    (hlo : -(Real.pi / 2) ≤ za) (hhi : zb ≤ Real.pi / 2) (hz : z ∈ Icc za zb) :
    BUb (lobeCorrFactor zaB zbB invU2B) ((Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)) := by
  have hz_mem : z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hlo.trans hz.1, hz.2.trans hhi⟩
  have hφ := cos_mul_exp_sq_mem_Icc hz_mem
  have hle1 : (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤ 1 :=
    Real.rpow_le_one hφ.1 hφ.2 (by positivity)
  have h1B : BUb B.one ((Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)) :=
    BUb_mono hle1 (BUb_of_Bmem Bmem_one)
  unfold lobeCorrFactor
  cases hposA : B.pos zaB
  · dsimp only [bsel]
    cases hnegB : B.negPred zbB
    · dsimp only [bsel]; exact h1B
    · dsimp only [bsel]; refine BUb_bestUb ?_ h1B
      have hzb_neg : zb < 0 := B.negPred_sound hnegB hzb
      have hzm_mem : -zb ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith [hlo, hz.1, hz.2]⟩
      have hnz_mem : -z ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hz.2], by linarith [hz_mem.1]⟩
      have hbase_le : Real.cos z * Real.exp (z ^ 2 / 2) ≤
          Real.cos (-zb) * Real.exp ((-zb) ^ 2 / 2) := by
        have h := cos_mul_exp_sq_antitone hzm_mem hnz_mem (by linarith [hz.2])
        simpa [Real.cos_neg, neg_sq] using h
      have hpow_le : (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤
          (Real.cos (-zb) * Real.exp ((-zb) ^ 2 / 2)) ^ (1 / u ^ 2) :=
        Real.rpow_le_rpow hφ.1 hbase_le (by positivity)
      let zmB := B.neg zbB
      let baseB := B.mul (B.cos zmB) (B.exp (B.scalePow2 (B.sq zmB) (-1)))
      cases hcond : band (B.pos baseB) (B.le (B.cos zmB) B.one)
      · dsimp only [bsel]; exact BUb_badB _
      · dsimp only [bsel]
        have hzmB : Bmem zmB (-zb) := Bmem_neg hzb
        have hbaseB : Bmem baseB (Real.cos (-zb) * Real.exp ((-zb) ^ 2 / 2)) :=
          Bmem_mul (Bmem_cos hzmB) (Bmem_exp (Bmem_half (Bmem_sq hzmB)))
        exact BUb_mono hpow_le (BUb_of_Bmem (Bmem_rpow hbaseB hinv))
  · dsimp only [bsel]
    refine BUb_bestUb ?_ h1B
    have hza_pos : 0 < za := B.pos_sound hposA hza
    have hza_mem : za ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hza_pos.le, hz.1.trans (hz.2.trans hhi)⟩
    have hz_mem0 : z ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hza_pos.le.trans hz.1, hz.2.trans hhi⟩
    have hbase_le : Real.cos z * Real.exp (z ^ 2 / 2) ≤ Real.cos za * Real.exp (za ^ 2 / 2) :=
      cos_mul_exp_sq_antitone hza_mem hz_mem0 hz.1
    have hpow_le : (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤
        (Real.cos za * Real.exp (za ^ 2 / 2)) ^ (1 / u ^ 2) :=
      Real.rpow_le_rpow hφ.1 hbase_le (by positivity)
    let baseB := B.mul (B.cos zaB) (B.exp (B.scalePow2 (B.sq zaB) (-1)))
    cases hcond : band (B.pos baseB) (B.le (B.cos zaB) B.one)
    · dsimp only [bsel]; exact BUb_badB _
    · dsimp only [bsel]
      have hbaseB : Bmem baseB (Real.cos za * Real.exp (za ^ 2 / 2)) :=
        Bmem_mul (Bmem_cos hza) (Bmem_exp (Bmem_half (Bmem_sq hza)))
      exact BUb_mono hpow_le (BUb_of_Bmem (Bmem_rpow hbaseB hinv))

/-- `cosSecantPanel` soundness for both `isCubic = false` (`1/τ²` weighted by `u⁻¹`) and
`isCubic = true` (`1/τ³`). -/
private lemma BUb_cosSecantPanel (isCubic : Bool)
    {k : ℕ} (hk : 1 ≤ k) {u s za zb : ℝ} (hu : 0 < u) (hs : 0 < s)
    (hlo : -(Real.pi / 2) ≤ za) (hhi : zb ≤ Real.pi / 2) (hab : za < zb)
    {kPiB z0B invS2vB inv2v2B g0ScaleB g1ScaleB invU2B zaB zbB : B}
    (hkPi : Bmem kPiB (↑k * Real.pi))
    (hz0 : Bmem z0B (-(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2)))
    (hinvS2v : Bmem invS2vB (1 / (Real.sqrt 2 * (u / Real.sqrt (1 + s ^ 2)))))
    (hinv2v2 : Bmem inv2v2B (1 / (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)))
    (hg0 : Bmem g0ScaleB (if isCubic then (u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (Real.pi / 2)
      else Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s ^ 2)))
    (hg1 : Bmem g1ScaleB (if isCubic then (u / Real.sqrt (1 + s ^ 2)) ^ 2
      else (u / Real.sqrt (1 + s ^ 2)) / Real.sqrt (1 + s ^ 2)))
    (hinvU2 : Bmem invU2B (1 / u ^ 2))
    (hza : Bmem zaB za) (hzb : Bmem zbB zb) :
    let sig2 := 1 + s ^ 2
    let z0 := -(s ^ 2 * (↑k * Real.pi)) / sig2
    let v := u / Real.sqrt sig2
    let scale := if isCubic then (1 : ℝ) else u⁻¹
    let p : ℕ := if isCubic then 3 else 2
    BUb (cosSecantPanel isCubic kPiB z0B invS2vB inv2v2B g0ScaleB g1ScaleB invU2B zaB zbB)
      (scale * ∫ z in Ioc za zb, (1 / (↑k * Real.pi + z) ^ p) *
        Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
        (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)) := by
  intro sig2 z0 v scale p
  have hsig_pos : 0 < Real.sqrt sig2 := Real.sqrt_pos.mpr (by positivity)
  have hv : 0 < v := div_pos hu hsig_pos
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpa_pos : 0 < ↑k * Real.pi + za := by nlinarith [Real.pi_pos, hk_ge, hlo]
  have hpb_pos : 0 < ↑k * Real.pi + zb := by linarith
  have hpa_lt : ↑k * Real.pi + za < ↑k * Real.pi + zb := by linarith
  set pa := ↑k * Real.pi + za
  set pb := ↑k * Real.pi + zb
  set fa : ℝ := if isCubic then 1 / pa ^ 3 else 1 / pa ^ 2
  set fb : ℝ := if isCubic then 1 / pb ^ 3 else 1 / pb ^ 2
  set slope : ℝ := (fb - fa) / (zb - za)
  set dza := za - z0
  set dzb := zb - z0
  -- Ball memberships for `g0, g1, fa, fb, slope, linInt`:
  have hdzaB : Bmem (B.sub zaB z0B) dza := Bmem_sub hza hz0
  have hdzbB : Bmem (B.sub zbB z0B) dzb := Bmem_sub hzb hz0
  have heaB : Bmem (B.erf (B.mul (B.sub zaB z0B) invS2vB))
      (erfReal (dza / (Real.sqrt 2 * v))) := by
    have h := Bmem_mul hdzaB hinvS2v
    rw [show dza * (1 / (Real.sqrt 2 * v)) = dza / (Real.sqrt 2 * v) by ring] at h
    exact Bmem_erf h
  have hebB : Bmem (B.erf (B.mul (B.sub zbB z0B) invS2vB))
      (erfReal (dzb / (Real.sqrt 2 * v))) := by
    have h := Bmem_mul hdzbB hinvS2v
    rw [show dzb * (1 / (Real.sqrt 2 * v)) = dzb / (Real.sqrt 2 * v) by ring] at h
    exact Bmem_erf h
  have hgaB : Bmem (B.exp (B.neg (B.mul (B.sq (B.sub zaB z0B)) inv2v2B)))
      (Real.exp (-(dza ^ 2) / (2 * v ^ 2))) := by
    have h := Bmem_neg (Bmem_mul (Bmem_sq hdzaB) hinv2v2)
    rw [show -(dza ^ 2 * (1 / (2 * v ^ 2))) = -(dza ^ 2) / (2 * v ^ 2) by ring] at h
    exact Bmem_exp h
  have hgbB : Bmem (B.exp (B.neg (B.mul (B.sq (B.sub zbB z0B)) inv2v2B)))
      (Real.exp (-(dzb ^ 2) / (2 * v ^ 2))) := by
    have h := Bmem_neg (Bmem_mul (Bmem_sq hdzbB) hinv2v2)
    rw [show -(dzb ^ 2 * (1 / (2 * v ^ 2))) = -(dzb ^ 2) / (2 * v ^ 2) by ring] at h
    exact Bmem_exp h
  have hpaB : Bmem (B.add kPiB zaB) pa := Bmem_add hkPi hza
  have hpbB : Bmem (B.add kPiB zbB) pb := Bmem_add hkPi hzb
  have hfaB : Bmem (bsel isCubic (B.inv (B.powNat (B.add kPiB zaB) 3))
      (B.inv (B.sq (B.add kPiB zaB)))) fa := by
    cases isCubic <;> simp only [bsel, fa, ↓reduceIte, Bool.false_eq_true]
    · simpa [one_div] using Bmem_inv (Bmem_sq hpaB)
    · simpa [one_div] using Bmem_inv (Bmem_powNat hpaB 3)
  have hfbB : Bmem (bsel isCubic (B.inv (B.powNat (B.add kPiB zbB) 3))
      (B.inv (B.sq (B.add kPiB zbB)))) fb := by
    cases isCubic <;> simp only [bsel, fb, ↓reduceIte, Bool.false_eq_true]
    · simpa [one_div] using Bmem_inv (Bmem_sq hpbB)
    · simpa [one_div] using Bmem_inv (Bmem_powNat hpbB 3)
  set g0r := (if isCubic then v * Real.sqrt (Real.pi / 2) else Real.sqrt (Real.pi / 2) / Real.sqrt sig2) *
    (erfReal (dzb / (Real.sqrt 2 * v)) - erfReal (dza / (Real.sqrt 2 * v)))
  set g1r := (if isCubic then v ^ 2 else v / Real.sqrt sig2) *
    (Real.exp (-(dza ^ 2) / (2 * v ^ 2)) - Real.exp (-(dzb ^ 2) / (2 * v ^ 2)))
  have hg0eq : g0r = scale * ∫ z in Ioc za zb, Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := by
    rw [integral_Ioc_gauss_shifted hv hab.le]
    cases isCubic <;> simp only [g0r, scale, ↓reduceIte, Bool.false_eq_true]
    · dsimp only [v]; field_simp [hu.ne', hsig_pos.ne']; ring
    · ring
  have hg1eq : g1r = scale * ∫ z in Ioc za zb, (z - z0) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := by
    rw [integral_Ioc_lin_gauss_shifted hv hab.le]
    cases isCubic <;> simp only [g1r, scale, ↓reduceIte, Bool.false_eq_true]
    · dsimp only [v]; field_simp [hu.ne', hsig_pos.ne']; ring
    · ring
  -- Integral bound over `Ioc za zb`:
  have hlin_val : (fa - slope * dza) * g0r + slope * g1r =
      scale * ∫ z in Ioc za zb, (fa + slope * (z - za)) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := by
    rw [hg0eq, hg1eq]
    have hi0 : IntegrableOn (fun z : ℝ => (fa - slope * dza) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)))
        (Ioc za zb) volume :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi1 : IntegrableOn (fun z : ℝ => slope * ((z - z0) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))))
        (Ioc za zb) volume :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsplit : ∫ z in Ioc za zb, (fa + slope * (z - za)) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) =
        (fa - slope * dza) * (∫ z in Ioc za zb, Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) +
          slope * (∫ z in Ioc za zb, (z - z0) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) := by
      have hrew : (fun z : ℝ => (fa + slope * (z - za)) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) =
          fun z => (fa - slope * dza) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) +
            slope * ((z - z0) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) := by
        funext z; dsimp only [dza]; ring
      rw [hrew, integral_add hi0 hi1, integral_const_mul, integral_const_mul]
    rw [hsplit]; ring
  set linVal := max ((fa - slope * dza) * g0r + slope * g1r) 0
  have hlinB : Bmem (posPartB (B.add
      (B.mul (B.sub (bsel isCubic (B.inv (B.powNat (B.add kPiB zaB) 3)) (B.inv (B.sq (B.add kPiB zaB))))
        (B.mul (B.div (B.sub (bsel isCubic (B.inv (B.powNat (B.add kPiB zbB) 3)) (B.inv (B.sq (B.add kPiB zbB))))
          (bsel isCubic (B.inv (B.powNat (B.add kPiB zaB) 3)) (B.inv (B.sq (B.add kPiB zaB)))))
          (B.sub zbB zaB)) (B.sub zaB z0B)))
        (B.mul g0ScaleB (B.sub (B.erf (B.mul (B.sub zbB z0B) invS2vB)) (B.erf (B.mul (B.sub zaB z0B) invS2vB)))))
      (B.mul (B.div (B.sub (bsel isCubic (B.inv (B.powNat (B.add kPiB zbB) 3)) (B.inv (B.sq (B.add kPiB zbB))))
        (bsel isCubic (B.inv (B.powNat (B.add kPiB zaB) 3)) (B.inv (B.sq (B.add kPiB zaB)))))
        (B.sub zbB zaB))
        (B.mul g1ScaleB (B.sub (B.exp (B.neg (B.mul (B.sq (B.sub zaB z0B)) inv2v2B)))
          (B.exp (B.neg (B.mul (B.sq (B.sub zbB z0B)) inv2v2B)))))))) linVal :=
    Bmem_posPartB (Bmem_add
      (Bmem_mul (Bmem_sub hfaB (Bmem_mul (Bmem_div (Bmem_sub hfbB hfaB) (Bmem_sub hzb hza)) hdzaB))
        (Bmem_mul hg0 (Bmem_sub hebB heaB)))
      (Bmem_mul (Bmem_div (Bmem_sub hfbB hfaB) (Bmem_sub hzb hza))
        (Bmem_mul hg1 (Bmem_sub hgaB hgbB))))
  -- Now finish via `BUb` multiplication with `corr = lobeCorrFactor zaB zbB invU2B`!
  unfold cosSecantPanel
  simp only [B.withStrict_eq]
  refine BUb_upperBall (fun hok => ?_)
  obtain ⟨hlin_ok, hcorr_ok⟩ := B_mul_ok_parts hok
  set corrB := lobeCorrFactor zaB zbB invU2B
  have hcorr_ge : ∀ z ∈ Icc za zb,
      (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤ corrB.ubOf :=
    fun z hz => BUb_lobeCorrFactor hu hza hzb hinvU2 hlo hhi hz hcorr_ok
  have hcorr_nn : 0 ≤ corrB.ubOf := by
    have hφa := cos_mul_exp_sq_mem_Icc ⟨hlo, hab.le.trans hhi⟩
    exact (Real.rpow_nonneg hφa.1 _).trans (hcorr_ge za ⟨le_rfl, hab.le⟩)
  have hlin_nn : 0 ≤ linVal := le_max_right _ _
  have hscale_nn : 0 ≤ scale := by cases isCubic <;> first | exact zero_le_one | exact inv_nonneg.mpr hu.le
  have hsec_le : ∀ z ∈ Ioc za zb,
      (1 / (↑k * Real.pi + z) ^ p) ≤ fa + slope * (z - za) := by
    intro z hz
    have heq_sub : ↑k * Real.pi + z - pa = z - za := by ring
    have heq_pq : pb - pa = zb - za := by ring
    cases isCubic <;> simp only [p, fa, fb, slope, ↓reduceIte, Bool.false_eq_true]
    · have h := inv_sq_secant_le' (x := ↑k * Real.pi + z) hpa_pos hpa_lt
        (by dsimp only [pa]; linarith [hz.1]) (by dsimp only [pb]; linarith [hz.2])
      rwa [heq_sub, heq_pq] at h
    · have h := inv_cube_secant_le (x := ↑k * Real.pi + z) hpa_pos hpa_lt
        (by dsimp only [pa]; linarith [hz.1]) (by dsimp only [pb]; linarith [hz.2])
      rwa [heq_sub, heq_pq] at h
  have hintL : IntegrableOn (fun z : ℝ => (1 / (↑k * Real.pi + z) ^ p) *
      Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
      (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)) (Ioc za zb) volume := by
    have hc1 : ContinuousOn (fun z : ℝ => (1 / (↑k * Real.pi + z) ^ p)) (Icc za zb) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun z hz =>
        (pow_pos (by linarith [hz.1, hpa_pos]) p).ne'
    have hc2 : ContinuousOn (fun z : ℝ => Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) (Icc za zb) :=
      (by fun_prop : Continuous _).continuousOn
    have hc3 : ContinuousOn (fun z : ℝ => (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)) (Icc za zb) :=
      (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)).continuousOn
    exact ((hc1.mul hc2).mul hc3).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hintR : IntegrableOn (fun z : ℝ =>
      corrB.ubOf * ((fa + slope * (z - za)) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))))
      (Ioc za zb) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_le : ∫ z in Ioc za zb, (1 / (↑k * Real.pi + z) ^ p) *
        Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
        (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤
      corrB.ubOf * ∫ z in Ioc za zb, (fa + slope * (z - za)) *
        Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hintL hintR measurableSet_Ioc fun z hz => ?_
    have hz_icc : z ∈ Icc za zb := ⟨hz.1.le, hz.2⟩
    have hpos_f : 0 ≤ (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) :=
      mul_nonneg (div_nonneg zero_le_one (pow_nonneg (by linarith [hz.1, hpa_pos]) p))
        (Real.exp_pos _).le
    calc (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
          (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)
        ≤ (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) * corrB.ubOf :=
          mul_le_mul_of_nonneg_left (hcorr_ge z hz_icc) hpos_f
      _ = corrB.ubOf * ((1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) := by ring
      _ ≤ corrB.ubOf * ((fa + slope * (z - za)) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsec_le z hz) (Real.exp_pos _).le)
            hcorr_nn
  have hsc_le : scale * ∫ z in Ioc za zb, (1 / (↑k * Real.pi + z) ^ p) *
        Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
        (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤
      linVal * corrB.ubOf := by
    calc _ ≤ scale * (corrB.ubOf * ∫ z in Ioc za zb, (fa + slope * (z - za)) *
              Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) :=
            mul_le_mul_of_nonneg_left hint_le hscale_nn
      _ = ((fa - slope * dza) * g0r + slope * g1r) * corrB.ubOf := by
            rw [hlin_val]; ring
      _ ≤ linVal * corrB.ubOf := mul_le_mul_of_nonneg_right (le_max_left _ _) hcorr_nn
  have hmulB := ((Bin_iff_Icc _ (linVal * corrB.ubOf)).mp
    (Bmem_mul hlinB (Bmem_ubOf corrB) hok)).2
  exact hsc_le.trans hmulB

/-- Inductively verifies `buildInteriorKnots` stays strictly increasing inside `(prev, π/2)`. -/
private lemma buildInteriorKnots_chain (z0 v : B) (mults : List QPair) (prev : B)
    {p : ℝ} (hp : Bmem prev p) (hp_lo : -(Real.pi / 2) ≤ p) (hp_hi : p < Real.pi / 2) :
    ∀ k ∈ buildInteriorKnots z0 v mults prev,
      -(Real.pi / 2) < k.ubOf ∧ k.ubOf < Real.pi / 2 ∧ k.lbOf = k.ubOf ∧ Bmem k k.ubOf := by
  induction mults generalizing prev p with
  | nil => simp [buildInteriorKnots]
  | cons m rest ih =>
    intro k hk
    unfold buildInteriorKnots at hk
    set zp := (B.add z0 (B.mul (qToB m) v)).upperBall
    cases hc : band (band (B.lt (B.neg B.halfPiBall) zp) (B.lt zp B.halfPiBall)) (B.lt prev zp)
    · simp only [zp, hc, bsel_false] at hk
      exact ih prev hp hp_lo hp_hi k hk
    · simp only [zp, hc, bsel_true] at hk
      obtain ⟨h1, hlt_prev⟩ := band_eq_true_iff.mp hc
      obtain ⟨hlt_lo, hlt_hi⟩ := band_eq_true_iff.mp h1
      have hzp_eq : zp.lbOf = zp.ubOf := by
        rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
      have hzp_mem : Bmem zp zp.ubOf := Bmem_ubOf zp
      have hzp_lo : -(Real.pi / 2) < zp.ubOf :=
        B.lt_sound hlt_lo (Bmem_neg Bmem_halfPiBall) hzp_mem
      have hzp_hi : zp.ubOf < Real.pi / 2 :=
        B.lt_sound hlt_hi hzp_mem Bmem_halfPiBall
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact ⟨hzp_lo, hzp_hi, hzp_eq, hzp_mem⟩
      · exact ih zp hzp_mem hzp_lo.le hzp_hi k hmem

/-- `sumLobePanels` bounds the shifted lobe integral over `Ioc za (π/2)` for any strictly increasing
chain of exact knots inside `(za, π/2)`. -/
private lemma BUb_sumLobePanels (isCubic : Bool)
    {k : ℕ} (hk : 1 ≤ k) {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    {kPiB z0B invS2vB inv2v2B g0ScaleB g1ScaleB invU2B : B}
    (hkPi : Bmem kPiB (↑k * Real.pi))
    (hz0 : Bmem z0B (-(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2)))
    (hinvS2v : Bmem invS2vB (1 / (Real.sqrt 2 * (u / Real.sqrt (1 + s ^ 2)))))
    (hinv2v2 : Bmem inv2v2B (1 / (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)))
    (hg0 : Bmem g0ScaleB (if isCubic then (u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (Real.pi / 2)
      else Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s ^ 2)))
    (hg1 : Bmem g1ScaleB (if isCubic then (u / Real.sqrt (1 + s ^ 2)) ^ 2
      else (u / Real.sqrt (1 + s ^ 2)) / Real.sqrt (1 + s ^ 2)))
    (hinvU2 : Bmem invU2B (1 / u ^ 2))
    (knots : List B) :
    ∀ {zaB acc : B} {za accR : ℝ},
      Bmem zaB za → -(Real.pi / 2) ≤ za → za < Real.pi / 2 →
      List.IsChain (fun a b : B => B.lt a b = true) (zaB :: knots) →
      (∀ zb ∈ knots, -(Real.pi / 2) ≤ zb.ubOf ∧ zb.ubOf < Real.pi / 2 ∧ Bmem zb zb.ubOf) →
      BUb acc accR →
      let sig2 := 1 + s ^ 2
      let z0 := -(s ^ 2 * (↑k * Real.pi)) / sig2
      let v := u / Real.sqrt sig2
      let scale := if isCubic then (1 : ℝ) else u⁻¹
      let p : ℕ := if isCubic then 3 else 2
      BUb (sumLobePanels isCubic kPiB z0B invS2vB inv2v2B g0ScaleB g1ScaleB invU2B zaB knots acc)
        (accR + scale * ∫ z in Ioc za (Real.pi / 2), (1 / (↑k * Real.pi + z) ^ p) *
          Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
          (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)) := by
  induction knots with
  | nil =>
    intro zaB acc za accR hza hlo hhi _ _ hacc
    unfold sumLobePanels
    exact BUb_add hacc (BUb_cosSecantPanel isCubic hk hu hs hlo le_rfl hhi hkPi hz0 hinvS2v
      hinv2v2 hg0 hg1 hinvU2 hza Bmem_halfPiBall)
  | cons zb rest ih =>
    intro zaB acc za accR hza hlo hhi hchain hknots hacc
    unfold sumLobePanels
    cases hchain with
    | cons_cons hlt_ab hchain' =>
    have hzb_info := hknots zb (by simp)
    have hza_lt_zb : za < zb.ubOf := B.lt_sound hlt_ab hza hzb_info.2.2
    have hterm := BUb_cosSecantPanel isCubic hk hu hs hlo hzb_info.2.1.le hza_lt_zb
      hkPi hz0 hinvS2v hinv2v2 hg0 hg1 hinvU2 hza hzb_info.2.2
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    let f : ℝ → ℝ := fun z =>
      (1 / (↑k * Real.pi + z) ^ (if isCubic then (3 : ℕ) else 2)) *
        Real.exp (-((z - (-(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2))) ^ 2) /
          (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)) *
        (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)
    have hcont : ContinuousOn f (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
      have hc1 : ContinuousOn (fun z : ℝ => (1 / (↑k * Real.pi + z) ^ (if isCubic then (3 : ℕ) else 2)))
          (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
        ContinuousOn.div continuousOn_const (by fun_prop) fun z hz =>
          (pow_pos (by nlinarith [hz.1, Real.pi_pos, hk_ge]) _).ne'
      have hc2 : ContinuousOn (fun z : ℝ => Real.exp (-((z - (-(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2))) ^ 2) /
          (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2))) (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
        (by fun_prop : Continuous _).continuousOn
      have hc3 : ContinuousOn (fun z : ℝ => (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2))
          (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
        (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)).continuousOn
      exact (hc1.mul hc2).mul hc3
    have hint1 : IntegrableOn f (Ioc za zb.ubOf) volume :=
      hcont.integrableOn_Icc.mono_set (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hlo hzb_info.2.1.le))
    have hint2 : IntegrableOn f (Ioc zb.ubOf (Real.pi / 2)) volume :=
      hcont.integrableOn_Icc.mono_set (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hzb_info.1 le_rfl))
    have hsplit : ∫ z in Ioc za (Real.pi / 2), f z =
        (∫ z in Ioc za zb.ubOf, f z) + ∫ z in Ioc zb.ubOf (Real.pi / 2), f z := by
      rw [← Ioc_union_Ioc_eq_Ioc hza_lt_zb.le hzb_info.2.1.le]
      exact setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1])
        measurableSet_Ioc hint1 hint2
    have hrec := ih hzb_info.2.2 hzb_info.1 hzb_info.2.1 hchain'
      (fun w hw => hknots w (List.mem_cons_of_mem _ hw)) (BUb_add hacc hterm)
    refine BUb_mono (le_of_eq ?_) hrec
    rw [hsplit]; ring

private lemma buildInteriorKnots_chain' (z0 v : B) (mults : List QPair) (prev : B) :
    List.IsChain (fun a b : B => B.lt a b = true) (prev :: buildInteriorKnots z0 v mults prev) := by
  induction mults generalizing prev with
  | nil => exact List.IsChain.singleton prev
  | cons m rest ih =>
    unfold buildInteriorKnots
    set zp := (B.add z0 (B.mul (qToB m) v)).upperBall
    cases hc : band (band (B.lt (B.neg B.halfPiBall) zp) (B.lt zp B.halfPiBall)) (B.lt prev zp)
    · simp only [zp, hc, bsel_false]; exact ih prev
    · simp only [zp, hc, bsel_true]
      exact List.IsChain.cons_cons (band_eq_true_iff.mp hc).2 (ih zp)

/-- Single lobe integral rewritten via `z = τ - k π`. -/
private lemma lobe_integral_eq {k : ℕ} (_hk : 1 ≤ k) {u s : ℝ} (hu : 0 < u) (p : ℕ) :
    let sig2 := 1 + s ^ 2
    let z0 := -(s ^ 2 * (↑k * Real.pi)) / sig2
    let v := u / Real.sqrt sig2
    ∫ τ in Ioc ((↑k : ℝ) * Real.pi - Real.pi / 2) ((↑k : ℝ) * Real.pi + Real.pi / 2),
      (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) =
    Real.exp (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * sig2 * u ^ 2)) *
      ∫ z in Ioc (-(Real.pi / 2)) (Real.pi / 2),
        (1 / (↑k * Real.pi + z) ^ p) *
          Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
          (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) := by
  intro sig2 z0 v
  have hshift : ∫ z in Ioc (-(Real.pi / 2)) (Real.pi / 2),
      (fun τ : ℝ => (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
        (z + ↑k * Real.pi) =
      ∫ τ in Ioc (-(Real.pi / 2) + ↑k * Real.pi) (Real.pi / 2 + ↑k * Real.pi),
        (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) := by
    have hle1 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hle2 : -(Real.pi / 2) + ↑k * Real.pi ≤ Real.pi / 2 + ↑k * Real.pi := by linarith
    rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
    exact intervalIntegral.integral_comp_add_right
      (fun τ : ℝ => (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
      (↑k * Real.pi)
  have hlo : -(Real.pi / 2) + ↑k * Real.pi = ↑k * Real.pi - Real.pi / 2 := by ring
  have hhi : Real.pi / 2 + ↑k * Real.pi = ↑k * Real.pi + Real.pi / 2 := by ring
  rw [← hlo, ← hhi, ← hshift, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  have hz_icc : z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hz.1.le, hz.2⟩
  have hcos_nn : 0 ≤ Real.cos z := Real.cos_nonneg_of_mem_Icc hz_icc
  have hpow : |Real.cos (z + ↑k * Real.pi)| ^ (1 / u ^ 2) =
      (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) * Real.exp (-(z ^ 2) / (2 * u ^ 2)) := by
    rw [show z + ↑k * Real.pi = ↑k * Real.pi + z by ring, abs_cos_kPi_add hz_icc]
    rw [Real.mul_rpow hcos_nn (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    have hzero : z ^ 2 / 2 * (1 / u ^ 2) + -(z ^ 2) / (2 * u ^ 2) = 0 := by
      field_simp [hu.ne']; ring
    rw [hzero, Real.exp_zero, mul_one]
  have hv2 : v ^ 2 = u ^ 2 / sig2 := by
    dsimp only [v]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ sig2)]
  have hexp_eq := lobe_complete_sq s u (↑k * Real.pi) z hu.ne'
  rw [← hv2] at hexp_eq
  calc (1 / (z + ↑k * Real.pi) ^ p) * Real.exp (-(s ^ 2 * (z + ↑k * Real.pi) ^ 2) / (2 * u ^ 2)) *
        |Real.cos (z + ↑k * Real.pi)| ^ (1 / u ^ 2)
      = (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-(s ^ 2 * (↑k * Real.pi + z) ^ 2) / (2 * u ^ 2)) *
        ((Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) * Real.exp (-(z ^ 2) / (2 * u ^ 2))) := by
        rw [hpow, add_comm z (↑k * Real.pi)]
    _ = (1 / (↑k * Real.pi + z) ^ p) *
          (Real.exp (-(s ^ 2 * (↑k * Real.pi + z) ^ 2) / (2 * u ^ 2)) * Real.exp (-(z ^ 2) / (2 * u ^ 2))) *
          (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) := by ring
    _ = (1 / (↑k * Real.pi + z) ^ p) *
          Real.exp (-(s ^ 2 * (↑k * Real.pi + z) ^ 2) / (2 * u ^ 2) + -(z ^ 2) / (2 * u ^ 2)) *
          (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) := by rw [← Real.exp_add]
    _ = (1 / (↑k * Real.pi + z) ^ p) *
          (Real.exp (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * sig2 * u ^ 2)) *
            Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) *
          (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) := by rw [hexp_eq, Real.exp_add]
    _ = _ := by ring

/-- `evalOneLobe` soundness. -/
private lemma BUb_evalOneLobe (isCubic : Bool)
    {k : ℕ} (hk : 1 ≤ k) {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    {s2B sig2B vB invS2vB inv2v2B g0ScaleB g1ScaleB invU2B u2B : B}
    (hs2 : Bmem s2B (s ^ 2)) (hsig2 : Bmem sig2B (1 + s ^ 2))
    (_hv : Bmem vB (u / Real.sqrt (1 + s ^ 2)))
    (hinvS2v : Bmem invS2vB (1 / (Real.sqrt 2 * (u / Real.sqrt (1 + s ^ 2)))))
    (hinv2v2 : Bmem inv2v2B (1 / (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)))
    (hg0 : Bmem g0ScaleB (if isCubic then (u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (Real.pi / 2)
      else Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s ^ 2)))
    (hg1 : Bmem g1ScaleB (if isCubic then (u / Real.sqrt (1 + s ^ 2)) ^ 2
      else (u / Real.sqrt (1 + s ^ 2)) / Real.sqrt (1 + s ^ 2)))
    (hinvU2 : Bmem invU2B (1 / u ^ 2)) (hu2 : Bmem u2B (u ^ 2))
    (mults : List QPair) :
    let scale := if isCubic then (1 : ℝ) else u⁻¹
    let p : ℕ := if isCubic then 3 else 2
    BUb (evalOneLobe isCubic k s2B sig2B vB invS2vB inv2v2B g0ScaleB g1ScaleB invU2B u2B mults)
      (scale * ∫ τ in Ioc ((↑k : ℝ) * Real.pi - Real.pi / 2) ((↑k : ℝ) * Real.pi + Real.pi / 2),
        (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)) := by
  intro scale p
  unfold evalOneLobe
  simp only [B.withStrict_eq]
  have hkPi : Bmem (B.mul (B.ofInt (Int.ofNat k)) B.piBall) (↑k * Real.pi) :=
    Bmem_mul (Bmem_ofNat k) Bmem_piBall
  have hexpo : Bmem (B.neg (B.div (B.mul s2B (B.sq (B.mul (B.ofInt (Int.ofNat k)) B.piBall)))
      (B.scalePow2 (B.mul sig2B u2B) 1)))
      (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) := by
    have h := Bmem_neg (Bmem_div (Bmem_mul hs2 (Bmem_sq hkPi)) (Bmem_double (Bmem_mul hsig2 hu2)))
    rwa [show -(s ^ 2 * (↑k * Real.pi) ^ 2 / (2 * ((1 + s ^ 2) * u ^ 2))) =
      -(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2) by ring] at h
  have hdecay := Bmem_exp hexpo
  set z0B := B.neg (B.div (B.mul s2B (B.mul (B.ofInt (Int.ofNat k)) B.piBall)) sig2B)
  have hz0 : Bmem z0B (-(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2)) := by
    have h := Bmem_neg (Bmem_div (Bmem_mul hs2 hkPi) hsig2)
    rwa [show -(s ^ 2 * (↑k * Real.pi) / (1 + s ^ 2)) =
      -(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2) by ring] at h
  set negHP := B.neg B.halfPiBall
  have hnegHP : Bmem negHP (-(Real.pi / 2)) := Bmem_neg Bmem_halfPiBall
  have hknots_info : ∀ zb ∈ buildInteriorKnots z0B vB mults negHP,
      -(Real.pi / 2) ≤ zb.ubOf ∧ zb.ubOf < Real.pi / 2 ∧ Bmem zb zb.ubOf := by
    intro zb hzb
    have h := buildInteriorKnots_chain z0B vB mults negHP hnegHP le_rfl (by linarith [Real.pi_pos]) zb hzb
    exact ⟨h.1.le, h.2.1, h.2.2.2⟩
  have hsk := BUb_sumLobePanels isCubic hk hu hs hkPi hz0 hinvS2v hinv2v2 hg0 hg1 hinvU2
    (buildInteriorKnots z0B vB mults negHP) hnegHP le_rfl (by linarith [Real.pi_pos])
    (buildInteriorKnots_chain' z0B vB mults negHP) hknots_info (BUb_of_Bmem Bmem_zero)
  simp only [zero_add] at hsk
  have hsk_nn : 0 ≤ scale * ∫ z in Ioc (-(Real.pi / 2)) (Real.pi / 2),
      (1 / (↑k * Real.pi + z) ^ p) *
        Real.exp (-((z - (-(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2))) ^ 2) /
          (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)) *
        (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) := by
    refine mul_nonneg (by cases isCubic <;> first | exact zero_le_one | exact inv_nonneg.mpr hu.le) ?_
    refine setIntegral_nonneg measurableSet_Ioc fun z hz => ?_
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hτpos : 0 < ↑k * Real.pi + z := by nlinarith [hz.1, Real.pi_pos, hk_ge]
    have hcos_nn : 0 ≤ Real.cos z := Real.cos_nonneg_of_mem_Icc ⟨hz.1.le, hz.2⟩
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (Real.rpow_nonneg (mul_nonneg hcos_nn (Real.exp_pos _).le) _)
  have hle_eq : scale * ∫ τ in Ioc ((↑k : ℝ) * Real.pi - Real.pi / 2) ((↑k : ℝ) * Real.pi + Real.pi / 2),
        (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) =
      Real.exp (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
        (scale * ∫ z in Ioc (-(Real.pi / 2)) (Real.pi / 2),
          (1 / (↑k * Real.pi + z) ^ p) *
            Real.exp (-((z - (-(s ^ 2 * (↑k * Real.pi)) / (1 + s ^ 2))) ^ 2) /
              (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)) *
            (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)) := by
    rw [lobe_integral_eq hk hu p]; ring
  rw [hle_eq]
  refine BUb_upperBall (fun hok => ?_)
  obtain ⟨_, hsk_ok⟩ := B_mul_ok_parts hok
  have h1 := Real.exp_pos (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2))
  have hmul_le := mul_le_mul_of_nonneg_left (hsk hsk_ok) h1.le
  have hbm := ((Bin_iff_Icc _ _).mp (Bmem_mul hdecay (Bmem_ubOf _) hok)).2
  exact hmul_le.trans hbm

/-! ## 2. Exponential Tail Bounds Over Lobes `k ≥ kStart` -/

/-- Each individual lobe `k ≥ 1` obeys the full Gaussian upper bound without cutting `[-π/2, π/2]`. -/
private lemma single_lobe_le_gauss {k : ℕ} (hk : 1 ≤ k) {u s : ℝ} (hu : 0 < u) (p : ℕ) :
    ∫ τ in Ioc ((↑k : ℝ) * Real.pi - Real.pi / 2) ((↑k : ℝ) * Real.pi + Real.pi / 2),
      (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) ≤
    Real.exp (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
      (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) /
        ((↑k - (1 / 2 : ℝ)) * Real.pi) ^ p := by
  rw [lobe_integral_eq hk hu p]
  set sig2 := 1 + s ^ 2
  set v := u / Real.sqrt sig2
  set z0 := -(s ^ 2 * (↑k * Real.pi)) / sig2
  have hv : 0 < v := div_pos hu (Real.sqrt_pos.mpr (by positivity))
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm_pos : 0 < ((↑k : ℝ) - 1 / 2) * Real.pi := by nlinarith [Real.pi_pos, hk_ge]
  have hgauss : ∫ z : ℝ, Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) = Real.sqrt (2 * Real.pi) * v := by
    have hshift : ∫ z : ℝ, Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) =
        ∫ z : ℝ, Real.exp (-(1 / (2 * v ^ 2)) * z ^ 2) := by
      have h : ∫ z : ℝ, Real.exp (-(1 / (2 * v ^ 2)) * (z - z0) ^ 2) =
          ∫ z : ℝ, Real.exp (-(1 / (2 * v ^ 2)) * z ^ 2) :=
        MeasureTheory.integral_sub_right_eq_self
          (fun z : ℝ => Real.exp (-(1 / (2 * v ^ 2)) * z ^ 2)) z0
      refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans h
      congr 1; ring
    rw [hshift, integral_gaussian (1 / (2 * v ^ 2))]
    rw [show Real.pi / (1 / (2 * v ^ 2)) = (2 * Real.pi) * v ^ 2 by field_simp [hv.ne']]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hv.le]
  have hint_g : Integrable (fun z : ℝ => Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2))) volume := by
    have hbase := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * v ^ 2))
    exact (hbase.comp_sub_right z0).congr (Eventually.of_forall fun z => by
      dsimp only; congr 1; ring)
  have hintL : IntegrableOn (fun z : ℝ => (1 / (↑k * Real.pi + z) ^ p) *
      Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
      (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2))
      (Ioc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
    have hc1 : ContinuousOn (fun z : ℝ => (1 / (↑k * Real.pi + z) ^ p))
        (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun z hz =>
        (pow_pos (by nlinarith [hz.1, Real.pi_pos, hk_ge]) p).ne'
    have hc2 : ContinuousOn (fun z : ℝ => Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)))
        (Icc (-(Real.pi / 2)) (Real.pi / 2)) := (by fun_prop : Continuous _).continuousOn
    have hc3 : ContinuousOn (fun z : ℝ => (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2))
        (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)).continuousOn
    exact ((hc1.mul hc2).mul hc3).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 : ∫ z in Ioc (-(Real.pi / 2)) (Real.pi / 2),
      (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
        (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤
      (1 / (((↑k : ℝ) - 1 / 2) * Real.pi) ^ p) *
        ∫ z in Ioc (-(Real.pi / 2)) (Real.pi / 2), Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hintL (hint_g.integrableOn.const_mul _) measurableSet_Ioc fun z hz => ?_
    have hφ := cos_mul_exp_sq_mem_Icc ⟨hz.1.le, hz.2⟩
    have hrp : (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2) ≤ 1 :=
      Real.rpow_le_one hφ.1 hφ.2 (by positivity)
    have hτ_ge : ((↑k : ℝ) - 1 / 2) * Real.pi ≤ ↑k * Real.pi + z := by linarith [hz.1]
    have hinv_le : 1 / (↑k * Real.pi + z) ^ p ≤ 1 / (((↑k : ℝ) - 1 / 2) * Real.pi) ^ p :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hkm_pos p) (pow_le_pow_left₀ hkm_pos.le hτ_ge p)
    have hnn_tau : 0 ≤ 1 / (↑k * Real.pi + z) ^ p :=
      div_nonneg zero_le_one (pow_nonneg (hkm_pos.le.trans hτ_ge) p)
    calc (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) *
          (Real.cos z * Real.exp (z ^ 2 / 2)) ^ (1 / u ^ 2)
        ≤ (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hrp (mul_nonneg hnn_tau (Real.exp_pos _).le)
      _ = (1 / (↑k * Real.pi + z) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) := mul_one _
      _ ≤ (1 / (((↑k : ℝ) - 1 / 2) * Real.pi) ^ p) * Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) :=
          mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
  have h2 : ∫ z in Ioc (-(Real.pi / 2)) (Real.pi / 2), Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) ≤
      Real.sqrt (2 * Real.pi) * v := by
    calc _ ≤ ∫ z : ℝ, Real.exp (-((z - z0) ^ 2) / (2 * v ^ 2)) :=
          setIntegral_le_integral hint_g (Eventually.of_forall fun z => (Real.exp_pos _).le)
      _ = Real.sqrt (2 * Real.pi) * v := hgauss
  calc Real.exp (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * sig2 * u ^ 2)) * _
      ≤ Real.exp (-(s ^ 2 * (↑k * Real.pi) ^ 2) / (2 * sig2 * u ^ 2)) *
          ((1 / (((↑k : ℝ) - 1 / 2) * Real.pi) ^ p) * (Real.sqrt (2 * Real.pi) * v)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (Real.exp_pos _).le
    _ = _ := by ring

/-- Partition of `Ioi ((kStart - 1/2) π)` into `Ioc` lobes of width `π`. -/
private lemma integral_Ioi_split_lobe {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (Real.pi / 2)) volume)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ τ in Ioi (((↑k : ℝ) - 1 / 2) * Real.pi), f τ =
      (∫ τ in Ioc ((↑k : ℝ) * Real.pi - Real.pi / 2) ((↑k : ℝ) * Real.pi + Real.pi / 2), f τ) +
      ∫ τ in Ioi (((↑(k + 1) : ℝ) - 1 / 2) * Real.pi), f τ := by
  set a := ((↑k : ℝ) - 1 / 2) * Real.pi
  set b := ((↑(k + 1) : ℝ) - 1 / 2) * Real.pi
  have ha_ge : Real.pi / 2 ≤ a := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [a]; nlinarith [Real.pi_pos]
  have hab : a ≤ b := by
    dsimp only [a, b]; push_cast; linarith [Real.pi_pos]
  have ha1 : a = ↑k * Real.pi - Real.pi / 2 := by dsimp only [a]; ring
  have hb1 : b = ↑k * Real.pi + Real.pi / 2 := by dsimp only [b]; push_cast; ring
  have h1 : IntegrableOn f (Ioc a b) volume :=
    hf.mono_set (fun x hx => lt_of_le_of_lt ha_ge hx.1)
  have h2 : IntegrableOn f (Ioi b) volume :=
    hf.mono_set (fun x hx => lt_of_le_of_lt (ha_ge.trans hab) hx)
  rw [← ha1, ← hb1, ← Ioc_union_Ioi_eq_Ioi hab]
  exact setIntegral_union (by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1.2 hx2) measurableSet_Ioi h1 h2

/-- Integral tail over `Ioi ((k₀ - 1/2) π)` bounded via finite partial sums and tendsto. -/
private lemma integral_Ioi_le_of_lobe_sum {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (Real.pi / 2)) volume) (k0 : ℕ) (hk0 : 1 ≤ k0) {Bnd : ℝ}
    (hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N,
      (∫ τ in Ioc ((↑(k0 + j) : ℝ) * Real.pi - Real.pi / 2)
        ((↑(k0 + j) : ℝ) * Real.pi + Real.pi / 2), f τ) ≤ Bnd) :
    ∫ τ in Ioi (((↑k0 : ℝ) - 1 / 2) * Real.pi), f τ ≤ Bnd := by
  have hstep : ∀ N : ℕ,
      ∫ τ in Ioi (((↑k0 : ℝ) - 1 / 2) * Real.pi), f τ =
        (∑ j ∈ Finset.range N,
          ∫ τ in Ioc ((↑(k0 + j) : ℝ) * Real.pi - Real.pi / 2)
            ((↑(k0 + j) : ℝ) * Real.pi + Real.pi / 2), f τ) +
        ∫ τ in Ioi (((↑(k0 + N) : ℝ) - 1 / 2) * Real.pi), f τ := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, add_assoc]
      congr 1
      have hsp := integral_Ioi_split_lobe hf (k0 + n) (by omega)
      convert hsp using 3
      push_cast; ring_nf
  -- Tail `∫_{Ioi ((k0 + N - 1/2) π)} f → 0` as `N → ∞`:
  have hlim : Tendsto (fun N : ℕ =>
      ∫ τ in Ioi (((↑(k0 + N) : ℝ) - 1 / 2) * Real.pi), f τ) atTop (𝓝 0) := by
    have htop : Tendsto (fun N : ℕ => ((↑(k0 + N) : ℝ) - 1 / 2) * Real.pi) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => (k0 : ℝ) + (N : ℝ) - 1 / 2) atTop atTop :=
        (tendsto_atTop_add_const_left atTop (k0 : ℝ) h1).atTop_add (tendsto_const_nhds)
      refine (h2.atTop_mul_const Real.pi_pos).congr fun N => ?_
      push_cast; ring
    have hnorm : Tendsto (fun a : ℝ => ∫ τ in Ioi a, f τ) atTop (𝓝 0) := by
      have h_eq : ∀ᶠ a : ℝ in atTop,
          ∫ τ in Ioi a, f τ = ∫ τ in Ioi (Real.pi / 2), (Set.indicator (Ioi a) f) τ := by
        refine (eventually_ge_atTop (Real.pi / 2)).mono fun a ha => ?_
        rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right ha]
      rw [tendsto_congr' h_eq]
      have hdom : ∀ a : ℝ, ∀ᵐ τ ∂(volume.restrict (Ioi (Real.pi / 2))),
          ‖(Ioi a).indicator f τ‖ ≤ ‖f τ‖ := fun a =>
        Eventually.of_forall fun τ => by
          by_cases h : τ ∈ Ioi a <;> simp [indicator, h]
      have hpt : ∀ᵐ τ ∂(volume.restrict (Ioi (Real.pi / 2))),
          Tendsto (fun a : ℝ => (Ioi a).indicator f τ) atTop (𝓝 0) :=
        Eventually.of_forall fun τ => tendsto_const_nhds.congr'
          ((eventually_ge_atTop τ).mono fun a ha =>
            (indicator_of_notMem (not_lt.mpr ha) f).symm)
      have h0 := tendsto_integral_filter_of_dominated_convergence
        (fun τ => ‖f τ‖)
        (Eventually.of_forall fun a => (hf.aestronglyMeasurable.indicator measurableSet_Ioi))
        (Eventually.of_forall hdom)
        hf.norm hpt
      simpa using h0
    exact hnorm.comp htop
  have hlim_rhs : Tendsto (fun N : ℕ =>
      Bnd + ∫ τ in Ioi (((↑(k0 + N) : ℝ) - 1 / 2) * Real.pi), f τ) atTop (𝓝 Bnd) := by
    simpa [add_zero] using (tendsto_const_nhds (x := Bnd)).add hlim
  exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun N => by
    have hs := hstep N; have hN := hsum N; linarith)

/-- Telescoping bound `∑_{j=0}^{N-1} 1 / (k₀ + j - 1/2)² ≤ 1 / (k₀ - 1)` for `k₀ ≥ 2`. -/
private lemma sum_inv_half_sq_le (k0 : ℕ) (hk0 : 2 ≤ k0) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((↑(k0 + j) : ℝ) - 1 / 2) ^ 2 ≤ 1 / ((↑k0 : ℝ) - 1) := by
  have hk_ge : ∀ j : ℕ, (1 : ℝ) ≤ (↑(k0 + j) : ℝ) - 1 := by
    intro j; have : (2 : ℝ) ≤ ↑(k0 + j) := by exact_mod_cast (by omega : 2 ≤ k0 + j)
    linarith
  calc ∑ j ∈ Finset.range N, (1 : ℝ) / ((↑(k0 + j) : ℝ) - 1 / 2) ^ 2
      ≤ ∑ j ∈ Finset.range N,
          ((1 : ℝ) / ((↑(k0 + j) : ℝ) - 1) - 1 / (↑(k0 + j) : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hm : (0 : ℝ) < ↑(k0 + j) - 1 := by linarith [hk_ge j]
        have hpos : (0 : ℝ) < ↑(k0 + j) := by linarith
        have hmid : (0 : ℝ) < ↑(k0 + j) - 1 / 2 := by linarith
        rw [show (1 : ℝ) / (↑(k0 + j) - 1) - 1 / ↑(k0 + j) =
            1 / ((↑(k0 + j) - 1) * ↑(k0 + j)) by field_simp [hm.ne', hpos.ne']; ring]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        nlinarith
    _ = 1 / ((↑k0 : ℝ) - 1) - 1 / ((↑k0 : ℝ) + N - 1) := by
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
    _ ≤ 1 / ((↑k0 : ℝ) - 1) := by
        have : (0 : ℝ) < ↑k0 + N - 1 := by
          have : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
          linarith [Nat.cast_nonneg (α := ℝ) N]
        linarith [show (0 : ℝ) ≤ 1 / ((↑k0 : ℝ) + N - 1) by positivity]

/-- Integral comparison `∑_{j=0}^{N-1} 1 / (k₀ + j - 1/2)³ ≤ 1 / (k₀ - 1/2)³ + 1 / (2 (k₀ - 1/2)²)`. -/
private lemma sum_inv_half_cube_le (k0 : ℕ) (hk0 : 1 ≤ k0) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((↑(k0 + j) : ℝ) - 1 / 2) ^ 3 ≤
      1 / ((↑k0 : ℝ) - 1 / 2) ^ 3 + 1 / (2 * ((↑k0 : ℝ) - 1 / 2) ^ 2) := by
  have hk_pos : (0 : ℝ) < ↑k0 - 1 / 2 := by
    have : (1 : ℝ) ≤ k0 := by exact_mod_cast hk0
    linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg (div_nonneg zero_le_one (pow_nonneg hk_pos.le 3))
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg _)))
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    refine add_le_add le_rfl ?_
    calc ∑ j ∈ Finset.range n, (1 : ℝ) / ((↑(k0 + (j + 1)) : ℝ) - 1 / 2) ^ 3
        ≤ ∑ j ∈ Finset.range n,
            (1 / (2 * ((↑(k0 + j) : ℝ) - 1 / 2) ^ 2) -
              1 / (2 * ((↑(k0 + j) : ℝ) + 1 / 2) ^ 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set a : ℝ := (↑(k0 + j) : ℝ) - 1 / 2
          have ha : 0 < a := by
            have : (1 : ℝ) ≤ ↑(k0 + j) := by exact_mod_cast (by omega : 1 ≤ k0 + j)
            dsimp only [a]; linarith
          have hb : (↑(k0 + (j + 1)) : ℝ) - 1 / 2 = a + 1 := by
            dsimp only [a]; push_cast; ring
          have hc : (↑(k0 + j) : ℝ) + 1 / 2 = a + 1 := by
            dsimp only [a]; ring
          rw [hb, hc]
          have hd' : 1 / (2 * a ^ 2) - 1 / (2 * (a + 1) ^ 2) - 1 / (a + 1) ^ 3 =
              (3 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 3) := by
            field_simp [ha.ne', (by linarith : a + 1 ≠ 0)]; ring
          linarith [show 0 ≤ (3 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 3) by positivity]
      _ = 1 / (2 * ((↑k0 : ℝ) - 1 / 2) ^ 2) -
            1 / (2 * ((↑(k0 + n) : ℝ) - 1 / 2) ^ 2) := by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have heq : (↑(k0 + m) : ℝ) + 1 / 2 = (↑(k0 + (m + 1)) : ℝ) - 1 / 2 := by
              push_cast; ring
            rw [heq]; ring
      _ ≤ 1 / (2 * ((↑k0 : ℝ) - 1 / 2) ^ 2) := by
          have : 0 ≤ 1 / (2 * ((↑(k0 + n) : ℝ) - 1 / 2) ^ 2) := by positivity
          linarith

/-- Integrability of the `I_cos` integrand in `τ`-coordinates. -/
private lemma integrableOn_tau_cos {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (p : ℕ) :
    IntegrableOn (fun τ : ℝ => (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) *
      |Real.cos τ| ^ (1 / u ^ 2)) (Ioi (Real.pi / 2)) volume := by
  have hdom : IntegrableOn (fun τ : ℝ => (1 / (Real.pi / 2) ^ p) *
      Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2)) (Ioi (Real.pi / 2)) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < s ^ 2 / (2 * u ^ 2))).const_mul _).integrableOn
  have hmeas : AEStronglyMeasurable (fun τ : ℝ =>
      (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
      (volume.restrict (Ioi (Real.pi / 2))) := by
    have h1 : Continuous (fun τ : ℝ => |Real.cos τ| ^ (1 / u ^ 2)) :=
      Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
    have hcont : ContinuousOn (fun τ : ℝ =>
        (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
        (Ioi (Real.pi / 2)) :=
      ((ContinuousOn.div continuousOn_const (by fun_prop) fun τ hτ =>
          (pow_pos ((by positivity : (0 : ℝ) < Real.pi / 2).trans hτ) p).ne').mul
        (by fun_prop : Continuous _).continuousOn).mul h1.continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => ?_)
  have hτp : 0 < τ := (by positivity : (0 : ℝ) < Real.pi / 2).trans hτ
  have hrc : |Real.cos τ| ^ (1 / u ^ 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
  have hnn : 0 ≤ (1 / τ ^ p) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) *
      |Real.cos τ| ^ (1 / u ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hinv : 1 / τ ^ p ≤ 1 / (Real.pi / 2) ^ p :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hτ.le p)
  rw [show -(s ^ 2 * τ ^ 2) / (2 * u ^ 2) = -(s ^ 2 / (2 * u ^ 2)) * τ ^ 2 by ring]
  calc (1 / τ ^ p) * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) * |Real.cos τ| ^ (1 / u ^ 2)
      ≤ (1 / τ ^ p) * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hrc (mul_nonneg (by positivity) (Real.exp_pos _).le)
    _ = (1 / τ ^ p) * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) := mul_one _
    _ ≤ (1 / (Real.pi / 2) ^ p) * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) :=
        mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le

private lemma BUb_iCosTailFrom {kStart : ℕ} (hk : 2 ≤ kStart)
    {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    {s2B sigB sig2B u2B : B}
    (hs2 : Bmem s2B (s ^ 2)) (hsig : Bmem sigB (Real.sqrt (1 + s ^ 2)))
    (hsig2 : Bmem sig2B (1 + s ^ 2)) (hu2 : Bmem u2B (u ^ 2)) :
    BUb (iCosTailFrom kStart s2B sigB sig2B u2B)
      (u⁻¹ * ∫ τ in Ioi (((↑kStart : ℝ) - 1 / 2) * Real.pi),
        (1 / τ ^ 2) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)) := by
  have hint := integrableOn_tau_cos hu hs 2
  have hreal : u⁻¹ * ∫ τ in Ioi (((↑kStart : ℝ) - 1 / 2) * Real.pi),
      (1 / τ ^ 2) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) ≤
      Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
        ((Real.sqrt (2 * Real.pi) / Real.sqrt (1 + s ^ 2)) / (Real.pi ^ 2 * ↑(kStart - 1))) := by
    have hk_ne : (kStart - 1 : ℝ) = ↑(kStart - 1) := by
      have : 1 ≤ kStart := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have hsig_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [show Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
        ((Real.sqrt (2 * Real.pi) / Real.sqrt (1 + s ^ 2)) / (Real.pi ^ 2 * ↑(kStart - 1))) =
        u⁻¹ * (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
          (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) / Real.pi ^ 2 *
          (1 / ((↑kStart : ℝ) - 1))) by
        rw [← hk_ne]; field_simp [hu.ne', hsig_pos.ne', Real.pi_ne_zero]]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_Ioi_le_of_lobe_sum hint kStart (by omega) fun N => ?_
    have hexp_le : ∀ j : ℕ,
        Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) ≤
          Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) := by
      intro j
      refine Real.exp_le_exp.mpr ?_
      have hkj : (↑kStart : ℝ) * Real.pi ≤ ↑(kStart + j) * Real.pi := by
        refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
        exact_mod_cast Nat.le_add_right kStart j
      have hsq : (↑kStart * Real.pi) ^ 2 ≤ (↑(kStart + j) * Real.pi) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hkj 2
      have h1 : s ^ 2 * (↑kStart * Real.pi) ^ 2 ≤ s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg s)
      exact div_le_div_of_nonneg_right (neg_le_neg h1) (by positivity)
    calc ∑ j ∈ Finset.range N,
          ∫ τ in Ioc ((↑(kStart + j) : ℝ) * Real.pi - Real.pi / 2)
            ((↑(kStart + j) : ℝ) * Real.pi + Real.pi / 2),
            (1 / τ ^ 2) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)
        ≤ ∑ j ∈ Finset.range N,
          Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
            (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) /
              ((↑(kStart + j) - (1 / 2 : ℝ)) * Real.pi) ^ 2 :=
          Finset.sum_le_sum fun j _ => single_lobe_le_gauss (by omega) hu 2
      _ ≤ ∑ j ∈ Finset.range N,
          (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
            (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) / Real.pi ^ 2) *
            (1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
                (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) /
                  ((↑(kStart + j) - (1 / 2 : ℝ)) * Real.pi) ^ 2
              = (Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
                  (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) / Real.pi ^ 2) *
                  (1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 2) := by
                have hp0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
                have hm0 : ((↑(kStart + j) : ℝ) - 1 / 2) ≠ 0 := by
                  have : (2 : ℝ) ≤ ↑(kStart + j) := by exact_mod_cast (by omega : 2 ≤ kStart + j)
                  linarith
                field_simp [hp0, hm0]
            _ ≤ (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
                  (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) / Real.pi ^ 2) *
                  (1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hexp_le j) (by positivity))
                    (by positivity)) (by positivity)
      _ = (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
            (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) / Real.pi ^ 2) *
          ∑ j ∈ Finset.range N, 1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_half_sq_le kStart hk N) (by positivity)
  unfold iCosTailFrom
  have hkPi : Bmem (B.mul (B.ofInt (Int.ofNat kStart)) B.piBall) (↑kStart * Real.pi) :=
    Bmem_mul (Bmem_ofNat kStart) Bmem_piBall
  have hexpo : Bmem (B.neg (B.div (B.mul s2B (B.sq (B.mul (B.ofInt (Int.ofNat kStart)) B.piBall)))
      (B.scalePow2 (B.mul sig2B u2B) 1)))
      (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) := by
    have h := Bmem_neg (Bmem_div (Bmem_mul hs2 (Bmem_sq hkPi)) (Bmem_double (Bmem_mul hsig2 hu2)))
    rwa [show -(s ^ 2 * (↑kStart * Real.pi) ^ 2 / (2 * ((1 + s ^ 2) * u ^ 2))) =
      -(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2) by ring] at h
  have hden : Bmem (B.mul piSqB (B.ofInt (Int.ofNat (Nat.sub kStart 1))))
      (Real.pi ^ 2 * ↑(kStart - 1)) :=
    Bmem_mul Bmem_piSqB (Bmem_ofNat (kStart - 1))
  exact BUb_mono hreal (BUb_upperBall (BUb_of_Bmem
    (Bmem_mul (Bmem_exp hexpo) (Bmem_div (Bmem_div Bmem_sqrt2PiB hsig) hden))))

private lemma BUb_iCosCubicTailFrom {kStart : ℕ} (hk : 2 ≤ kStart)
    {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    {s2B sig2B vB u2B : B}
    (hs2 : Bmem s2B (s ^ 2)) (hsig2 : Bmem sig2B (1 + s ^ 2))
    (hv : Bmem vB (u / Real.sqrt (1 + s ^ 2))) (hu2 : Bmem u2B (u ^ 2)) :
    BUb (iCosCubicTailFrom kStart s2B sig2B vB u2B)
      (∫ τ in Ioi (((↑kStart : ℝ) - 1 / 2) * Real.pi),
        (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)) := by
  have hint := integrableOn_tau_cos hu hs 3
  set km : ℝ := ↑kStart - 1 / 2
  have hkm : 0 < km := by
    have : (2 : ℝ) ≤ kStart := by exact_mod_cast hk
    dsimp only [km]; linarith
  have hreal : ∫ τ in Ioi (km * Real.pi),
      (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) ≤
      (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
        ((u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (2 * Real.pi)) *
        (1 / km ^ 3 + 1 / (2 * km ^ 2))) / Real.pi ^ 3 := by
    refine integral_Ioi_le_of_lobe_sum hint kStart (by omega) fun N => ?_
    have hexp_le : ∀ j : ℕ,
        Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) ≤
          Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) := by
      intro j
      refine Real.exp_le_exp.mpr ?_
      have hkj : (↑kStart : ℝ) * Real.pi ≤ ↑(kStart + j) * Real.pi := by
        refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
        exact_mod_cast Nat.le_add_right kStart j
      have hsq : (↑kStart * Real.pi) ^ 2 ≤ (↑(kStart + j) * Real.pi) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hkj 2
      have h1 : s ^ 2 * (↑kStart * Real.pi) ^ 2 ≤ s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg s)
      exact div_le_div_of_nonneg_right (neg_le_neg h1) (by positivity)
    calc ∑ j ∈ Finset.range N,
          ∫ τ in Ioc ((↑(kStart + j) : ℝ) * Real.pi - Real.pi / 2)
            ((↑(kStart + j) : ℝ) * Real.pi + Real.pi / 2),
            (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)
        ≤ ∑ j ∈ Finset.range N,
          Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
            (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) /
              ((↑(kStart + j) - (1 / 2 : ℝ)) * Real.pi) ^ 3 :=
          Finset.sum_le_sum fun j _ => single_lobe_le_gauss (by omega) hu 3
      _ ≤ ∑ j ∈ Finset.range N,
          (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
            ((u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (2 * Real.pi)) / Real.pi ^ 3) *
            (1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 3) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
                (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (1 + s ^ 2))) /
                  ((↑(kStart + j) - (1 / 2 : ℝ)) * Real.pi) ^ 3
              = (Real.exp (-(s ^ 2 * (↑(kStart + j) * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
                  ((u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (2 * Real.pi)) / Real.pi ^ 3) *
                  (1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 3) := by
                have hp0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
                have hm0 : ((↑(kStart + j) : ℝ) - 1 / 2) ≠ 0 := by
                  have : (2 : ℝ) ≤ ↑(kStart + j) := by exact_mod_cast (by omega : 2 ≤ kStart + j)
                  linarith
                field_simp [hp0, hm0]
            _ ≤ (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
                  ((u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (2 * Real.pi)) / Real.pi ^ 3) *
                  (1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 3) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hexp_le j) (by positivity))
                    (by positivity)) (div_nonneg zero_le_one (pow_nonneg (by
                      have : (2 : ℝ) ≤ ↑(kStart + j) := by exact_mod_cast (by omega : 2 ≤ kStart + j)
                      linarith) 3))
      _ = (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
            ((u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (2 * Real.pi)) / Real.pi ^ 3) *
          ∑ j ∈ Finset.range N, 1 / ((↑(kStart + j) : ℝ) - 1 / 2) ^ 3 := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.exp (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) *
            ((u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (2 * Real.pi)) / Real.pi ^ 3) *
          (1 / km ^ 3 + 1 / (2 * km ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_inv_half_cube_le kStart (by omega) N) (by positivity)
      _ = _ := by ring
  unfold iCosCubicTailFrom
  have hkPi : Bmem (B.mul (B.ofInt (Int.ofNat kStart)) B.piBall) (↑kStart * Real.pi) :=
    Bmem_mul (Bmem_ofNat kStart) Bmem_piBall
  have hexpo : Bmem (B.neg (B.div (B.mul s2B (B.sq (B.mul (B.ofInt (Int.ofNat kStart)) B.piBall)))
      (B.scalePow2 (B.mul sig2B u2B) 1)))
      (-(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2)) := by
    have h := Bmem_neg (Bmem_div (Bmem_mul hs2 (Bmem_sq hkPi)) (Bmem_double (Bmem_mul hsig2 hu2)))
    rwa [show -(s ^ 2 * (↑kStart * Real.pi) ^ 2 / (2 * ((1 + s ^ 2) * u ^ 2))) =
      -(s ^ 2 * (↑kStart * Real.pi) ^ 2) / (2 * (1 + s ^ 2) * u ^ 2) by ring] at h
  have hkmB : Bmem (B.sub (B.ofInt (Int.ofNat kStart)) B.half) km :=
    Bmem_sub (Bmem_ofNat kStart) Bmem_half_const
  have hkm2B := Bmem_sq hkmB
  have hremB : Bmem (B.add (B.inv (B.mul (B.sq (B.sub (B.ofInt (Int.ofNat kStart)) B.half))
      (B.sub (B.ofInt (Int.ofNat kStart)) B.half)))
      (B.inv (B.scalePow2 (B.sq (B.sub (B.ofInt (Int.ofNat kStart)) B.half)) 1)))
      (1 / km ^ 3 + 1 / (2 * km ^ 2)) := by
    have h1 := Bmem_inv (by
      have h := Bmem_mul hkm2B hkmB
      rwa [show km ^ 2 * km = km ^ 3 by ring] at h)
    have h2 := Bmem_inv (Bmem_double hkm2B)
    have h12 := Bmem_add h1 h2
    rwa [show (km ^ 3)⁻¹ + (2 * km ^ 2)⁻¹ = 1 / km ^ 3 + 1 / (2 * km ^ 2) by simp [one_div]] at h12
  exact BUb_mono hreal (BUb_upperBall (BUb_of_Bmem
    (Bmem_div (Bmem_mul (Bmem_mul (Bmem_exp hexpo) (Bmem_mul hv Bmem_sqrt2PiB)) hremB) Bmem_piCubeB)))

/-! ## 3. Lobe Loops & Interval/Pointwise Checkers (`iCosPtUb`, `iCosIntervalUb`, `iCosCubicUb`) -/

private lemma BUb_iCosLobeLoop {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    {u2B s2B sigB sig2B vB invS2vB inv2v2B g0ScaleB g1ScaleB invU2B : B}
    (hu2 : Bmem u2B (u ^ 2)) (hs2 : Bmem s2B (s ^ 2))
    (hsig : Bmem sigB (Real.sqrt (1 + s ^ 2))) (hsig2 : Bmem sig2B (1 + s ^ 2))
    (hv : Bmem vB (u / Real.sqrt (1 + s ^ 2)))
    (hinvS2v : Bmem invS2vB (1 / (Real.sqrt 2 * (u / Real.sqrt (1 + s ^ 2)))))
    (hinv2v2 : Bmem inv2v2B (1 / (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)))
    (hg0 : Bmem g0ScaleB (Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s ^ 2)))
    (hg1 : Bmem g1ScaleB ((u / Real.sqrt (1 + s ^ 2)) / Real.sqrt (1 + s ^ 2)))
    (hinvU2 : Bmem invU2B (1 / u ^ 2))
    (rem : ℕ) : ∀ (k : ℕ) (_hk : 1 ≤ k) (_hrem : 2 ≤ k + rem) {acc : B} {accR : ℝ},
      BUb acc accR →
      BUb (iCosLobeLoop u2B s2B sigB sig2B vB invS2vB inv2v2B g0ScaleB g1ScaleB invU2B k rem acc)
        (accR + u⁻¹ * ∫ τ in Ioi (((↑k : ℝ) - 1 / 2) * Real.pi),
          (1 / τ ^ 2) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)) := by
  induction rem with
  | zero =>
    intro k _ hrem acc accR hacc
    unfold iCosLobeLoop
    exact BUb_add hacc (BUb_iCosTailFrom (by omega) hu hs hs2 hsig hsig2 hu2)
  | succ r ih =>
    intro k hk hrem acc accR hacc
    unfold iCosLobeLoop
    refine BUb_bsel (fun hcut => ?_) (fun _ => ?_)
    · have hk2 : 2 ≤ k := by
        have h1 : 1 < k := Nat.blt_eq.mp (band_eq_true_iff.mp hcut).1
        omega
      exact BUb_add hacc (BUb_iCosTailFrom hk2 hu hs hs2 hsig hsig2 hu2)
    · have hsp := integral_Ioi_split_lobe (integrableOn_tau_cos hu hs 2) k hk
      have hlobe := BUb_evalOneLobe false hk hu hs hs2 hsig2 hv hinvS2v hinv2v2
        (by rw [if_neg Bool.false_ne_true]; exact hg0)
        (by rw [if_neg Bool.false_ne_true]; exact hg1) hinvU2 hu2
        (bsel (Nat.beq k 1) cosMultsK1 cosMultsK2)
      change BUb _ (u⁻¹ * ∫ τ in Ioc _ _, (1 / τ ^ 2) * _ * _) at hlobe
      have hrec := ih (k + 1) (by omega) (by omega) (BUb_add hacc hlobe)
      refine BUb_mono (le_of_eq ?_) hrec
      rw [hsp]; ring

/-- Soundness of pointwise `iCosPtUb` for any `u > 0, s > 0`. -/
private lemma B_scalePow2_ok_eq (a : B) (s : ℤ) : (B.scalePow2 a s).ok = a.ok := by
  unfold B.scalePow2; cases s <;> rfl

private lemma BUb_double' {a : B} {x : ℝ} (ha : BUb a x) : BUb (B.scalePow2 a 1) (2 * x) := by
  intro hok
  have ha_ok : a.ok = true := by rwa [B_scalePow2_ok_eq] at hok
  have h1 := ((Bin_iff_Icc _ _).mp (Bmem_double (Bmem_ubOf a) hok)).2
  linarith [ha ha_ok]

private lemma BUb_half_mul_twoOverPi {a : B} {x : ℝ} (ha : BUb a x) :
    BUb (B.mul twoOverPiB a) ((2 / Real.pi) * x) := by
  intro hok
  obtain ⟨_, ha_ok⟩ := B_mul_ok_parts hok
  have h1 := mul_le_mul_of_nonneg_left (ha ha_ok) (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have h2 := ((Bin_iff_Icc _ _).mp (Bmem_mul Bmem_twoOverPiB (Bmem_ubOf a) hok)).2
  exact h1.trans h2

theorem BUb_iCosPtUb {uB sB : B} {u s : ℝ} (hu : Bmem uB u) (hs : Bmem sB s) (nK : ℕ) :
    BUb (iCosPtUb uB sB nK) (I_cos u s / u ^ 4) := by
  unfold iCosPtUb
  refine BUb_bsel (fun hcond => ?_) (fun _ => BUb_badB _)
  · obtain ⟨h1, hnk⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hpu, hps⟩ := band_eq_true_iff.mp h1
    have hu_pos : 0 < u := B.pos_sound hpu hu
    have hs_pos : 0 < s := B.pos_sound hps hs
    have hnk_pos : 0 < nK := Nat.blt_eq.mp hnk
    rw [B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq,
      B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq]
    have hs2 := Bmem_sq hs
    have hsig2 := Bmem_add Bmem_one hs2
    have hsig := Bmem_sqrt hsig2
    have hu2 := Bmem_sq hu
    have hv := Bmem_div hu hsig
    have hinvS2v : Bmem (B.inv (B.mul B.sqrt2Ball (B.div uB (B.sqrt (B.add B.one (B.sq sB))))))
        (1 / (Real.sqrt 2 * (u / Real.sqrt (1 + s ^ 2)))) := by
      have h := Bmem_inv (Bmem_mul Bmem_sqrt2Ball hv)
      rwa [← one_div] at h
    have hinv2v2 : Bmem (B.inv (B.scalePow2 (B.sq (B.div uB (B.sqrt (B.add B.one (B.sq sB))))) 1))
        (1 / (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)) := by
      have h := Bmem_inv (Bmem_double (Bmem_sq hv))
      rwa [← one_div] at h
    have hg0 := Bmem_div Bmem_sqrtPiDiv2B hsig
    have hg1 := Bmem_div hv hsig
    have hinvU2 : Bmem (B.inv (B.sq uB)) (1 / u ^ 2) := by
      have h := Bmem_inv hu2; rwa [← one_div] at h
    have hloop := BUb_iCosLobeLoop hu_pos hs_pos hu2 hs2 hsig hsig2 hv hinvS2v hinv2v2 hg0 hg1
      hinvU2 nK 1 le_rfl (by omega) (BUb_of_Bmem Bmem_zero)
    have hbase : ((↑(1 : ℕ) : ℝ) - 1 / 2) * Real.pi = Real.pi / 2 := by norm_num; ring
    rw [zero_add, hbase] at hloop
    have heq : I_cos u s / u ^ 4 =
        (2 / Real.pi) * (u⁻¹ * ∫ τ in Ioi (Real.pi / 2),
          (1 / τ ^ 2) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)) := by
      rw [I_cos_div_pow_four_eq hu_pos]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
      ring
    rw [heq]
    exact BUb_upperBall (BUb_half_mul_twoOverPi hloop)

/-- `I_cos u s / u⁴` is antitone in `s > 0` for `u > 0`. -/
lemma I_cos_antitone_s_pos {u s₁ s₂ : ℝ} (hu : 0 < u) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    I_cos u s₂ / u ^ 4 ≤ I_cos u s₁ / u ^ 4 := by
  have hs₂ : 0 < s₂ := hs₁.trans_le h12
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold I_cos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hT : 0 < Real.pi / (2 * |u|) := by positivity
  refine setIntegral_mono_on (integrableOn_I_cos_integrand hu.ne' hs₂ hT)
    (integrableOn_I_cos_integrand hu.ne' hs₁ hT) measurableSet_Ioi fun t _ => ?_
  have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs₁.le h12 2
  have hexp : Real.exp (-(s₂ ^ 2 * t ^ 2) / 2) ≤ Real.exp (-(s₁ ^ 2 * t ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  exact mul_le_mul_of_nonneg_right hexp
    (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg t))

/-- Slice inequality: for ALL `0 < u₁ ≤ u₂` and `s > 0`,
`I_cos(u₁, s) / u₁⁴ ≤ (u₂ / u₁) * (I_cos(u₂, s) / u₂⁴)`. -/
lemma I_cos_div_pow_four_slice_le {s u₁ u₂ : ℝ} (hs : 0 < s) (hu₁ : 0 < u₁) (h12 : u₁ ≤ u₂) :
    I_cos u₁ s / u₁ ^ 4 ≤ (u₂ / u₁) * (I_cos u₂ s / u₂ ^ 4) := by
  have hu₂ : 0 < u₂ := hu₁.trans_le h12
  rw [I_cos_div_pow_four_eq hu₁, I_cos_div_pow_four_eq hu₂]
  have hrew : (u₂ / u₁) * ((2 / Real.pi) * ∫ τ in Ioi (Real.pi / 2),
      (1 / τ ^ 2) * (u₂⁻¹ * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₂ ^ 2)) * |Real.cos τ| ^ (1 / u₂ ^ 2))) =
      (2 / Real.pi) * ∫ τ in Ioi (Real.pi / 2),
        (1 / τ ^ 2) * (u₁⁻¹ * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₂ ^ 2)) * |Real.cos τ| ^ (1 / u₂ ^ 2)) := by
    rw [← mul_assoc, mul_comm (u₂ / u₁) (2 / Real.pi), mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    field_simp [hu₁.ne', hu₂.ne']
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint1 : IntegrableOn (fun τ : ℝ => (1 / τ ^ 2) *
      (u₁⁻¹ * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₁ ^ 2)) * |Real.cos τ| ^ (1 / u₁ ^ 2)))
      (Ioi (Real.pi / 2)) volume :=
    IntegrableOn.congr_fun ((integrableOn_tau_cos hu₁ hs 2).const_mul u₁⁻¹)
      (fun τ _ => by ring) measurableSet_Ioi
  have hint2 : IntegrableOn (fun τ : ℝ => (1 / τ ^ 2) *
      (u₁⁻¹ * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₂ ^ 2)) * |Real.cos τ| ^ (1 / u₂ ^ 2)))
      (Ioi (Real.pi / 2)) volume :=
    IntegrableOn.congr_fun ((integrableOn_tau_cos hu₂ hs 2).const_mul u₁⁻¹)
      (fun τ _ => by ring) measurableSet_Ioi
  refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun τ _ => ?_
  have hu_sq : u₁ ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ hu₁.le h12 2
  have hinv_le : 1 / u₂ ^ 2 ≤ 1 / u₁ ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hu₁) hu_sq
  have hexp : Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₁ ^ 2)) ≤
      Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₂ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hrp : |Real.cos τ| ^ (1 / u₁ ^ 2) ≤ |Real.cos τ| ^ (1 / u₂ ^ 2) := by
    rcases eq_or_lt_of_le (abs_nonneg (Real.cos τ)) with hc | hc
    · rw [← hc, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_ge hc (Real.abs_cos_le_one _) hinv_le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hrp
    (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)

private lemma BUb_iCosSliceLoop {sB uHiB : B} {s u : ℝ} (hs : Bmem sB s) (hs_pos : 0 < s)
    (nK : ℕ) (fuel : ℕ) :
    ∀ {curB bestB : B}, 0 < curB.lbOf → Bmem curB curB.ubOf →
      (curB.lbOf < u → u ≤ uHiB.ubOf →
        BUb (iCosSliceLoop sB uHiB nK fuel curB bestB) (I_cos u s / u ^ 4)) := by
  induction fuel with
  | zero =>
    intro curB bestB hcur_pos hcur_mem hlo hhi
    unfold iCosSliceLoop
    refine BUb_maxUb_right ?_
    have hcur_le_u : curB.lbOf ≤ u := hlo.le
    have hu_pos : 0 < u := lt_of_lt_of_le hcur_pos hcur_le_u
    have hu_le : u ≤ uHiB.ubOf := hhi
    have hslice := I_cos_div_pow_four_slice_le hs_pos hu_pos hu_le
    have hratio : uHiB.ubOf / u ≤ uHiB.ubOf / curB.lbOf :=
      div_le_div_of_nonneg_left (hu_pos.le.trans hu_le) hcur_pos hcur_le_u
    have hpt := BUb_iCosPtUb (Bmem_ubOf uHiB) hs nK
    have hmul : BUb (B.mul (B.div uHiB curB) (iCosPtUb uHiB sB nK))
        ((uHiB.ubOf / curB.lbOf) * (I_cos uHiB.ubOf s / uHiB.ubOf ^ 4)) := by
      intro hok
      obtain ⟨hdiv_ok, hpt_ok⟩ := B_mul_ok_parts hok
      have hdivB : Bmem (B.div uHiB curB) (uHiB.ubOf / curB.lbOf) :=
        Bmem_div (Bmem_ubOf uHiB) (Bmem_lbOf curB)
      have hnonneg : 0 ≤ uHiB.ubOf / curB.lbOf := div_nonneg (hu_pos.le.trans hu_le) hcur_pos.le
      have h1 := mul_le_mul_of_nonneg_left (hpt hpt_ok) hnonneg
      exact h1.trans ((Bin_iff_Icc _ _).mp (Bmem_mul hdivB (Bmem_ubOf _) hok)).2
    have h_nn : 0 ≤ I_cos uHiB.ubOf s / uHiB.ubOf ^ 4 :=
      div_nonneg (I_cos_nonneg _ _) (by positivity)
    exact BUb_mono (hslice.trans (mul_le_mul_of_nonneg_right hratio h_nn)) hmul
  | succ f ih =>
    intro curB bestB hcur_pos hcur_mem hlo hhi
    unfold iCosSliceLoop
    cases hdone : B.le uHiB curB <;> dsimp only [bsel]
    · set step := (B.mul curB (B.ofRat 11 10)).upperBall
      cases hlt : B.lt step uHiB <;> dsimp only [bsel]
      · -- Final single slice `[curB, uHiB]`
        refine BUb_maxUb_right (BUb_upperBall ?_)
        have hu_pos : 0 < u := lt_of_lt_of_le hcur_pos hlo.le
        have hslice := I_cos_div_pow_four_slice_le hs_pos hu_pos hhi
        have hratio : uHiB.ubOf / u ≤ uHiB.ubOf / curB.lbOf :=
          div_le_div_of_nonneg_left (hu_pos.le.trans hhi) hcur_pos hlo.le
        have hpt := BUb_iCosPtUb (Bmem_ubOf uHiB) hs nK
        have h_nn : 0 ≤ I_cos uHiB.ubOf s / uHiB.ubOf ^ 4 :=
          div_nonneg (I_cos_nonneg _ _) (by positivity)
        refine BUb_mono (hslice.trans (mul_le_mul_of_nonneg_right hratio h_nn)) (fun hok => ?_)
        obtain ⟨_, hpt_ok⟩ := B_mul_ok_parts hok
        have hdivB := Bmem_div (Bmem_ubOf uHiB) (Bmem_lbOf curB)
        exact (mul_le_mul_of_nonneg_left (hpt hpt_ok)
          (div_nonneg (hu_pos.le.trans hhi) hcur_pos.le)).trans
          ((Bin_iff_Icc _ _).mp (Bmem_mul hdivB (Bmem_ubOf _) hok)).2
      · -- Split at `step`
        have hstep_mem : Bmem step step.ubOf := Bmem_ubOf step
        have hstep_eq : step.lbOf = step.ubOf := by
          rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
        have hstep_pos : 0 < step.lbOf := by
          rw [hstep_eq]
          have hst := (B_lt_ok hlt).1
          have h11 : Bmem (B.ofRat 11 10) (11 / 10 : ℝ) := by
            have h := Bmem_ofRat 11 10
            rwa [show ((11 : ℤ) : ℝ) / ((10 : ℕ) : ℝ) = (11 / 10 : ℝ) by norm_num] at h
          have hm := ((Bin_iff_Icc _ _).mp (Bmem_mul (Bmem_lbOf curB) h11 hst)).2
          rw [(B.upperBall_spec _).2.2]
          nlinarith
        rcases le_or_gt u step.ubOf with hus | hus
        · have hu_pos : 0 < u := lt_of_lt_of_le hcur_pos hlo.le
          have hslice := I_cos_div_pow_four_slice_le hs_pos hu_pos hus
          have hratio : step.ubOf / u ≤ step.ubOf / curB.lbOf :=
            div_le_div_of_nonneg_left (hu_pos.le.trans hus) hcur_pos hlo.le
          have hpt := BUb_iCosPtUb hstep_mem hs nK
          have h_nn : 0 ≤ I_cos step.ubOf s / step.ubOf ^ 4 :=
            div_nonneg (I_cos_nonneg _ _) (by positivity)
          have hval : BUb (B.mul (B.div step curB) (iCosPtUb step sB nK)).upperBall
              (I_cos u s / u ^ 4) := by
            refine BUb_upperBall (fun hok => ?_)
            obtain ⟨_, hpt_ok⟩ := B_mul_ok_parts hok
            have hdivB := Bmem_div hstep_mem (Bmem_lbOf curB)
            refine (hslice.trans (mul_le_mul_of_nonneg_right hratio h_nn)).trans ?_
            exact (mul_le_mul_of_nonneg_left (hpt hpt_ok)
              (div_nonneg (hu_pos.le.trans hus) hcur_pos.le)).trans
              ((Bin_iff_Icc _ _).mp (Bmem_mul hdivB (Bmem_ubOf _) hok)).2
          have hmono : ∀ (m : ℕ) (c b : B) (y : ℝ), BUb b y →
              BUb (iCosSliceLoop sB uHiB nK m c b) y := by
            intro m
            induction m with
            | zero =>
              intro c b y hb; unfold iCosSliceLoop; exact BUb_maxUb_left hb
            | succ k ihk =>
              intro c b y hb; unfold iCosSliceLoop
              cases B.le uHiB c <;> dsimp only [bsel]
              · cases B.lt _ uHiB <;> dsimp only [bsel]
                · exact BUb_maxUb_left hb
                · exact ihk _ _ _ (BUb_maxUb_left hb)
              · exact hb
          exact hmono f step _ _ (BUb_maxUb_right hval)
        · exact ih hstep_pos hstep_mem (by rw [hstep_eq]; exact hus) hhi
    · exfalso
      have hle : uHiB.ubOf ≤ curB.lbOf := B.le_sound hdone (Bmem_ubOf uHiB) (Bmem_lbOf curB)
      linarith

/-- Soundness of `iCosIntervalUb` on `(uLo, uHi]` with `0 ≤ uLo ≤ uHi`, `uHi > 0`, `s > 0`. -/
theorem BUb_iCosIntervalUb {uLoB uHiB sB : B} {u s : ℝ}
    (hu_pos : 0 < u) (hlo : uLoB.ok = true → uLoB.lbOf < u) (hhi : BUb uHiB u) (hs : BLb sB s) (nK : ℕ) :
    BUb (iCosIntervalUb uLoB uHiB sB nK) (I_cos u s / u ^ 4) := by
  unfold iCosIntervalUb
  cases hcond : band (band (B.nonneg uLoB) (B.pos uHiB)) (band (B.le uLoB uHiB) (B.pos sB)) <;>
    simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hnnLo, hposHi⟩ := band_eq_true_iff.mp h1
    obtain ⟨_, hposS⟩ := band_eq_true_iff.mp h2
    obtain ⟨hLok, _⟩ := B_nonneg_ok hnnLo
    obtain ⟨hHok, _⟩ := B_pos_ok hposHi
    obtain ⟨hSok, hsLo_pos⟩ := B_pos_ok hposS
    have hIc_s : I_cos u s / u ^ 4 ≤ I_cos u sB.lbOf / u ^ 4 :=
      I_cos_antitone_s_pos hu_pos hsLo_pos (hs hSok)
    have hsLoB := Bmem_lowerBall_lbOf sB
    have huHiB := Bmem_upperBall_ubOf uHiB
    have humB : Bmem (uMonoB sB.lowerBall) (u_mono sB.lbOf) := by
      unfold uMonoB u_mono
      exact Bmem_div (Bmem_mul hsLoB Bmem_piBall)
        (Bmem_sqrt (Bmem_add Bmem_one (Bmem_sq hsLoB)))
    simp only [B.withStrict_eq]
    cases hcase1 : B.le uHiB.upperBall (uMonoB sB.lowerBall) <;> dsimp only [bsel]
    · set um := uMonoB sB.lowerBall
      set umLo := um.lowerBall
      cases hcase2 : B.le uLoB umLo <;> dsimp only [bsel]
      · cases hpu : B.pos uLoB.lowerBall <;> dsimp only [bsel]
        · exact BUb_badB _
        · have huLo_pos : 0 < uLoB.lowerBall.lbOf := (B_pos_ok hpu).2
          have hu_gt : uLoB.lowerBall.lbOf < u := by
            rw [(B.lowerBall_spec uLoB).2.1]; exact hlo hLok
          exact BUb_mono hIc_s (BUb_iCosSliceLoop hsLoB hsLo_pos nK 32 huLo_pos
            (Bmem_ubOf uLoB.lowerBall)
            hu_gt (by rw [(B.upperBall_spec uHiB).2.2]; exact hhi hHok))
      · cases hpum : B.pos umLo <;> dsimp only [bsel]
        · exact BUb_badB _
        · obtain ⟨hum_ok, hum_pos⟩ := B_pos_ok hpum
          have hum_le_um : umLo.lbOf ≤ u_mono sB.lbOf := by
            rw [(B.lowerBall_spec um).2.1]
            exact ((Bin_iff_Icc um _).mp (humB hum_ok)).1
          rcases le_or_gt u umLo.lbOf with hle | hgt
          · have hmono := (I_cos_div_pow_four_strictMonoOn hsLo_pos).monotoneOn
              ⟨hu_pos, hle.trans hum_le_um⟩ ⟨hum_pos, hum_le_um⟩ hle
            have hv0 := BUb_iCosPtUb (Bmem_lowerBall_lbOf um) hsLoB nK
            rw [← (B.lowerBall_spec um).2.1] at hv0
            have hkeep : ∀ (m : ℕ) (c b : B) (y : ℝ), BUb b y →
                BUb (iCosSliceLoop sB.lowerBall uHiB.upperBall nK m c b) y := by
              intro m
              induction m with
              | zero => intro c b y hb; unfold iCosSliceLoop; exact BUb_maxUb_left hb
              | succ k ihk =>
                intro c b y hb; unfold iCosSliceLoop
                cases B.le uHiB.upperBall c <;> dsimp only [bsel]
                · cases B.lt _ uHiB.upperBall <;> dsimp only [bsel]
                  · exact BUb_maxUb_left hb
                  · exact ihk _ _ _ (BUb_maxUb_left hb)
                · exact hb
            exact BUb_mono (hIc_s.trans hmono) (hkeep 32 umLo _ _ hv0)
          · exact BUb_mono hIc_s (BUb_iCosSliceLoop hsLoB hsLo_pos nK 32 hum_pos
              (Bmem_ubOf umLo)
              hgt (by rw [(B.upperBall_spec uHiB).2.2]; exact hhi hHok))
    · have hu_le_um : uHiB.ubOf ≤ u_mono sB.lbOf := B.le_sound hcase1 huHiB humB
      have hmono := (I_cos_div_pow_four_strictMonoOn hsLo_pos).monotoneOn
        ⟨hu_pos, (hhi hHok).trans hu_le_um⟩
        ⟨(B_pos_ok hposHi).2.trans_le (B_lbOf_le_ubOf uHiB), hu_le_um⟩
        (hhi hHok)
      exact BUb_mono (hIc_s.trans hmono) (BUb_iCosPtUb huHiB hsLoB nK)

/-! ## 4. Cubic-Tail `iCosCubicUb`, `mFreeUb`, and `aFreeUb` -/

private lemma BUb_iCosCubicLobeLoop {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    {u2B s2B sig2B vB invS2vB inv2v2B g0ScaleB g1ScaleB invU2B : B}
    (hu2 : Bmem u2B (u ^ 2)) (hs2 : Bmem s2B (s ^ 2)) (hsig2 : Bmem sig2B (1 + s ^ 2))
    (hv : Bmem vB (u / Real.sqrt (1 + s ^ 2)))
    (hinvS2v : Bmem invS2vB (1 / (Real.sqrt 2 * (u / Real.sqrt (1 + s ^ 2)))))
    (hinv2v2 : Bmem inv2v2B (1 / (2 * (u / Real.sqrt (1 + s ^ 2)) ^ 2)))
    (hg0 : Bmem g0ScaleB ((u / Real.sqrt (1 + s ^ 2)) * Real.sqrt (Real.pi / 2)))
    (hg1 : Bmem g1ScaleB ((u / Real.sqrt (1 + s ^ 2)) ^ 2))
    (hinvU2 : Bmem invU2B (1 / u ^ 2))
    (rem : ℕ) : ∀ (k : ℕ) (_hk : 1 ≤ k) (_hrem : 2 ≤ k + rem) {acc : B} {accR : ℝ},
      BUb acc accR →
      BUb (iCosCubicLobeLoop u2B s2B sig2B vB invS2vB inv2v2B g0ScaleB g1ScaleB invU2B k rem acc)
        (accR + ∫ τ in Ioi (((↑k : ℝ) - 1 / 2) * Real.pi),
          (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2)) := by
  induction rem with
  | zero =>
    intro k _ hrem acc accR hacc
    unfold iCosCubicLobeLoop
    exact BUb_add hacc (BUb_iCosCubicTailFrom (by omega) hu hs hs2 hsig2 hv hu2)
  | succ r ih =>
    intro k hk hrem acc accR hacc
    unfold iCosCubicLobeLoop
    refine BUb_bsel (fun hcut => ?_) (fun _ => ?_)
    · have hk2 : 2 ≤ k := by
        have h1 : 1 < k := Nat.blt_eq.mp (band_eq_true_iff.mp hcut).1
        omega
      exact BUb_add hacc (BUb_iCosCubicTailFrom hk2 hu hs hs2 hsig2 hv hu2)
    · have hsp := integral_Ioi_split_lobe (integrableOn_tau_cos hu hs 3) k hk
      have hlobe := BUb_evalOneLobe true hk hu hs hs2 hsig2 hv hinvS2v hinv2v2
        (by rw [if_pos rfl]; exact hg0)
        (by rw [if_pos rfl]; exact hg1) hinvU2 hu2
        (bsel (Nat.beq k 1) cosMultsK1 cosMultsK2)
      change BUb _ ((1 : ℝ) * ∫ τ in Ioc _ _, (1 / τ ^ 3) * _ * _) at hlobe
      rw [one_mul] at hlobe
      have hrec := ih (k + 1) (by omega) (by omega) (BUb_add hacc hlobe)
      refine BUb_mono (le_of_eq ?_) hrec
      rw [hsp]; ring

/-- Antitonicity of `I_cos_cubic` in `s > 0` and `width > 0`. -/
lemma I_cos_cubic_antitone_s {u s₁ s₂ width : ℝ} (hu : 0 < u) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂)
    (hw : 0 < width) :
    I_cos_cubic u s₂ width / u ^ 4 ≤ I_cos_cubic u s₁ width / u ^ 4 := by
  have hs₂ : 0 < s₂ := hs₁.trans_le h12
  rw [I_cos_cubic_div_pow_four_eq hu, I_cos_cubic_div_pow_four_eq hu]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_tau_cos hu hs₂ 3) (integrableOn_tau_cos hu hs₁ 3)
    measurableSet_Ioi fun τ hτ => ?_
  have hτ_pos : 0 < τ := lt_trans (by positivity : (0 : ℝ) < Real.pi / 2) hτ
  have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs₁.le h12 2
  have hexp : Real.exp (-(s₂ ^ 2 * τ ^ 2) / (2 * u ^ 2)) ≤
      Real.exp (-(s₁ ^ 2 * τ ^ 2) / (2 * u ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg τ]) (by positivity))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (div_nonneg zero_le_one (pow_nonneg hτ_pos.le 3)))
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- Soundness of `iCosCubicUb`: upper bound on `I_cos_cubic(u; s, width) / u⁴` for `0 < u ≤ δ`. -/
theorem BUb_iCosCubicUb {dB sB widthB : B} {u s width : ℝ}
    (hu_pos : 0 < u) (hd : BUb dB u) (hs : BLb sB s) (hw : BLb widthB width) (nK : ℕ) :
    BUb (iCosCubicUb dB sB widthB nK) (I_cos_cubic u s width / u ^ 4) := by
  unfold iCosCubicUb
  cases hcond : band (band (B.pos dB) (B.pos sB)) (band (B.pos widthB) (Nat.blt 0 nK)) <;>
    simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hpd, hps⟩ := band_eq_true_iff.mp h1
    obtain ⟨hpw, hnk⟩ := band_eq_true_iff.mp h2
    obtain ⟨hd_ok, hd_pos⟩ := B_pos_ok hpd
    obtain ⟨hs_ok, hs_pos⟩ := B_pos_ok hps
    obtain ⟨hw_ok, hw_pos⟩ := B_pos_ok hpw
    have hnk_pos : 0 < nK := by simpa [Nat.blt_eq] using hnk
    have hdHi_ge : u ≤ dB.ubOf := hd hd_ok
    have hdHi_pos : 0 < dB.ubOf := hu_pos.trans_le hdHi_ge
    have hsLo_le : sB.lbOf ≤ s := hs hs_ok
    have hwLo_le : widthB.lbOf ≤ width := hw hw_ok
    have h_step : I_cos_cubic u s width / u ^ 4 ≤
        I_cos_cubic dB.ubOf sB.lbOf widthB.lbOf / dB.ubOf ^ 4 := by
      have h1 := I_cos_cubic_antitone_s hu_pos hs_pos hsLo_le (hw_pos.trans_le hwLo_le)
      have h2 := I_cos_cubic_div_pow_four_mono hs_pos (hw_pos.trans_le hwLo_le) hu_pos hdHi_ge
      have h3 : I_cos_cubic dB.ubOf sB.lbOf width / dB.ubOf ^ 4 ≤
          I_cos_cubic dB.ubOf sB.lbOf widthB.lbOf / dB.ubOf ^ 4 := by
        rw [I_cos_cubic_div_pow_four_eq hdHi_pos, I_cos_cubic_div_pow_four_eq hdHi_pos]
        refine mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Ioi fun τ hτ =>
          mul_nonneg (mul_nonneg (div_nonneg zero_le_one (pow_nonneg
            ((by positivity : (0 : ℝ) < Real.pi / 2).trans hτ).le 3)) (Real.exp_pos _).le)
            (Real.rpow_nonneg (abs_nonneg _) _))
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hwLo_le Real.pi_pos.le)
      exact (h1.trans h2).trans h3
    simp only [B.withStrict_eq]
    have hdHiB := Bmem_upperBall_ubOf dB
    have hsLoB := Bmem_lowerBall_lbOf sB
    have hs2 := Bmem_sq hsLoB
    have hsig2 := Bmem_add Bmem_one hs2
    have hsig := Bmem_sqrt hsig2
    have hu2 := Bmem_sq hdHiB
    have hv := Bmem_div hdHiB hsig
    have hinvS2v : Bmem (B.inv (B.mul B.sqrt2Ball (B.div dB.upperBall (B.sqrt (B.add B.one (B.sq sB.lowerBall))))))
        (1 / (Real.sqrt 2 * (dB.ubOf / Real.sqrt (1 + sB.lbOf ^ 2)))) := by
      have h := Bmem_inv (Bmem_mul Bmem_sqrt2Ball hv); rwa [← one_div] at h
    have hinv2v2 : Bmem (B.inv (B.scalePow2 (B.sq (B.div dB.upperBall (B.sqrt (B.add B.one (B.sq sB.lowerBall))))) 1))
        (1 / (2 * (dB.ubOf / Real.sqrt (1 + sB.lbOf ^ 2)) ^ 2)) := by
      have h := Bmem_inv (Bmem_double (Bmem_sq hv)); rwa [← one_div] at h
    have hg0 := Bmem_mul hv Bmem_sqrtPiDiv2B
    have hg1 := Bmem_sq hv
    have hinvU2 : Bmem (B.inv (B.sq dB.upperBall)) (1 / dB.ubOf ^ 2) := by
      have h := Bmem_inv hu2; rwa [← one_div] at h
    have hloop := BUb_iCosCubicLobeLoop hdHi_pos hs_pos hu2 hs2 hsig2 hv hinvS2v hinv2v2
      hg0 hg1 hinvU2 nK 1 le_rfl (by omega) (BUb_of_Bmem Bmem_zero)
    have hbase : ((↑(1 : ℕ) : ℝ) - 1 / 2) * Real.pi = Real.pi / 2 := by norm_num; ring
    rw [zero_add, hbase] at hloop
    have hpref : Bmem (B.div B.four (B.mul B.piBall widthB)) (4 / (Real.pi * widthB.lbOf)) :=
      Bmem_div Bmem_four (Bmem_mul Bmem_piBall (Bmem_lbOf widthB))
    refine BUb_mono h_step (BUb_upperBall (fun hok => ?_))
    obtain ⟨_, htot_ok⟩ := B_mul_ok_parts hok
    rw [I_cos_cubic_div_pow_four_eq hdHi_pos]
    exact (mul_le_mul_of_nonneg_left (hloop htot_ok) (by positivity)).trans
      ((Bin_iff_Icc _ _).mp (Bmem_mul hpref (Bmem_ubOf _) hok)).2

/-- Soundness of `mFreeUb dB sB nK`: upper bound on `g_fk u s = (I_body u s + I_cos u s) / u⁴`
for ALL `u ∈ (0, δ]`. -/
theorem BUb_mFreeUb {dB sB : B} {u s : ℝ}
    (hu_pos : 0 < u) (hd : BUb dB u) (hs : BLb sB s) (nK : ℕ) :
    BUb (mFreeUb dB sB nK) (g_fk u s) := by
  have heq : g_fk u s = I_body u s / u ^ 4 + I_cos u s / u ^ 4 := by
    unfold g_fk; ring
  rw [heq]
  unfold mFreeUb
  exact BUb_upperBall (BUb_add (BUb_iBodyUb5 hu_pos hd hs)
    (BUb_iCosIntervalUb hu_pos (fun _ => by
      have hz := (B.zero_exact).2.1; linarith) hd hs nK))

/-- Even version of `mFreeUb` for `u ≠ 0` with `|u| ≤ dB.ubOf`. -/
theorem BUb_mFreeUb_abs {dB sB : B} {u s : ℝ}
    (hu : u ≠ 0) (hd : BUb dB |u|) (hs : BLb sB s) (nK : ℕ) :
    BUb (mFreeUb dB sB nK) (g_fk u s) := by
  have heven : g_fk |u| s = g_fk u s := by
    rcases lt_or_gt_of_ne hu with h | h
    · rw [abs_of_neg h]
      unfold g_fk
      have he4 : (-u) ^ 4 = u ^ 4 := by ring
      rw [I_body_even, I_cos_even, he4]
    · rw [abs_of_pos h]
  rw [← heven]
  exact BUb_mFreeUb (abs_pos.mpr hu) hd hs nK

/-- Soundness of `aFreeUb dB sB`: upper bound on `A_free δ s` when `δ ≤ dB.ubOf` and `sB` holds `s`. -/
theorem BUb_aFreeUb {dB sB : B} {δ s : ℝ}
    (hδ_pos : 0 < δ) (hd : BUb dB δ) (hs : Bmem sB s) :
    BUb (aFreeUb dB sB) (A_free δ s) := by
  unfold aFreeUb
  refine BUb_bsel (fun hcond => ?_) (fun _ => BUb_badB _)
  · obtain ⟨hpd, hnnS⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hd_ok, _⟩ := B_pos_ok hpd
    have _hs_nn : 0 ≤ s := B.nonneg_sound hnnS hs
    have hδ_le : δ ≤ dB.ubOf := hd hd_ok
    have hd_pos : 0 < dB.ubOf := hδ_pos.trans_le hδ_le
    rw [B.withStrict_eq, B.withStrict_eq]
    have hsig2 : Bmem (B.add B.one (B.sq sB)) (1 + s ^ 2) := Bmem_add Bmem_one (Bmem_sq hs)
    have hsq := Bmem_mul Bmem_sqrt2DivPiBall (Bmem_sub (Bmem_sqrt hsig2) Bmem_one)
    have htcut : Bmem (B.div B.halfPiBall dB.upperBall) (Real.pi / (2 * dB.ubOf)) := by
      have h := Bmem_div Bmem_halfPiBall (Bmem_upperBall_ubOf dB)
      rwa [show Real.pi / 2 / dB.ubOf = Real.pi / (2 * dB.ubOf) by ring] at h
    have hiexp_le : I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) ≤
        I_exp (Real.pi / (2 * dB.ubOf)) (1 + s ^ 2) := by
      refine I_exp_antitone_left (by positivity) ?_ (by positivity)
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    unfold A_free a0
    refine BUb_upperBall (BUb_add (BUb_of_Bmem hsq)
      (BUb_double' (BUb_mono hiexp_le (BUb_iExpUb htcut hsig2))))

end YuQ9.Cert.FourierSound


