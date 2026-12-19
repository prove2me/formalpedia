-- Prove2me | Definitions.hex_8a.hex_63.Def_YuQ9_Cert_FourierSound
-- name    : YuQ9_Cert_FourierSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T17:00:22.963662+00:00
-- url     : https://prove2.me/theorems/8a63f438-5320-50f3-8c91-db2102c314c2
-- title:
--   YuQ9.Cert.FourierSound: verbatim lift of upstream YuQ9/Cert/FourierSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/FourierSound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 30 public constants. The header carries only the provider cards the body actually needs, and the whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_f4.hex_8e.Def_YuQ9_Cert_FourierSoundGrid
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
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
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.Inversion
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
import Mathlib.Analysis.Normed.Group.AddCircle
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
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
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Different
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
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PowerSeries.WellKnown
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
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

Master Soundness & Downstream Adapter Module for the Pure-`Init` Fourier Engine Checker
(`YuQ9.Cert.FourierEval`).

Exports:
- `toFourierSection` : lifts any `YuQ9.Base97.SectionLaw ι` satisfying fiber monotonicity
  `∀ i, |fc S.d {i}| ≤ fc S.c {i}` to a `YuQ9.Fourier.FourierSection ι`.
- `checkFourierCut_sound` : top-level soundness on `SectionLaw ι` for any `FourierCutCert`
  (pure `W₁(d)` rows `98, 115, 116` and coupled `m · W₁(d) - 2 S₄(c)` rows `117, 118..132`,
  covering ALL tilt modes `w1d_tilt ∈ {0, 1, 2, 3, 4}`).
- `checkFourierExcl_sound` : top-level soundness on `SectionLaw ι` for any `FourierExclCert`
  (`fourier_w1d` box exclusion).
- `checkFourierCut_sound_cube` / `checkFourierExcl_sound_cube` : direct cube-level wrappers
  for balanced monotone Boolean functions `g : (Option ι → Bool) → ℝ`.
- Reflection-invariant `auxCut` row adapters (`row98AuxCut`, `row115AuxCut`, `row116AuxCut`,
  `row117AuxCut`, `coupled115AuxCut`, `coupled98AuxCut`, `coupled116AuxCut`) directly
  compatible with `YuQ9.Cert.Base97Sound.sectionLeafDual_strict_neg`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier YuQ9.Base97 QStab

/-! ## 1. `SectionLaw` ↔ `FourierSection` Bridge -/

/-- Lift a `YuQ9.Base97.SectionLaw ι` with fiber monotonicity `∀ i, |d̂({i})| ≤ ĉ({i})`
to a `YuQ9.Fourier.FourierSection ι` (with definitional equality on `c, d, β, v, Y, S4c`). -/
noncomputable def toFourierSection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    FourierSection ι where
  c := S.c
  d := S.d
  hc_vals := S.hc_vals
  hd_vals := S.hd_vals
  hcd := S.hcd
  hc_bal := S.hc_bal
  hfib_mono := hmono
  hmax_coord := fun i => (le_abs_self _).trans (S.hc_fc_le i)

lemma toFourierSection_β {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).β = S.β := rfl

lemma toFourierSection_v {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).v = S.v := rfl

lemma toFourierSection_S4c {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).S4c = S.s2 := rfl

lemma toFourierSection_Y {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).Y = S.Y := rfl

/-! ## 2. Headline Soundness Theorems (`SectionLaw` & Balanced Monotone Cube) -/

/-- **Headline `FourierCutCert` Soundness on `SectionLaw ι`!**
If the pure-`Init` checker `checkFourierCut cert = true`, then for EVERY `SectionLaw ι`
with `∀ i, |fc S.d {i}| ≤ fc S.c {i}` inside `[cert.bLo, cert.bHi] × [cert.vLo, cert.vHi]`:
- If `cert.obj = .w1d`:
  `W₁(d) + gB * (S.β - bLo) + gV * (S.v - vLo) ≤ uGlob`.
- If `cert.obj = .coupled mQ`:
  `mQ * W₁(d) - 2 * S.s2 + gB * (S.β - bLo) + gV * (S.v - vLo) ≤ uGlob`. -/
theorem checkFourierCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {cert : FourierCutCert}
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    match cert.obj with
    | .w1d => (∑ i : ι, fc S.d {i} ^ 2) +
        ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob
    | .coupled mQ => ratReal mQ * (∑ i : ι, fc S.d {i} ^ 2) - 2 * S.s2 +
        ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob :=
  checkFourierCut_sound_section (toFourierSection S hmono) hBlo hBhi hVlo hVhi hchk

/-- **Headline `FourierExclCert` Soundness on `SectionLaw ι` (`fourier_w1d` box exclusion)!**
If the pure-`Init` checker `checkFourierExcl cert = true`, NO `SectionLaw ι` with
`∀ i, |fc S.d {i}| ≤ fc S.c {i}` exists inside `[cert.bLo, cert.bHi] × [cert.vLo, cert.vHi]`. -/
theorem checkFourierExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {cert : FourierExclCert}
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierExcl cert = true) : False :=
  checkFourierExcl_sound_section (toFourierSection S hmono) hBlo hBhi hVlo hVhi hchk

/-- Cube-level wrapper for `checkFourierCut` on any balanced monotone Boolean function
`g : (Option ι → Bool) → ℝ` with maximal level-1 coordinate at `none`. -/
theorem checkFourierCut_sound_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Option ι → Bool) → ℝ)
    (hbal : E g = 0) (hbool : IsBoolean g) (hmono : Monotone g)
    (hmax : ∀ i : ι, fc g {some i} ≤ fc g {none})
    {cert : FourierCutCert}
    (S := FourierSection.ofBalancedMonotone g hbal hbool hmono hmax)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    match cert.obj with
    | .w1d => S.W1d + ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob
    | .coupled mQ => ratReal mQ * S.W1d - 2 * S.S4c +
        ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob :=
  checkFourierCut_sound_section S hBlo hBhi hVlo hVhi hchk

/-- Cube-level wrapper for `checkFourierExcl` on any balanced monotone Boolean function
`g : (Option ι → Bool) → ℝ` with maximal level-1 coordinate at `none`. -/
theorem checkFourierExcl_sound_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Option ι → Bool) → ℝ)
    (hbal : E g = 0) (hbool : IsBoolean g) (hmono : Monotone g)
    (hmax : ∀ i : ι, fc g {some i} ≤ fc g {none})
    {cert : FourierExclCert}
    (S := FourierSection.ofBalancedMonotone g hbal hbool hmono hmax)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierExcl cert = true) : False :=
  checkFourierExcl_sound_section S hBlo hBhi hVlo hVhi hchk

/-! ## 3. Reflection-Invariant `auxCut` Row Adapters (`98, 115, 116, 117, 118..132`)

Directly compatible with `Base97Sound.sectionLeafDual_strict_neg`'s `auxCuts` parameter:
every row is a pair `(fn, rhs) : (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ` evaluated at
`(c, d, a, b, y) = (S.c z, S.d z, S.a r z, S.b r z, S.Y z)`, satisfying
`fn (-c) d (-a) b (-y) = fn c d a b y` and `E[fn ...] ≤ rhs`. -/

/-- Row 98 tilted `b²` auxiliary cut (`cert.obj = .w1d`). -/
noncomputable def row98AuxCut (r₀ : ℝ) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi; let vLo := ratReal cert.vLo
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ b y =>
      b ^ 2 - ((1 - r₀ ^ 4) * (bLo + bHi) + r₀ ^ 4) * d +
        (r₀ ^ 2 - r₀ ^ 4) * (gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 4) * (bLo * bHi) + (r₀ ^ 2 - r₀ ^ 4) * (u + gB * bLo + gV * vLo))

theorem row98AuxCut_refl (r₀ : ℝ) (cert : FourierCutCert) (c d a b y : ℝ) :
    (row98AuxCut r₀ cert).1 (-c) d (-a) b (-y) = (row98AuxCut r₀ cert).1 c d a b y := by
  dsimp only [row98AuxCut]; ring

theorem row98AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {cert : FourierCutCert} (hobj : cert.obj = .w1d)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row98AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (row98AuxCut r₀ cert).2 := by
  have hw := checkFourierCut_sound_section (toFourierSection S hmono) hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hw
  exact (toFourierSection S hmono).row98_tilted hr0 hrr0 hr01 hBlo hBhi hw

/-- Row 115 tilted `b² - r₀² d b` auxiliary cut (`cert.obj = .w1d`). -/
noncomputable def row115AuxCut (r₀ : ℝ) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi; let vLo := ratReal cert.vLo
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ b y =>
      (b ^ 2 - r₀ ^ 2 * (d * b)) - (1 - r₀ ^ 2) * (bLo + bHi) * d +
        r₀ ^ 2 * (1 - r₀) * (gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + r₀ ^ 2 * (1 - r₀) * (u + gB * bLo + gV * vLo))

theorem row115AuxCut_refl (r₀ : ℝ) (cert : FourierCutCert) (c d a b y : ℝ) :
    (row115AuxCut r₀ cert).1 (-c) d (-a) b (-y) = (row115AuxCut r₀ cert).1 c d a b y := by
  dsimp only [row115AuxCut]; ring

theorem row115AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {cert : FourierCutCert} (hobj : cert.obj = .w1d)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row115AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (row115AuxCut r₀ cert).2 := by
  let FS := toFourierSection S hmono
  have hw := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hw
  have h115 := FS.row115_b_sq_sub_r02_db hr0 hrr0 hr01
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have h1r2 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith
  have hcoef_nn : 0 ≤ r₀ ^ 2 * (1 - r₀) := mul_nonneg (sq_nonneg r₀) (by linarith)
  have hβ2 : FS.β ^ 2 ≤ (ratReal cert.bLo + ratReal cert.bHi) * FS.β -
      ratReal cert.bLo * ratReal cert.bHi := by
    have : FS.β = S.β := rfl
    nlinarith [mul_nonneg (sub_nonneg.mpr hBlo) (sub_nonneg.mpr hBhi)]
  have hY2 : E (fun z => FS.Y z ^ 2) = FS.v := E_radSum_pow_two FS.a
  have hrew : (fun z => (row115AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
      fun z => (T r FS.d z ^ 2 - r₀ ^ 2 * (FS.d z * T r FS.d z)) +
        (-(1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) +
          r₀ ^ 2 * (1 - r₀) * ratReal cert.gB) * FS.d z +
        (r₀ ^ 2 * (1 - r₀) * ratReal cert.gV) * FS.Y z ^ 2 := funext fun z => by
    have hb_eq : S.b r z = T r FS.d z := rfl
    have hd_eq : S.d z = FS.d z := rfl
    have hy_eq : S.Y z = FS.Y z := rfl
    dsimp only [row115AuxCut]; rw [hb_eq, hd_eq, hy_eq]; ring
  rw [hrew, E_add, E_add, E_smul, E_smul, hY2]
  change E (fun z => T r FS.d z ^ 2 - r₀ ^ 2 * (FS.d z * T r FS.d z)) +
      (-(1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) +
        r₀ ^ 2 * (1 - r₀) * ratReal cert.gB) * FS.β +
      (r₀ ^ 2 * (1 - r₀) * ratReal cert.gV) * FS.v ≤ _
  dsimp only [row115AuxCut]
  nlinarith

/-- Row 116 tilted `d b` auxiliary cut (`cert.obj = .w1d`). -/
noncomputable def row116AuxCut (r₀ : ℝ) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi; let vLo := ratReal cert.vLo
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ b y =>
      d * b - ((1 - r₀ ^ 2) * (bLo + bHi) + r₀ ^ 2) * d +
        (r₀ - r₀ ^ 2) * (gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + (r₀ - r₀ ^ 2) * (u + gB * bLo + gV * vLo))

theorem row116AuxCut_refl (r₀ : ℝ) (cert : FourierCutCert) (c d a b y : ℝ) :
    (row116AuxCut r₀ cert).1 (-c) d (-a) b (-y) = (row116AuxCut r₀ cert).1 c d a b y := by
  dsimp only [row116AuxCut]; ring

theorem row116AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {cert : FourierCutCert} (hobj : cert.obj = .w1d)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row116AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (row116AuxCut r₀ cert).2 := by
  let FS := toFourierSection S hmono
  have hw := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hw
  have h116 := FS.row116_db hr0 hrr0 hr01
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have h1r2 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith
  have hcoef_nn : 0 ≤ r₀ - r₀ ^ 2 := by nlinarith
  have hβ2 : FS.β ^ 2 ≤ (ratReal cert.bLo + ratReal cert.bHi) * FS.β -
      ratReal cert.bLo * ratReal cert.bHi := by
    have : FS.β = S.β := rfl
    nlinarith [mul_nonneg (sub_nonneg.mpr hBlo) (sub_nonneg.mpr hBhi)]
  have hY2 : E (fun z => FS.Y z ^ 2) = FS.v := E_radSum_pow_two FS.a
  have hrew : (fun z => (row116AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
      fun z => FS.d z * T r FS.d z +
        (-((1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) + r₀ ^ 2) +
          (r₀ - r₀ ^ 2) * ratReal cert.gB) * FS.d z +
        ((r₀ - r₀ ^ 2) * ratReal cert.gV) * FS.Y z ^ 2 := funext fun z => by
    have hb_eq : S.b r z = T r FS.d z := rfl
    have hd_eq : S.d z = FS.d z := rfl
    have hy_eq : S.Y z = FS.Y z := rfl
    dsimp only [row116AuxCut]; rw [hb_eq, hd_eq, hy_eq]; ring
  rw [hrew, E_add, E_add, E_smul, E_smul, hY2]
  change E (fun z => FS.d z * T r FS.d z) +
      (-((1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) + r₀ ^ 2) +
        (r₀ - r₀ ^ 2) * ratReal cert.gB) * FS.β +
      ((r₀ - r₀ ^ 2) * ratReal cert.gV) * FS.v ≤ _
  dsimp only [row116AuxCut]
  nlinarith

/-- Row 117 tilted `E[Y⁴]` auxiliary cut (`cert.obj = .coupled mQ` with `ratReal mQ = 0`). -/
noncomputable def row117AuxCut (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ _ y => y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2,
    -3 * vLo * vHi + u + gB * bLo + gV * vLo)

theorem row117AuxCut_refl (cert : FourierCutCert) (c d a b y : ℝ) :
    (row117AuxCut cert).1 (-c) d (-a) b (-y) = (row117AuxCut cert).1 c d a b y := by
  dsimp only [row117AuxCut]; ring

theorem row117AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {cert : FourierCutCert} {mQ : QPair} (hobj : cert.obj = .coupled mQ) (hm0 : ratReal mQ = 0)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row117AuxCut cert).1 (S.c z) (S.d z) (S.a 0 z) (S.b 0 z) (S.Y z)) ≤
      (row117AuxCut cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  dsimp only at hc
  rw [hm0, zero_mul, zero_sub] at hc
  have hd0 : -ratReal cert.uGlob + ratReal cert.gB * (FS.β - ratReal cert.bLo) +
      ratReal cert.gV * (FS.v - ratReal cert.vLo) ≤ 2 * FS.S4c := by linarith
  have h117 := FS.row117_EY4 hVlo hVhi hd0
  have hfn : (fun z => (row117AuxCut cert).1 (S.c z) (S.d z) (S.a 0 z) (S.b 0 z) (S.Y z)) =
      fun z => FS.Y z ^ 4 - 3 * (ratReal cert.vLo + ratReal cert.vHi) * FS.Y z ^ 2 +
        ratReal cert.gB * FS.d z + ratReal cert.gV * FS.Y z ^ 2 := rfl
  rw [hfn]; dsimp only [row117AuxCut]
  simpa [sub_neg_eq_add] using h117

/-- Rows 118–132 coupled substitution into Row 115 (`cert.obj = .coupled mQ`, `ratReal mQ > 0`). -/
noncomputable def coupled115AuxCut (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi
  let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  let α := r₀ ^ 2 * (1 - r₀) / ratReal mQ
  (fun _ d _ b y =>
      (b ^ 2 - r₀ ^ 2 * (d * b)) - (1 - r₀ ^ 2) * (bLo + bHi) * d +
        α * (y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + α * (u - 3 * vLo * vHi + gB * bLo + gV * vLo))

theorem coupled115AuxCut_refl (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) (c d a b y : ℝ) :
    (coupled115AuxCut r₀ mQ cert).1 (-c) d (-a) b (-y) =
      (coupled115AuxCut r₀ mQ cert).1 c d a b y := by
  dsimp only [coupled115AuxCut]; ring

theorem coupled115AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {mQ : QPair} (hm_pos : 0 < ratReal mQ)
    {cert : FourierCutCert} (hobj : cert.obj = .coupled mQ)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (coupled115AuxCut r₀ mQ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (coupled115AuxCut r₀ mQ cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  exact FS.rows118_132_coupled_115 hr0 hrr0 hr01 hm_pos hBlo hBhi hVlo hVhi hc

/-- Rows 118–132 coupled substitution into Row 98 (`cert.obj = .coupled mQ`, `ratReal mQ > 0`). -/
noncomputable def coupled98AuxCut (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi
  let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  let α := (r₀ ^ 2 - r₀ ^ 4) / ratReal mQ
  (fun _ d _ b y =>
      b ^ 2 - ((1 - r₀ ^ 4) * (bLo + bHi) + r₀ ^ 4) * d +
        α * (y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 4) * (bLo * bHi) + α * (u - 3 * vLo * vHi + gB * bLo + gV * vLo))

theorem coupled98AuxCut_refl (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) (c d a b y : ℝ) :
    (coupled98AuxCut r₀ mQ cert).1 (-c) d (-a) b (-y) =
      (coupled98AuxCut r₀ mQ cert).1 c d a b y := by
  dsimp only [coupled98AuxCut]; ring

theorem coupled98AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {mQ : QPair} (hm_pos : 0 < ratReal mQ)
    {cert : FourierCutCert} (hobj : cert.obj = .coupled mQ)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (coupled98AuxCut r₀ mQ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (coupled98AuxCut r₀ mQ cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  exact FS.rows118_132_coupled_98 hr0 hrr0 hr01 hm_pos hBlo hBhi hVlo hVhi hc

/-- Rows 118–132 coupled substitution into Row 116 (`cert.obj = .coupled mQ`, `ratReal mQ > 0`). -/
noncomputable def coupled116AuxCut (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi
  let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  let α := (r₀ - r₀ ^ 2) / ratReal mQ
  (fun _ d _ b y =>
      d * b - ((1 - r₀ ^ 2) * (bLo + bHi) + r₀ ^ 2) * d +
        α * (y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + α * (u - 3 * vLo * vHi + gB * bLo + gV * vLo))

theorem coupled116AuxCut_refl (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) (c d a b y : ℝ) :
    (coupled116AuxCut r₀ mQ cert).1 (-c) d (-a) b (-y) =
      (coupled116AuxCut r₀ mQ cert).1 c d a b y := by
  dsimp only [coupled116AuxCut]; ring

theorem coupled116AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {mQ : QPair} (hm_pos : 0 < ratReal mQ)
    {cert : FourierCutCert} (hobj : cert.obj = .coupled mQ)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (coupled116AuxCut r₀ mQ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (coupled116AuxCut r₀ mQ cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  exact FS.rows118_132_coupled_116 hr0 hrr0 hr01 hm_pos hBlo hBhi hVlo hVhi hc

end YuQ9.Cert.FourierSound


