-- Prove2me | Definitions.hex_31.hex_f2.Def_YuQ9_Cert_Poly3DTruncSound
-- name    : YuQ9_Cert_Poly3DTruncSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T15:43:34.701672+00:00
-- url     : https://prove2.me/theorems/31f23930-4ec7-5ca8-b1e6-cfe9f80df433
-- title:
--   YuQ9.Cert.Poly3DTruncSound: verbatim lift of upstream YuQ9/Cert/Poly3DTruncSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Poly3DTruncSound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 14 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_02.hex_15.Def_YuQ9_Cert_Poly3DPolySound
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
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
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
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
import Mathlib.Algebra.Order.Round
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
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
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
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Affine.AddTorsor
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
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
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
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Northcott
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
import Mathlib.RingTheory.Algebraic.Integral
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.FractionRing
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
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DTruncSound`: Minorant Folding, Outward `trunc48` & `evalTruncPacked` Soundness

Proves:
1. Global hinge / `ep3` / `rhc` minorant folding (`foldHinges_sound`, `foldRhcs_sound`,
   `foldEp3s_sound`).
2. Outward `2^(-T)` truncation (`truncF2D_spec`, `buildTruncYPart_sound`).
3. Lifting `evalTruncPacked` into `Vec13P` (`evalTruncPacked_sound`).
-/

namespace YuQ9.Cert.Poly3D

open MvPolynomial Finset

/-! ## Section 1: Global Minorant Folding (`foldHinges`, `foldRhcs`, `foldEp3s`) -/

lemma hinge_minorant {θ w L : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : 0 ≤ w) :
    w * θ * L ≤ w * max 0 L := by
  have h1 : θ * L ≤ max 0 L := by
    rcases le_total 0 L with hL | hL
    · rw [max_eq_right hL]; nlinarith
    · rw [max_eq_left hL]; nlinarith
  nlinarith

lemma ep3_minorant {θ w y t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : 0 ≤ w) :
    w * θ * (y - t) ^ 3 ≤ w * (max 0 (y - t)) ^ 3 := by
  have h1 : θ * (y - t) ^ 3 ≤ (max 0 (y - t)) ^ 3 := by
    rcases le_total 0 (y - t) with h | h
    · rw [max_eq_right h]; have : 0 ≤ (y - t) ^ 3 := by positivity
      nlinarith
    · rw [max_eq_left h]
      have : (y - t) ^ 3 ≤ 0 := by
        have h2 : 0 ≤ (y - t) ^ 2 := sq_nonneg _
        nlinarith
      nlinarith
  nlinarith

lemma rhc_minorant_pos {s w R : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (hR : 0 ≤ R + s ^ 2) :
    -w * (R + s ^ 2) / (2 * s) ≤ -w * Real.sqrt R := by
  have hsqrt : Real.sqrt R ≤ (R + s ^ 2) / (2 * s) := by
    rcases le_total 0 R with h0 | h0
    · have hsq : 0 ≤ (Real.sqrt R - s) ^ 2 := sq_nonneg _
      have hsr : Real.sqrt R ^ 2 = R := Real.sq_sqrt h0
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    · rw [Real.sqrt_eq_zero_of_nonpos h0]
      exact div_nonneg hR (by linarith)
  have h1 : w * Real.sqrt R ≤ w * ((R + s ^ 2) / (2 * s)) := mul_le_mul_of_nonneg_left hsqrt hw
  linarith [show -w * (R + s ^ 2) / (2 * s) = -(w * ((R + s ^ 2) / (2 * s))) by ring]

lemma foldHinges_sound {F0 : Poly2DInt} {den0 : ℕ} (hd0 : 0 < den0) (hF0 : degLe2D F0 8)
    {hinges : List HingeSpec} {thetaDen : ℕ} {thetaH : List ℕ} {F1 : Poly2DInt} {d1 : ℕ}
    (h : foldHinges F0 den0 hinges thetaDen thetaH = some (F1, d1)) :
    0 < d1 ∧ degLe2D F1 8 ∧
    ∀ a b : ℝ, evalPoly2D F1 a b / (d1 : ℝ) ≤ evalPoly2D F0 a b / (den0 : ℝ) + evalHinges hinges a b := by
  unfold foldHinges at h
  by_cases htd0 : Nat.beq thetaDen 0 = true
  · rw [if_pos htd0] at h; exact absurd h (by simp)
  · rw [if_neg htd0] at h
    have htd : 0 < thetaDen := by
      have := nat_ne_of_beq_ne_true htd0; omega
    have hgo : ∀ (hs : List HingeSpec) (ths : List ℕ) (F : Poly2DInt) (d : ℕ),
        0 < d → degLe2D F 8 →
        foldHinges.go thetaDen hs ths F d = some (F1, d1) →
        0 < d1 ∧ degLe2D F1 8 ∧
        ∀ a b : ℝ, evalPoly2D F1 a b / (d1 : ℝ) ≤ evalPoly2D F a b / (d : ℝ) + evalHinges hs a b := by
      intro hs
      induction hs with
      | nil =>
        intro ths F d hd hF hg
        cases ths with
        | nil =>
          simp only [foldHinges.go, Option.some.injEq, Prod.mk.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          exact ⟨hd, hF, fun a b => by simp [evalHinges]⟩
        | cons _ _ => simp [foldHinges.go] at hg
      | cons hi hs ih =>
        intro ths F d hd hF hg
        cases ths with
        | nil => simp [foldHinges.go] at hg
        | cons th ths =>
          unfold foldHinges.go at hg
          by_cases hbad : (Nat.beq hi.wDen 0 || Nat.blt thetaDen th) = true
          · rw [if_pos hbad] at hg; exact absurd hg (by simp)
          · rw [if_neg hbad] at hg
            by_cases hskip : (Nat.beq th 0 || Nat.beq hi.wNum 0) = true
            · rw [if_pos hskip] at hg
              obtain ⟨hd1, hF1, hle⟩ := ih ths F d hd hF hg
              refine ⟨hd1, hF1, fun a b => (hle a b).trans ?_⟩
              simp only [evalHinges, List.map_cons, List.sum_cons]
              have hterm : 0 ≤ ((hi.wNum : ℝ) / (hi.wDen : ℝ)) * max 0 (evalLineI hi.line a b) := by
                have h1 : (0 : ℝ) ≤ (hi.wNum : ℝ) / (hi.wDen : ℝ) := by positivity
                exact mul_nonneg h1 (le_max_left 0 _)
              linarith
            rw [if_neg hskip] at hg
            have hnb : ¬(Nat.beq hi.wDen 0 = true) ∧ ¬(Nat.blt thetaDen th = true) := by
              simpa [Bool.or_eq_true, not_or] using hbad
            have hwd : 0 < hi.wDen := by
              have := nat_ne_of_beq_ne_true hnb.1; omega
            have hthle : th ≤ thetaDen := by
              have : ¬(thetaDen < th) := by simpa [Nat.blt_eq] using hnb.2
              omega
            set dh := Nat.mul hi.wDen thetaDen
            have hdh : 0 < dh := Nat.mul_pos hwd htd
            set g := Nat.gcd d dh
            have hgpos : 0 < g := Nat.gcd_pos_of_pos_left dh hd
            have hgd : g ∣ d := Nat.gcd_dvd_left d dh
            have hgdh : g ∣ dh := Nat.gcd_dvd_right d dh
            set sF := Nat.div dh g
            set sH := Nat.div d g
            have hsFpos : 0 < sF := Nat.div_pos (Nat.le_of_dvd hdh hgdh) hgpos
            set d' := Nat.mul d sF
            have hd' : 0 < d' := Nat.mul_pos hd hsFpos
            have hd'_eq : d * sF = dh * sH := by
              have h1 : g * sF = dh := Nat.mul_div_cancel' hgdh
              have h2 : g * sH = d := Nat.mul_div_cancel' hgd
              have h3 : g * (d * sF) = g * (dh * sH) := by
                calc g * (d * sF) = d * (g * sF) := by ring
                  _ = d * dh := by rw [h1]
                  _ = dh * (g * sH) := by rw [h2]; ring
                  _ = g * (dh * sH) := by ring
              exact Nat.eq_of_mul_eq_mul_left hgpos h3
            have hdeg4 : degLe2D
                (addMonom2D (addMonom2D (addMonom2D
                  (if Nat.beq sF 1 then F else scale2D (Int.ofNat sF) F)
                  0 0 (Int.mul (Int.ofNat (Nat.mul (Nat.mul hi.wNum th) sH)) hi.line.c0))
                  1 0 (Int.mul (Int.ofNat (Nat.mul (Nat.mul hi.wNum th) sH)) hi.line.ca))
                  0 1 (Int.mul (Int.ofNat (Nat.mul (Nat.mul hi.wNum th) sH)) hi.line.cb)) 8 := by
              intro ia ib hgt
              have h01 : ¬(ia = 0 ∧ ib = 1) := by omega
              have h10 : ¬(ia = 1 ∧ ib = 0) := by omega
              have h00 : ¬(ia = 0 ∧ ib = 0) := by omega
              rw [get2D_addMonom2D, if_neg h01, add_zero,
                get2D_addMonom2D, if_neg h10, add_zero,
                get2D_addMonom2D, if_neg h00, add_zero]
              split_ifs
              · exact hF ia ib hgt
              · rw [get2D_scale2D, hF ia ib hgt]; ring
            obtain ⟨hd1, hF1, hle⟩ := ih ths _ d' hd' hdeg4 hg
            refine ⟨hd1, hF1, fun a b => (hle a b).trans ?_⟩
            have hF1_ev : evalPoly2D (if Nat.beq sF 1 then F else scale2D (Int.ofNat sF) F) a b =
                (sF : ℝ) * evalPoly2D F a b := by
              split_ifs with hs1
              · have hsF1 : sF = 1 := Nat.eq_of_beq_eq_true hs1; rw [hsF1]; simp
              · rw [evalPoly2D_scale2D]; rfl
            have hF4_ev : evalPoly2D
                (addMonom2D (addMonom2D (addMonom2D
                  (if Nat.beq sF 1 then F else scale2D (Int.ofNat sF) F)
                  0 0 (Int.mul (Int.ofNat (Nat.mul (Nat.mul hi.wNum th) sH)) hi.line.c0))
                  1 0 (Int.mul (Int.ofNat (Nat.mul (Nat.mul hi.wNum th) sH)) hi.line.ca))
                  0 1 (Int.mul (Int.ofNat (Nat.mul (Nat.mul hi.wNum th) sH)) hi.line.cb)) a b / (d' : ℝ) =
                evalPoly2D F a b / (d : ℝ) +
                ((hi.wNum : ℝ) / (hi.wDen : ℝ)) * ((th : ℝ) / (thetaDen : ℝ)) * evalLineI hi.line a b := by
              rw [evalPoly2D_addMonom2D, evalPoly2D_addMonom2D, evalPoly2D_addMonom2D, hF1_ev]
              simp only [pow_zero, pow_one, mul_one, evalLineI,
                int_mul_eq, nat_mul_eq, Int.ofNat_eq_natCast]
              have hdR : (d : ℝ) ≠ 0 := by positivity
              have hsFR : (sF : ℝ) ≠ 0 := by positivity
              have hwdR : (hi.wDen : ℝ) ≠ 0 := by positivity
              have htdR : (thetaDen : ℝ) ≠ 0 := by positivity
              have hd'R : (d' : ℝ) = (d : ℝ) * (sF : ℝ) := by exact_mod_cast rfl
              have hcross : (d' : ℝ) = (hi.wDen : ℝ) * (thetaDen : ℝ) * (sH : ℝ) := by
                rw [hd'R]; exact_mod_cast hd'_eq
              have hsplit : (((sF : ℝ) * evalPoly2D F a b +
                  ((hi.wNum : ℝ) * (th : ℝ) * (sH : ℝ)) * (hi.line.c0 : ℝ) +
                  ((hi.wNum : ℝ) * (th : ℝ) * (sH : ℝ)) * (hi.line.ca : ℝ) * a +
                  ((hi.wNum : ℝ) * (th : ℝ) * (sH : ℝ)) * (hi.line.cb : ℝ) * b) / (d' : ℝ)) =
                  ((sF : ℝ) * evalPoly2D F a b) / ((d : ℝ) * (sF : ℝ)) +
                  (((hi.wNum : ℝ) * (th : ℝ) * (sH : ℝ)) *
                    ((hi.line.c0 : ℝ) + (hi.line.ca : ℝ) * a + (hi.line.cb : ℝ) * b)) /
                    ((hi.wDen : ℝ) * (thetaDen : ℝ) * (sH : ℝ)) := by
                rw [← hd'R, ← hcross]; ring
              have hsHR : (sH : ℝ) ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hcross; rw [hd'R] at hcross; exact mul_ne_zero hdR hsFR hcross
              push_cast
              rw [hsplit]
              field_simp [hdR, hsFR, hwdR, htdR, hsHR]
            rw [hF4_ev]
            simp only [evalHinges, List.map_cons, List.sum_cons]
            have hmin := hinge_minorant (θ := (th : ℝ) / (thetaDen : ℝ))
              (w := (hi.wNum : ℝ) / (hi.wDen : ℝ)) (L := evalLineI hi.line a b)
              (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hthle)) (by positivity)
            linarith
    exact hgo hinges thetaH F0 den0 hd0 hF0 h

lemma foldRhcs_sound {F0 : Poly2DInt} {den0 : ℕ} (hd0 : 0 < den0) (hF0 : degLe2D F0 8)
    {T : TriI} {rhcs : List RhcSpec} {rhcS : List RatQ} {F1 : Poly2DInt} {d1 : ℕ}
    (h : foldRhcs F0 den0 T rhcs rhcS = some (F1, d1)) :
    0 < d1 ∧ degLe2D F1 8 ∧
    ∀ a b : ℝ, InTri T a b →
      evalPoly2D F1 a b / (d1 : ℝ) ≤ evalPoly2D F0 a b / (den0 : ℝ) - evalRhcs rhcs a b := by
  have hgo : ∀ (rs : List RhcSpec) (ss : List RatQ) (F : Poly2DInt) (d : ℕ),
      0 < d → degLe2D F 8 →
      foldRhcs.go T rs ss F d = some (F1, d1) →
      0 < d1 ∧ degLe2D F1 8 ∧
      ∀ a b : ℝ, InTri T a b →
        evalPoly2D F1 a b / (d1 : ℝ) ≤ evalPoly2D F a b / (d : ℝ) - evalRhcs rs a b := by
    intro rs
    induction rs with
    | nil =>
      intro ss F d hd hF hg
      cases ss with
      | nil =>
        simp only [foldRhcs.go, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        exact ⟨hd, hF, fun a b _ => by simp [evalRhcs]⟩
      | cons _ _ => simp [foldRhcs.go] at hg
    | cons ri rs ih =>
      intro ss F d hd hF hg
      cases ss with
      | nil => simp [foldRhcs.go] at hg
      | cons s ss =>
        unfold foldRhcs.go at hg
        by_cases hbad : (((Nat.beq ri.rDen 0 || Nat.beq ri.wDen 0) || Nat.beq s.den 0) || intLt s.num 0) = true
        · rw [if_pos hbad] at hg; exact absurd hg (by simp)
        · rw [if_neg hbad] at hg
          by_cases hw0 : Nat.beq ri.wNum 0 = true
          · rw [if_pos hw0] at hg
            have hwz : ri.wNum = 0 := Nat.eq_of_beq_eq_true hw0
            obtain ⟨hd1, hF1, hle⟩ := ih ss F d hd hF hg
            refine ⟨hd1, hF1, fun a b hT => (hle a b hT).trans ?_⟩
            simp [evalRhcs, hwz]
          rw [if_neg hw0] at hg
          have hnb : ri.rDen ≠ 0 ∧ ri.wDen ≠ 0 ∧ s.den ≠ 0 := by
            simp only [Bool.or_eq_true, not_or] at hbad
            exact ⟨nat_ne_of_beq_ne_true hbad.1.1.1, nat_ne_of_beq_ne_true hbad.1.1.2,
              nat_ne_of_beq_ne_true hbad.1.2⟩
          have hrd : 0 < ri.rDen := by omega
          have hwd : 0 < ri.wDen := by omega
          have hsd : 0 < s.den := by omega
          cases hsnum : s.num with
          | negSucc _ => rw [hsnum] at hg; exact absurd hg (by simp)
          | ofNat sN =>
            rw [hsnum] at hg
            cases sN with
            | zero =>
              dsimp only at hg
              by_cases hv : ((intLe (evalLineAtVerts ri.line T).1 0 && intLe (evalLineAtVerts ri.line T).2.1 0) &&
                  intLe (evalLineAtVerts ri.line T).2.2 0) = true
              · rw [if_pos hv] at hg
                obtain ⟨hd1, hF1, hle⟩ := ih ss F d hd hF hg
                refine ⟨hd1, hF1, fun a b hT => (hle a b hT).trans ?_⟩
                simp only [Bool.and_eq_true, intLe_iff] at hv
                obtain ⟨⟨hv0, hv1⟩, hv2⟩ := hv
                obtain ⟨hTd, u, v, w, hu, hv', hw', hsum, ha, hb⟩ := hT
                have hLle : evalLineI ri.line a b ≤ 0 := by
                  have hTdR : (0 : ℝ) < (T.den : ℝ) := by exact_mod_cast hTd
                  have hcomb : (T.den : ℝ) * evalLineI ri.line a b =
                      u * ((evalLineAtVerts ri.line T).1 : ℝ) +
                      v * ((evalLineAtVerts ri.line T).2.1 : ℝ) +
                      w * ((evalLineAtVerts ri.line T).2.2 : ℝ) := by
                    have hha : (T.den : ℝ) * a = u * (T.a0 : ℝ) + v * (T.a1 : ℝ) + w * (T.a2 : ℝ) := by
                      rw [ha]; exact mul_div_cancel₀ _ hTdR.ne'
                    have hhb : (T.den : ℝ) * b = u * (T.b0 : ℝ) + v * (T.b1 : ℝ) + w * (T.b2 : ℝ) := by
                      rw [hb]; exact mul_div_cancel₀ _ hTdR.ne'
                    simp only [evalLineI, evalLineAtVerts, int_add_eq, int_mul_eq,
                      Int.ofNat_eq_natCast]
                    push_cast
                    linear_combination (ri.line.ca : ℝ) * hha + (ri.line.cb : ℝ) * hhb -
                      (ri.line.c0 : ℝ) * (T.den : ℝ) * hsum
                  have hv0r : ((evalLineAtVerts ri.line T).1 : ℝ) ≤ 0 := by exact_mod_cast hv0
                  have hv1r : ((evalLineAtVerts ri.line T).2.1 : ℝ) ≤ 0 := by exact_mod_cast hv1
                  have hv2r : ((evalLineAtVerts ri.line T).2.2 : ℝ) ≤ 0 := by exact_mod_cast hv2
                  nlinarith
                have hdiv : evalLineI ri.line a b / (ri.rDen : ℝ) ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg hLle (by positivity)
                simp only [evalRhcs, List.map_cons, List.sum_cons,
                  Real.sqrt_eq_zero_of_nonpos hdiv, mul_zero]; linarith
              · rw [if_neg hv] at hg; exact absurd hg (by simp)
            | succ m =>
              set sN := m + 1
              have hsN : 0 < sN := Nat.succ_pos m
              set dr := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 ri.wDen) ri.rDen) sN) s.den
              have hdr : 0 < dr := by
                simp only [dr, nat_mul_eq]; positivity
              set g := Nat.gcd d dr
              have hgpos : 0 < g := Nat.gcd_pos_of_pos_left dr hd
              set sF := Nat.div dr g
              set sR := Nat.div d g
              have hsFpos : 0 < sF := Nat.div_pos (Nat.le_of_dvd hdr (Nat.gcd_dvd_right d dr)) hgpos
              set d' := Nat.mul d sF
              have hd' : 0 < d' := Nat.mul_pos hd hsFpos
              have hd'_eq : d * sF = dr * sR := by
                have h1 : g * sF = dr := Nat.mul_div_cancel' (Nat.gcd_dvd_right d dr)
                have h2 : g * sR = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d dr)
                have h3 : g * (d * sF) = g * (dr * sR) := by
                  calc g * (d * sF) = d * (g * sF) := by ring
                    _ = d * dr := by rw [h1]
                    _ = dr * (g * sR) := by rw [h2]; ring
                    _ = g * (dr * sR) := by ring
                exact Nat.eq_of_mul_eq_mul_left hgpos h3
              let sD2 : ℤ := Int.ofNat (Nat.mul s.den s.den)
              let negFac : ℤ := Int.neg (Int.ofNat (Nat.mul ri.wNum sR))
              let F1p : Poly2DInt := if Nat.beq sF 1 then F else scale2D (Int.ofNat sF) F
              let F4p : Poly2DInt :=
                addMonom2D (addMonom2D (addMonom2D F1p
                  0 0 (Int.mul negFac (Int.add (Int.mul ri.line.c0 sD2) (Int.ofNat (Nat.mul ri.rDen (Nat.mul sN sN))))))
                  1 0 (Int.mul negFac (Int.mul ri.line.ca sD2)))
                  0 1 (Int.mul negFac (Int.mul ri.line.cb sD2))
              change (if (!(intLe 0 (Int.add (Int.mul (evalLineAtVerts ri.line T).1 sD2)
                    (Int.ofNat (Nat.mul (Nat.mul ri.rDen (Nat.mul sN sN)) T.den))) &&
                  intLe 0 (Int.add (Int.mul (evalLineAtVerts ri.line T).2.1 sD2)
                    (Int.ofNat (Nat.mul (Nat.mul ri.rDen (Nat.mul sN sN)) T.den))) &&
                  intLe 0 (Int.add (Int.mul (evalLineAtVerts ri.line T).2.2 sD2)
                    (Int.ofNat (Nat.mul (Nat.mul ri.rDen (Nat.mul sN sN)) T.den))))) then none
                else foldRhcs.go T rs ss F4p d') = some (F1, d1) at hg
              split_ifs at hg with hnok
              simp [sD2, intLe_iff, Int.ofNat_eq_natCast] at hnok
              obtain ⟨⟨hv0, hv1⟩, hv2⟩ := hnok
              have hdeg4 : degLe2D F4p 8 := by
                intro ia ib hgt
                have h01 : ¬(ia = 0 ∧ ib = 1) := by omega
                have h10 : ¬(ia = 1 ∧ ib = 0) := by omega
                have h00 : ¬(ia = 0 ∧ ib = 0) := by omega
                dsimp only [F4p, F1p]
                rw [get2D_addMonom2D, if_neg h01, add_zero,
                  get2D_addMonom2D, if_neg h10, add_zero,
                  get2D_addMonom2D, if_neg h00, add_zero]
                split_ifs
                · exact hF ia ib hgt
                · rw [get2D_scale2D, hF ia ib hgt]; ring
              obtain ⟨hd1, hF1, hle⟩ := ih ss F4p d' hd' hdeg4 hg
              refine ⟨hd1, hF1, fun a b hT => (hle a b hT).trans ?_⟩
              obtain ⟨hTd, u, v, w, hu, hv', hw', hsum, ha, hb⟩ := hT
              have hTdR : (0 : ℝ) < (T.den : ℝ) := by exact_mod_cast hTd
              have hsdR : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast hsd
              have hrdR : (0 : ℝ) < (ri.rDen : ℝ) := by exact_mod_cast hrd
              have hsNR : (0 : ℝ) < (sN : ℝ) := by exact_mod_cast hsN
              have hRshift : 0 ≤ evalLineI ri.line a b / (ri.rDen : ℝ) + ((sN : ℝ) / (s.den : ℝ)) ^ 2 := by
                have hcomb : (T.den : ℝ) * ((s.den : ℝ) ^ 2 * evalLineI ri.line a b +
                    (ri.rDen : ℝ) * (sN : ℝ) ^ 2) =
                    u * (((evalLineAtVerts ri.line T).1 : ℝ) * (s.den : ℝ) ^ 2 +
                      (ri.rDen : ℝ) * (sN : ℝ) ^ 2 * (T.den : ℝ)) +
                    v * (((evalLineAtVerts ri.line T).2.1 : ℝ) * (s.den : ℝ) ^ 2 +
                      (ri.rDen : ℝ) * (sN : ℝ) ^ 2 * (T.den : ℝ)) +
                    w * (((evalLineAtVerts ri.line T).2.2 : ℝ) * (s.den : ℝ) ^ 2 +
                      (ri.rDen : ℝ) * (sN : ℝ) ^ 2 * (T.den : ℝ)) := by
                  have hha : (T.den : ℝ) * a = u * (T.a0 : ℝ) + v * (T.a1 : ℝ) + w * (T.a2 : ℝ) := by
                    rw [ha]; exact mul_div_cancel₀ _ hTdR.ne'
                  have hhb : (T.den : ℝ) * b = u * (T.b0 : ℝ) + v * (T.b1 : ℝ) + w * (T.b2 : ℝ) := by
                    rw [hb]; exact mul_div_cancel₀ _ hTdR.ne'
                  simp only [evalLineI, evalLineAtVerts, int_add_eq, int_mul_eq,
                    Int.ofNat_eq_natCast]
                  push_cast
                  linear_combination (ri.line.ca : ℝ) * (s.den : ℝ) ^ 2 * hha +
                    (ri.line.cb : ℝ) * (s.den : ℝ) ^ 2 * hhb -
                    ((ri.line.c0 : ℝ) * (s.den : ℝ) ^ 2 + (ri.rDen : ℝ) * (sN : ℝ) ^ 2) *
                      (T.den : ℝ) * hsum
                have hv0r : (0 : ℝ) ≤ ((evalLineAtVerts ri.line T).1 : ℝ) * (s.den : ℝ) ^ 2 +
                    (ri.rDen : ℝ) * (sN : ℝ) ^ 2 * (T.den : ℝ) := by
                  have : (0 : ℝ) ≤ ((evalLineAtVerts ri.line T).1 : ℝ) * ((s.den : ℝ) * (s.den : ℝ)) +
                      ((ri.rDen : ℝ) * ((sN : ℝ) * (sN : ℝ))) * (T.den : ℝ) := by exact_mod_cast hv0
                  linarith
                have hv1r : (0 : ℝ) ≤ ((evalLineAtVerts ri.line T).2.1 : ℝ) * (s.den : ℝ) ^ 2 +
                    (ri.rDen : ℝ) * (sN : ℝ) ^ 2 * (T.den : ℝ) := by
                  have : (0 : ℝ) ≤ ((evalLineAtVerts ri.line T).2.1 : ℝ) * ((s.den : ℝ) * (s.den : ℝ)) +
                      ((ri.rDen : ℝ) * ((sN : ℝ) * (sN : ℝ))) * (T.den : ℝ) := by exact_mod_cast hv1
                  linarith
                have hv2r : (0 : ℝ) ≤ ((evalLineAtVerts ri.line T).2.2 : ℝ) * (s.den : ℝ) ^ 2 +
                    (ri.rDen : ℝ) * (sN : ℝ) ^ 2 * (T.den : ℝ) := by
                  have : (0 : ℝ) ≤ ((evalLineAtVerts ri.line T).2.2 : ℝ) * ((s.den : ℝ) * (s.den : ℝ)) +
                      ((ri.rDen : ℝ) * ((sN : ℝ) * (sN : ℝ))) * (T.den : ℝ) := by exact_mod_cast hv2
                  linarith
                have hnum : 0 ≤ (s.den : ℝ) ^ 2 * evalLineI ri.line a b + (ri.rDen : ℝ) * (sN : ℝ) ^ 2 := by
                  nlinarith
                have hdenpos : (0 : ℝ) < (ri.rDen : ℝ) * (s.den : ℝ) ^ 2 := by positivity
                have heq : evalLineI ri.line a b / (ri.rDen : ℝ) + ((sN : ℝ) / (s.den : ℝ)) ^ 2 =
                    ((s.den : ℝ) ^ 2 * evalLineI ri.line a b + (ri.rDen : ℝ) * (sN : ℝ) ^ 2) /
                      ((ri.rDen : ℝ) * (s.den : ℝ) ^ 2) := by
                  field_simp [hrdR.ne', hsdR.ne']
                rw [heq]; exact div_nonneg hnum hdenpos.le
              have hF1_ev : evalPoly2D F1p a b = (sF : ℝ) * evalPoly2D F a b := by
                dsimp only [F1p]
                split_ifs with hs1
                · have hsF1 : sF = 1 := Nat.eq_of_beq_eq_true hs1; rw [hsF1]; simp
                · rw [evalPoly2D_scale2D]; rfl
              have hF4_ev : evalPoly2D F4p a b / (d' : ℝ) =
                  evalPoly2D F a b / (d : ℝ) -
                  ((ri.wNum : ℝ) / (ri.wDen : ℝ)) *
                    (evalLineI ri.line a b / (ri.rDen : ℝ) + ((sN : ℝ) / (s.den : ℝ)) ^ 2) /
                    (2 * ((sN : ℝ) / (s.den : ℝ))) := by
                dsimp only [F4p]
                rw [evalPoly2D_addMonom2D, evalPoly2D_addMonom2D, evalPoly2D_addMonom2D, hF1_ev]
                simp only [sD2, negFac, pow_zero, pow_one, mul_one, evalLineI,
                  int_add_eq, int_mul_eq, int_neg_eq, nat_mul_eq, Int.ofNat_eq_natCast]
                have hdR : (d : ℝ) ≠ 0 := by positivity
                have hsFR : (sF : ℝ) ≠ 0 := by positivity
                have hwdR : (ri.wDen : ℝ) ≠ 0 := by positivity
                have hd'R : (d' : ℝ) = (d : ℝ) * (sF : ℝ) := by exact_mod_cast rfl
                have hcross : (d' : ℝ) =
                    2 * (ri.wDen : ℝ) * (ri.rDen : ℝ) * (sN : ℝ) * (s.den : ℝ) * (sR : ℝ) := by
                  rw [hd'R]
                  have : (d : ℝ) * (sF : ℝ) = (dr : ℝ) * (sR : ℝ) := by exact_mod_cast hd'_eq
                  rw [this]; simp only [dr, nat_mul_eq]; push_cast; ring
                have hsRR : (sR : ℝ) ≠ 0 := by
                  intro h0; rw [h0, mul_zero] at hcross; rw [hd'R] at hcross; exact mul_ne_zero hdR hsFR hcross
                push_cast
                have hsplit : (((sF : ℝ) * evalPoly2D F a b +
                    -((ri.wNum : ℝ) * (sR : ℝ)) * ((ri.line.c0 : ℝ) * ((s.den : ℝ) * (s.den : ℝ)) +
                      (ri.rDen : ℝ) * ((sN : ℝ) * (sN : ℝ))) +
                    -((ri.wNum : ℝ) * (sR : ℝ)) * ((ri.line.ca : ℝ) * ((s.den : ℝ) * (s.den : ℝ))) * a +
                    -((ri.wNum : ℝ) * (sR : ℝ)) * ((ri.line.cb : ℝ) * ((s.den : ℝ) * (s.den : ℝ))) * b) / (d' : ℝ)) =
                    ((sF : ℝ) * evalPoly2D F a b) / ((d : ℝ) * (sF : ℝ)) -
                    (((ri.wNum : ℝ) * (sR : ℝ)) *
                      (((ri.line.c0 : ℝ) + (ri.line.ca : ℝ) * a + (ri.line.cb : ℝ) * b) * (s.den : ℝ) ^ 2 +
                        (ri.rDen : ℝ) * (sN : ℝ) ^ 2)) /
                      (2 * (ri.wDen : ℝ) * (ri.rDen : ℝ) * (sN : ℝ) * (s.den : ℝ) * (sR : ℝ)) := by
                  rw [← hd'R, ← hcross]; ring
                rw [hsplit]
                field_simp [hdR, hsFR, hwdR, hrdR.ne', hsNR.ne', hsdR.ne', hsRR]
              rw [hF4_ev]
              simp only [evalRhcs, List.map_cons, List.sum_cons]
              have hmin := rhc_minorant_pos (s := (sN : ℝ) / (s.den : ℝ))
                (w := (ri.wNum : ℝ) / (ri.wDen : ℝ)) (R := evalLineI ri.line a b / (ri.rDen : ℝ))
                (by positivity) (by positivity) hRshift
              simp only [neg_mul, neg_div] at hmin
              linarith
  exact hgo rhcs rhcS F0 den0 hd0 hF0 h

lemma foldEp3s_sound {C0 : Poly1DInt} {den0 : ℕ} (hd0 : 0 < den0) (hC0 : degLe1D C0 12)
    {ep3s : List Ep3Spec} {thetaDen : ℕ} {thetaE : List ℕ} {C1 : Poly1DInt} {d1 : ℕ}
    (h : foldEp3s C0 den0 ep3s thetaDen thetaE = some (C1, d1)) :
    0 < d1 ∧ degLe1D C1 12 ∧
    ∀ y : ℝ, evalPoly1D C1 y / (d1 : ℝ) ≤ evalPoly1D C0 y / (den0 : ℝ) + evalEp3s ep3s y := by
  unfold foldEp3s at h
  by_cases htd0 : Nat.beq thetaDen 0 = true
  · rw [if_pos htd0] at h; exact absurd h (by simp)
  · rw [if_neg htd0] at h
    have htd : 0 < thetaDen := by
      have := nat_ne_of_beq_ne_true htd0; omega
    have hgo : ∀ (es : List Ep3Spec) (ths : List ℕ) (C : Poly1DInt) (d : ℕ),
        0 < d → degLe1D C 12 →
        foldEp3s.go thetaDen es ths C d = some (C1, d1) →
        0 < d1 ∧ degLe1D C1 12 ∧
        ∀ y : ℝ, evalPoly1D C1 y / (d1 : ℝ) ≤ evalPoly1D C y / (d : ℝ) + evalEp3s es y := by
      intro es
      induction es with
      | nil =>
        intro ths C d hd hC hg
        cases ths with
        | nil =>
          simp only [foldEp3s.go, Option.some.injEq, Prod.mk.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          exact ⟨hd, hC, fun y => by simp [evalEp3s]⟩
        | cons _ _ => simp [foldEp3s.go] at hg
      | cons ei es ih =>
        intro ths C d hd hC hg
        cases ths with
        | nil => simp [foldEp3s.go] at hg
        | cons th ths =>
          unfold foldEp3s.go at hg
          by_cases hbad : ((Nat.beq ei.t.den 0 || Nat.beq ei.wDen 0) || Nat.blt thetaDen th) = true
          · rw [if_pos hbad] at hg; exact absurd hg (by simp)
          · rw [if_neg hbad] at hg
            by_cases hskip : (Nat.beq th 0 || Nat.beq ei.wNum 0) = true
            · rw [if_pos hskip] at hg
              obtain ⟨hd1, hC1, hle⟩ := ih ths C d hd hC hg
              refine ⟨hd1, hC1, fun y => (hle y).trans ?_⟩
              simp only [evalEp3s, List.map_cons, List.sum_cons]
              have hterm : 0 ≤ ((ei.wNum : ℝ) / (ei.wDen : ℝ)) * (max 0 (y - evalRatQ ei.t)) ^ 3 :=
                mul_nonneg (by positivity) (pow_nonneg (le_max_left 0 _) 3)
              linarith
            rw [if_neg hskip] at hg
            have hnb : ei.t.den ≠ 0 ∧ ei.wDen ≠ 0 ∧ th ≤ thetaDen := by
              simp only [Bool.or_eq_true, not_or] at hbad
              exact ⟨nat_ne_of_beq_ne_true hbad.1.1, nat_ne_of_beq_ne_true hbad.1.2,
                by simpa [Nat.blt_eq] using hbad.2⟩
            have htdi : 0 < ei.t.den := by omega
            have hwd : 0 < ei.wDen := by omega
            have hthle : th ≤ thetaDen := hnb.2.2
            set td := ei.t.den
            set de := Nat.mul (Nat.mul ei.wDen thetaDen) (Nat.mul (Nat.mul td td) td)
            have hde : 0 < de := by simp only [de, nat_mul_eq]; positivity
            set g := Nat.gcd d de
            have hgpos : 0 < g := Nat.gcd_pos_of_pos_left de hd
            set sC := Nat.div de g
            set sE := Nat.div d g
            have hsCpos : 0 < sC := Nat.div_pos (Nat.le_of_dvd hde (Nat.gcd_dvd_right d de)) hgpos
            set d' := Nat.mul d sC
            have hd' : 0 < d' := Nat.mul_pos hd hsCpos
            have hd'_eq : d * sC = de * sE := by
              have h1 : g * sC = de := Nat.mul_div_cancel' (Nat.gcd_dvd_right d de)
              have h2 : g * sE = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d de)
              have h3 : g * (d * sC) = g * (de * sE) := by
                calc g * (d * sC) = d * (g * sC) := by ring
                  _ = d * de := by rw [h1]
                  _ = de * (g * sE) := by rw [h2]; ring
                  _ = g * (de * sE) := by ring
              exact Nat.eq_of_mul_eq_mul_left hgpos h3
            let fac : ℤ := Int.ofNat (Nat.mul (Nat.mul ei.wNum th) sE)
            let tn := ei.t.num
            let tn2 := Int.mul tn tn
            let tn3 := Int.mul tn2 tn
            let td2 := Nat.mul td td
            let td3 := Nat.mul td2 td
            let C1p : Poly1DInt := if Nat.beq sC 1 then C else scale1D (Int.ofNat sC) C
            let C5p : Poly1DInt :=
              addMonom1D (addMonom1D (addMonom1D (addMonom1D C1p
                0 (Int.mul fac (Int.neg tn3)))
                1 (Int.mul fac (Int.mul 3 (Int.mul (Int.ofNat td) tn2))))
                2 (Int.mul fac (Int.mul (-3) (Int.mul (Int.ofNat td2) tn))))
                3 (Int.mul fac (Int.ofNat td3))
            have hdeg5 : degLe1D C5p 12 := by
              intro k hk
              have hk3 : k ≠ 3 := by omega
              have hk2 : k ≠ 2 := by omega
              have hk1 : k ≠ 1 := by omega
              have hk0 : k ≠ 0 := by omega
              dsimp only [C5p, C1p]
              rw [get1D_addMonom1D, if_neg hk3, add_zero,
                get1D_addMonom1D, if_neg hk2, add_zero,
                get1D_addMonom1D, if_neg hk1, add_zero,
                get1D_addMonom1D, if_neg hk0, add_zero]
              split_ifs
              · exact hC k hk
              · rw [get1D_scale1D, hC k hk]; ring
            obtain ⟨hd1, hC1, hle⟩ := ih ths C5p d' hd' hdeg5 hg
            refine ⟨hd1, hC1, fun y => (hle y).trans ?_⟩
            have hC1_ev : evalPoly1D C1p y = (sC : ℝ) * evalPoly1D C y := by
              dsimp only [C1p]
              split_ifs with hs1
              · have hsC1 : sC = 1 := Nat.eq_of_beq_eq_true hs1; rw [hsC1]; simp
              · rw [evalPoly1D_scale1D]; rfl
            have hC5_ev : evalPoly1D C5p y / (d' : ℝ) =
                evalPoly1D C y / (d : ℝ) +
                ((ei.wNum : ℝ) / (ei.wDen : ℝ)) * ((th : ℝ) / (thetaDen : ℝ)) * (y - evalRatQ ei.t) ^ 3 := by
              dsimp only [C5p]
              rw [evalPoly1D_addMonom1D, evalPoly1D_addMonom1D, evalPoly1D_addMonom1D,
                evalPoly1D_addMonom1D, hC1_ev]
              simp only [fac, tn, tn2, tn3, td, td2, td3, pow_zero, pow_one, mul_one, evalRatQ,
                int_mul_eq, int_neg_eq, nat_mul_eq, Int.ofNat_eq_natCast]
              have hdR : (d : ℝ) ≠ 0 := by positivity
              have hsCR : (sC : ℝ) ≠ 0 := by positivity
              have hwdR : (ei.wDen : ℝ) ≠ 0 := by positivity
              have htdR : (thetaDen : ℝ) ≠ 0 := by positivity
              have htdiR : (ei.t.den : ℝ) ≠ 0 := by positivity
              have hd'R : (d' : ℝ) = (d : ℝ) * (sC : ℝ) := by exact_mod_cast rfl
              have hcross : (d' : ℝ) =
                  (ei.wDen : ℝ) * (thetaDen : ℝ) * (ei.t.den : ℝ) ^ 3 * (sE : ℝ) := by
                rw [hd'R]
                have : (d : ℝ) * (sC : ℝ) = (de : ℝ) * (sE : ℝ) := by exact_mod_cast hd'_eq
                rw [this]; simp only [de, td, nat_mul_eq]; push_cast; ring
              have hsER : (sE : ℝ) ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hcross; rw [hd'R] at hcross; exact mul_ne_zero hdR hsCR hcross
              push_cast
              have hsplit : (((sC : ℝ) * evalPoly1D C y +
                  (ei.wNum : ℝ) * (th : ℝ) * (sE : ℝ) * -((ei.t.num : ℝ) * (ei.t.num : ℝ) * (ei.t.num : ℝ)) +
                  (ei.wNum : ℝ) * (th : ℝ) * (sE : ℝ) * (3 * ((ei.t.den : ℝ) * ((ei.t.num : ℝ) * (ei.t.num : ℝ)))) * y +
                  (ei.wNum : ℝ) * (th : ℝ) * (sE : ℝ) * (-3 * (((ei.t.den : ℝ) * (ei.t.den : ℝ)) * (ei.t.num : ℝ))) * y ^ 2 +
                  (ei.wNum : ℝ) * (th : ℝ) * (sE : ℝ) * ((ei.t.den : ℝ) * (ei.t.den : ℝ) * (ei.t.den : ℝ)) * y ^ 3) / (d' : ℝ)) =
                  ((sC : ℝ) * evalPoly1D C y) / ((d : ℝ) * (sC : ℝ)) +
                  ((ei.wNum : ℝ) * (th : ℝ) * (sE : ℝ) * ((ei.t.den : ℝ) * y - (ei.t.num : ℝ)) ^ 3) /
                    ((ei.wDen : ℝ) * (thetaDen : ℝ) * (ei.t.den : ℝ) ^ 3 * (sE : ℝ)) := by
                rw [← hd'R, ← hcross]; ring
              rw [hsplit]
              field_simp [hdR, hsCR, hwdR, htdR, htdiR, hsER]
            rw [hC5_ev]
            simp only [evalEp3s, List.map_cons, List.sum_cons]
            have hmin := ep3_minorant (θ := (th : ℝ) / (thetaDen : ℝ))
              (w := (ei.wNum : ℝ) / (ei.wDen : ℝ)) (y := y) (t := evalRatQ ei.t)
              (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hthle)) (by positivity)
            linarith
    exact hgo ep3s thetaE C0 den0 hd0 hC0 h

/-! ## Section 2: Outward `2^(-T)` Truncation (`truncF2D`, `buildTruncYPart`) -/

lemma ediv_mul_le_real (a : ℤ) {D : ℕ} (hD : 0 < D) :
    ((Int.ediv a (Int.ofNat D) : ℤ) : ℝ) * (D : ℝ) ≤ (a : ℝ) := by
  have h1 : Int.ediv a (D : ℤ) * (D : ℤ) + Int.emod a (D : ℤ) = a := Int.ediv_mul_add_emod a (D : ℤ)
  have h2 : 0 ≤ Int.emod a (D : ℤ) := Int.emod_nonneg a (by exact_mod_cast hD.ne')
  have h3 : Int.ediv a (D : ℤ) * (D : ℤ) ≤ a := by linarith
  rw [Int.ofNat_eq_natCast]
  exact_mod_cast h3

lemma truncF2D_spec {Fvw : Poly2DInt} (hF : degLe2D Fvw 8) {D1 : ℕ} (hD1 : 0 < D1) (T : ℕ) :
    degLe2D (truncF2D Fvw D1 T) 8 ∧
    ∀ v w : ℝ, 0 ≤ v → 0 ≤ w →
      evalPoly2D (truncF2D Fvw D1 T) v w / (2 : ℝ) ^ T ≤ evalPoly2D Fvw v w / (D1 : ℝ) := by
  have hzero_ediv : Int.ediv (intShiftL 0 T) (Int.ofNat D1) = 0 := by
    rw [intShiftL_eq, zero_mul]
    exact Int.zero_ediv _
  have hrow : ∀ (r : Poly1DInt) (k : ℕ),
      get1D (r.map (fun c => Int.ediv (intShiftL c T) (Int.ofNat D1))) k =
        Int.ediv (intShiftL (get1D r k) T) (Int.ofNat D1) := by
    intro r
    induction r with
    | nil => intro k; simp only [List.map_nil, get1D, hzero_ediv]
    | cons c r ih =>
      intro k; cases k with
      | zero => rfl
      | succ m => exact ih m
  have hget : ∀ (P : Poly2DInt) (ia ib : ℕ),
      get2D (truncF2D P D1 T) ia ib = Int.ediv (intShiftL (get2D P ia ib) T) (Int.ofNat D1) := by
    intro P
    induction P with
    | nil => intro ia ib; simp only [truncF2D, List.map_nil, get2D, listGet?, hzero_ediv]
    | cons r rs ih =>
      intro ia ib
      cases ib with
      | zero => simp only [truncF2D, List.map_cons, get2D, listGet?, hrow]
      | succ j => simpa [truncF2D, get2D, listGet?] using ih ia j
  refine ⟨fun ia ib hgt => by rw [hget, hF ia ib hgt, hzero_ediv], ?_⟩
  intro v w hv hw
  have hD1R : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
  have h2T : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  rw [div_le_div_iff₀ h2T hD1R]
  have h1d : ∀ (r : Poly1DInt),
      evalPoly1D (r.map (fun c => Int.ediv (intShiftL c T) (Int.ofNat D1))) v * (D1 : ℝ) ≤
        evalPoly1D r v * (2 : ℝ) ^ T := by
    intro r
    induction r with
    | nil => simp [evalPoly1D]
    | cons c r ih =>
      simp only [List.map_cons, evalPoly1D]
      have hc : ((Int.ediv (intShiftL c T) (Int.ofNat D1) : ℤ) : ℝ) * (D1 : ℝ) ≤
          (c : ℝ) * (2 : ℝ) ^ T := by
        have h := ediv_mul_le_real (intShiftL c T) hD1
        have hcast : ((intShiftL c T : ℤ) : ℝ) = (c : ℝ) * (2 : ℝ) ^ T := by
          rw [intShiftL_eq]; push_cast; ring
        linarith
      have hv' : 0 ≤ v * (evalPoly1D r v * (2 : ℝ) ^ T -
          evalPoly1D (r.map (fun c => Int.ediv (intShiftL c T) (Int.ofNat D1))) v * (D1 : ℝ)) :=
        mul_nonneg hv (by linarith)
      linarith
  have h2d : ∀ (P : Poly2DInt),
      evalPoly2D (truncF2D P D1 T) v w * (D1 : ℝ) ≤ evalPoly2D P v w * (2 : ℝ) ^ T := by
    intro P
    induction P with
    | nil => simp [truncF2D, evalPoly2D]
    | cons r rs ih =>
      have h1 := h1d r
      have hstep : evalPoly2D (truncF2D (r :: rs) D1 T) v w =
          evalPoly1D (r.map (fun c => Int.ediv (intShiftL c T) (Int.ofNat D1))) v +
          w * evalPoly2D (truncF2D rs D1 T) v w := rfl
      rw [hstep, evalPoly2D]
      have hw' : 0 ≤ w * (evalPoly2D rs v w * (2 : ℝ) ^ T -
          evalPoly2D (truncF2D rs D1 T) v w * (D1 : ℝ)) := mul_nonneg hw (by linarith)
      linarith
  exact h2d Fvw

/-- Evaluate a `Vec13` at `s : ℝ`. -/
noncomputable def evalVec13R (q : Vec13) (s : ℝ) : ℝ :=
  (q.v0 : ℝ) + (q.v1 : ℝ) * s + (q.v2 : ℝ) * s ^ 2 + (q.v3 : ℝ) * s ^ 3 + (q.v4 : ℝ) * s ^ 4 +
  (q.v5 : ℝ) * s ^ 5 + (q.v6 : ℝ) * s ^ 6 + (q.v7 : ℝ) * s ^ 7 + (q.v8 : ℝ) * s ^ 8 +
  (q.v9 : ℝ) * s ^ 9 + (q.v10 : ℝ) * s ^ 10 + (q.v11 : ℝ) * s ^ 11 + (q.v12 : ℝ) * s ^ 12

set_option maxHeartbeats 800000 in
/-- Soundness of outward `2^(-T)` truncation of the `y`-part `a·A(y) + b·B(y) + C_eff(y)`
on `T × [ya, yb]`. -/
theorem buildTruncYPart_sound {A_d B_d C_d : Poly1DInt}
    (hA : degLe1D A_d 5) (hB : degLe1D B_d 4) (hC : degLe1D C_d 12)
    {denP denC : ℕ} (hdP : 0 < denP) (hdC : 0 < denC)
    {T : TriI} (hTd : 0 < T.den) {ya yb : RatQ} (hya : 0 < ya.den) (hyb : 0 < yb.den)
    (truncBits : ℕ) :
    let (q0, qv, qw) := buildTruncYPart A_d B_d C_d denP denC T ya yb truncBits
    ∀ u v w s : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 → -1 ≤ s → s ≤ 1 →
      let a := (u * (T.a0 : ℝ) + v * (T.a1 : ℝ) + w * (T.a2 : ℝ)) / (T.den : ℝ)
      let b := (u * (T.b0 : ℝ) + v * (T.b1 : ℝ) + w * (T.b2 : ℝ)) / (T.den : ℝ)
      let y := (evalRatQ ya + evalRatQ yb) / 2 + ((evalRatQ yb - evalRatQ ya) / 2) * s
      (evalVec13R q0 s + v * evalVec13R qv s + w * evalVec13R qw s) / (2 : ℝ) ^ truncBits ≤
        (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) + evalPoly1D C_d y / (denC : ℝ) := by
  dsimp only
  unfold buildTruncYPart
  dsimp only
  intro u v w s hu hv hw hsum hs1 hs2
  set gY := Nat.gcd ya.den yb.den
  have hgY : 0 < gY := Nat.gcd_pos_of_pos_left yb.den hya
  set sYa := Nat.div yb.den gY
  set sYb := Nat.div ya.den gY
  have hsYa : 0 < sYa := Nat.div_pos (Nat.le_of_dvd hyb (Nat.gcd_dvd_right _ _)) hgY
  set dy := Nat.mul ya.den sYa
  have hdy : 0 < dy := Nat.mul_pos hya hsYa
  have hdy_eq : ya.den * sYa = yb.den * sYb := by
    have h1 : gY * sYa = yb.den := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : gY * sYb = ya.den := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h3 : gY * (ya.den * sYa) = gY * (yb.den * sYb) := by
      calc gY * (ya.den * sYa) = ya.den * (gY * sYa) := by ring
        _ = ya.den * yb.den := by rw [h1]
        _ = yb.den * (gY * sYb) := by rw [h2]; ring
        _ = gY * (yb.den * sYb) := by ring
    exact Nat.eq_of_mul_eq_mul_left hgY h3
  set yaN := Int.mul ya.num (Int.ofNat sYa)
  set ybN := Int.mul yb.num (Int.ofNat sYb)
  set yM := Int.add yaN ybN
  set yH := Int.sub ybN yaN
  set den2Y := Nat.add dy dy
  have hden2Y : 0 < den2Y := by simp only [den2Y, nat_add_eq]; omega
  set gPC := Nat.gcd denP denC
  have hgPC : 0 < gPC := Nat.gcd_pos_of_pos_left denC hdP
  set sP := Nat.div denC gPC
  set sC := Nat.div denP gPC
  have hsP : 0 < sP := Nat.div_pos (Nat.le_of_dvd hdC (Nat.gcd_dvd_right _ _)) hgPC
  set dPC := Nat.mul denP sP
  have hdPC : 0 < dPC := Nat.mul_pos hdP hsP
  have hdPC_eq : denP * sP = denC * sC := by
    have h1 : gPC * sP = denC := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : gPC * sC = denP := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h3 : gPC * (denP * sP) = gPC * (denC * sC) := by
      calc gPC * (denP * sP) = denP * (gPC * sP) := by ring
        _ = denP * denC := by rw [h1]
        _ = denC * (gPC * sC) := by rw [h2]; ring
        _ = gPC * (denC * sC) := by ring
    exact Nat.eq_of_mul_eq_mul_left hgPC h3
  set p7 := natPow den2Y 7
  set p8 := Nat.mul p7 den2Y
  set p12 := Nat.mul p8 (natPow den2Y 4)
  have hp12 : p12 = den2Y ^ 12 := by simp only [p12, p8, p7, natPow_eq, nat_mul_eq]; ring
  set D2 := Nat.mul (Nat.mul dPC T.den) p12
  have hD2 : 0 < D2 := by simp only [D2, hp12, nat_mul_eq]; positivity
  set y := (evalRatQ ya + evalRatQ yb) / 2 + ((evalRatQ yb - evalRatQ ya) / 2) * s
  have hy_eq : ((yM : ℝ) + (yH : ℝ) * s) / (den2Y : ℝ) = y := by
    have hyaR : (ya.den : ℝ) ≠ 0 := by positivity
    have hybR : (yb.den : ℝ) ≠ 0 := by positivity
    have hsYaR : (sYa : ℝ) ≠ 0 := by positivity
    have hcross : (ya.den : ℝ) * (sYa : ℝ) = (yb.den : ℝ) * (sYb : ℝ) := by exact_mod_cast hdy_eq
    have hden2YR : (den2Y : ℝ) = 2 * ((ya.den : ℝ) * (sYa : ℝ)) := by
      simp only [den2Y, dy, nat_add_eq, nat_mul_eq]; push_cast; ring
    have hden2YR' : (den2Y : ℝ) = 2 * ((yb.den : ℝ) * (sYb : ℝ)) := by rw [hden2YR, hcross]
    have hya_div : (yaN : ℝ) / (den2Y : ℝ) = evalRatQ ya / 2 := by
      simp only [yaN, evalRatQ, int_mul_eq, Int.ofNat_eq_natCast]
      rw [hden2YR]; push_cast; field_simp [hyaR, hsYaR]
    have hyb_div : (ybN : ℝ) / (den2Y : ℝ) = evalRatQ yb / 2 := by
      simp only [ybN, evalRatQ, int_mul_eq, Int.ofNat_eq_natCast]
      rw [hden2YR']; push_cast
      have hsYbR : (sYb : ℝ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hcross; exact mul_ne_zero hyaR hsYaR hcross
      field_simp [hybR, hsYbR]
    have hsplit : ((yM : ℝ) + (yH : ℝ) * s) / (den2Y : ℝ) =
        ((yaN : ℝ) / (den2Y : ℝ)) * (1 - s) + ((ybN : ℝ) / (den2Y : ℝ)) * (1 + s) := by
      simp only [yM, yH, int_add_eq, int_sub_eq]; push_cast; ring
    rw [hsplit, hya_div, hyb_div]
    dsimp only [y]; ring
  set As5 := expand1DHom A_d yM yH den2Y 5
  set Bs4 := expand1DHom B_d yM yH den2Y 4
  set Cs12 := expand1DHom C_d yM yH den2Y 12
  set As := scale1D (Int.ofNat (Nat.mul sP p7)) As5
  set Bs := scale1D (Int.ofNat (Nat.mul sP p8)) Bs4
  set Cs := scale1D (Int.ofNat (Nat.mul sC T.den)) Cs12
  have hAs_ev : evalPoly1D As s = (sP : ℝ) * (den2Y : ℝ) ^ 12 * evalPoly1D A_d y := by
    dsimp only [As, As5]
    rw [evalPoly1D_scale1D, evalPoly1D_expand1DHom hA yM yH hden2Y s, hy_eq]
    simp only [p7, natPow_eq, nat_mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
  have hBs_ev : evalPoly1D Bs s = (sP : ℝ) * (den2Y : ℝ) ^ 12 * evalPoly1D B_d y := by
    dsimp only [Bs, Bs4]
    rw [evalPoly1D_scale1D, evalPoly1D_expand1DHom hB yM yH hden2Y s, hy_eq]
    simp only [p8, p7, natPow_eq, nat_mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
  have hCs_ev : evalPoly1D Cs s = (sC : ℝ) * (T.den : ℝ) * (den2Y : ℝ) ^ 12 * evalPoly1D C_d y := by
    dsimp only [Cs, Cs12]
    rw [evalPoly1D_scale1D, evalPoly1D_expand1DHom hC yM yH hden2Y s, hy_eq]
    simp only [nat_mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
  have hdeg_exp : ∀ (p : Poly1DInt) (d : ℕ), degLe1D (expand1DHom p yM yH den2Y d) d := by
    intro p d
    have hmul : ∀ (q : Poly1DInt) (m : ℕ), degLe1D q m → degLe1D (mulLin1D q yM yH) (m + 1) := by
      intro q m hq k hk
      unfold mulLin1D
      rw [get1D_add1D, get1D_scale1D]
      cases k with
      | zero => omega
      | succ j => simp only [get1D, get1D_scale1D, hq (j + 1) (by omega), hq j (by omega)]; ring
    have hconst : ∀ (q : Poly1DInt) (m : ℕ) (c : ℤ), degLe1D q m → degLe1D (addConst1D q c) m := by
      intro q m c hq k hk
      cases q with
      | nil => cases k with | zero => omega | succ _ => rfl
      | cons a r => cases k with | zero => omega | succ j => exact hq (j + 1) hk
    have hgo : ∀ (k : ℕ) (acc : Poly1DInt) (dPow : ℤ) (m : ℕ),
        degLe1D acc m → degLe1D (expand1DHom.go p yM yH (Int.ofNat den2Y) k acc dPow) (m + k) := by
      intro k; induction k with
      | zero => intro acc _ m ha; exact ha
      | succ k ih =>
        intro acc dPow m ha
        unfold expand1DHom.go; dsimp only
        rw [show m + (k + 1) = (m + 1) + k by omega]
        cases acc with
        | nil =>
          refine ih _ _ (m + 1) ?_
          split_ifs
          · exact fun _ _ => rfl
          · intro j hj; cases j with | zero => omega | succ _ => rfl
        | cons a r =>
          exact ih _ _ (m + 1) (hconst _ _ _ (hmul _ _ ha))
    unfold expand1DHom; dsimp only
    have hi : degLe1D (if intIsZero (get1D p d) then [] else [get1D p d]) 0 := by
      split_ifs
      · exact fun _ _ => rfl
      · intro j hj; cases j with | zero => omega | succ _ => rfl
    simpa using hgo d _ _ 0 hi
  have hAs_deg : degLe1D As 12 := fun k hk => by
    rw [get1D_scale1D, hdeg_exp A_d 5 k (by omega)]; ring
  have hBs_deg : degLe1D Bs 12 := fun k hk => by
    rw [get1D_scale1D, hdeg_exp B_d 4 k (by omega)]; ring
  have hCs_deg : degLe1D Cs 12 := fun k hk => by
    rw [get1D_scale1D, hdeg_exp C_d 12 k hk]; ring
  set raw0 := fun k => Int.add (Int.add (Int.mul T.a0 (get1D As k)) (Int.mul T.b0 (get1D Bs k))) (get1D Cs k)
  set rawV := fun k => Int.add (Int.mul (Int.sub T.a1 T.a0) (get1D As k)) (Int.mul (Int.sub T.b1 T.b0) (get1D Bs k))
  set rawW := fun k => Int.add (Int.mul (Int.sub T.a2 T.a0) (get1D As k)) (Int.mul (Int.sub T.b2 T.b0) (get1D Bs k))
  have hraw_eq :
      ∑ k ∈ Finset.range 13, ((raw0 k : ℝ) + v * (rawV k : ℝ) + w * (rawW k : ℝ)) * s ^ k =
      (D2 : ℝ) * ((((u * (T.a0 : ℝ) + v * (T.a1 : ℝ) + w * (T.a2 : ℝ)) / (T.den : ℝ)) * evalPoly1D A_d y +
        ((u * (T.b0 : ℝ) + v * (T.b1 : ℝ) + w * (T.b2 : ℝ)) / (T.den : ℝ)) * evalPoly1D B_d y) / (denP : ℝ) +
        evalPoly1D C_d y / (denC : ℝ)) := by
    have hA13 := evalPoly1D_eq_sum hAs_deg s
    have hB13 := evalPoly1D_eq_sum hBs_deg s
    have hC13 := evalPoly1D_eq_sum hCs_deg s
    have hsum_lhs : ∑ k ∈ Finset.range 13, ((raw0 k : ℝ) + v * (rawV k : ℝ) + w * (rawW k : ℝ)) * s ^ k =
        ((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) * evalPoly1D As s +
        ((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) * evalPoly1D Bs s +
        evalPoly1D Cs s := by
      rw [hA13, hB13, hC13, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [raw0, rawV, rawW, int_add_eq, int_sub_eq, int_mul_eq]; push_cast; ring
    rw [hsum_lhs, hAs_ev, hBs_ev, hCs_ev]
    have hdPR : (denP : ℝ) ≠ 0 := by positivity
    have hdCR : (denC : ℝ) ≠ 0 := by positivity
    have hTdR : (T.den : ℝ) ≠ 0 := by positivity
    have hD2R : (D2 : ℝ) = (denP : ℝ) * (sP : ℝ) * (T.den : ℝ) * (den2Y : ℝ) ^ 12 := by
      simp only [D2, dPC, hp12, nat_mul_eq]; push_cast; ring
    have hcrossPC : (denP : ℝ) * (sP : ℝ) = (denC : ℝ) * (sC : ℝ) := by exact_mod_cast hdPC_eq
    have hD2C : (D2 : ℝ) = (denC : ℝ) * (sC : ℝ) * (T.den : ℝ) * (den2Y : ℝ) ^ 12 := by
      rw [hD2R, hcrossPC]
    have hu_eq : u = 1 - v - w := by linarith
    rw [mul_add, hD2R]
    conv_rhs => rhs; rw [← hD2R, hD2C]
    rw [hu_eq]
    field_simp [hdPR, hdCR, hTdR]
    ring
  have hD2R : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2
  have h2T : (0 : ℝ) < (2 : ℝ) ^ truncBits := by positivity
  rw [div_le_iff₀ h2T]
  let d2Int : ℤ := Int.ofNat D2
  let fl (c : ℤ) : ℤ := Int.ediv (intShiftL c truncBits) d2Int
  let rem (c : ℤ) : ℤ := Int.emod (intShiftL c truncBits) d2Int
  let err0 := Int.add (Int.add (Int.add (rem (raw0 1)) (rem (raw0 3)))
    (Int.add (rem (raw0 5)) (rem (raw0 7)))) (Int.add (rem (raw0 9)) (rem (raw0 11)))
  let errV := Int.add (Int.add (Int.add (rem (rawV 1)) (rem (rawV 3)))
    (Int.add (rem (rawV 5)) (rem (rawV 7)))) (Int.add (rem (rawV 9)) (rem (rawV 11)))
  let errW := Int.add (Int.add (Int.add (rem (rawW 1)) (rem (rawW 3)))
    (Int.add (rem (rawW 5)) (rem (rawW 7)))) (Int.add (rem (rawW 9)) (rem (rawW 11)))
  let errOdd := Int.add (Int.add err0 errV) errW
  let q0Vec : Vec13 := ⟨Int.ediv (Int.sub (intShiftL (raw0 0) truncBits) errOdd) d2Int,
    fl (raw0 1), fl (raw0 2), fl (raw0 3), fl (raw0 4), fl (raw0 5), fl (raw0 6),
    fl (raw0 7), fl (raw0 8), fl (raw0 9), fl (raw0 10), fl (raw0 11), fl (raw0 12)⟩
  let qvVec : Vec13 := ⟨fl (rawV 0),
    fl (rawV 1), fl (rawV 2), fl (rawV 3), fl (rawV 4), fl (rawV 5), fl (rawV 6),
    fl (rawV 7), fl (rawV 8), fl (rawV 9), fl (rawV 10), fl (rawV 11), fl (rawV 12)⟩
  let qwVec : Vec13 := ⟨fl (rawW 0),
    fl (rawW 1), fl (rawW 2), fl (rawW 3), fl (rawW 4), fl (rawW 5), fl (rawW 6),
    fl (rawW 7), fl (rawW 8), fl (rawW 9), fl (rawW 10), fl (rawW 11), fl (rawW 12)⟩
  suffices hsuff :
      (evalVec13R q0Vec s + v * evalVec13R qvVec s + w * evalVec13R qwVec s) * (D2 : ℝ) ≤
      (2 : ℝ) ^ truncBits * (∑ k ∈ Finset.range 13, ((raw0 k : ℝ) + v * (rawV k : ℝ) + w * (rawW k : ℝ)) * s ^ k) by
    rw [hraw_eq] at hsuff
    have hgoal : evalVec13R q0Vec s + v * evalVec13R qvVec s + w * evalVec13R qwVec s ≤
        ((((u * (T.a0 : ℝ) + v * (T.a1 : ℝ) + w * (T.a2 : ℝ)) / (T.den : ℝ)) * evalPoly1D A_d y +
          ((u * (T.b0 : ℝ) + v * (T.b1 : ℝ) + w * (T.b2 : ℝ)) / (T.den : ℝ)) * evalPoly1D B_d y) / (denP : ℝ) +
          evalPoly1D C_d y / (denC : ℝ)) * (2 : ℝ) ^ truncBits := by nlinarith
    exact hgoal
  have heven : ∀ (c : ℤ) (coeff : ℝ), 0 ≤ coeff →
      ((fl c : ℤ) : ℝ) * (D2 : ℝ) * coeff ≤ (2 : ℝ) ^ truncBits * (c : ℝ) * coeff := by
    intro c coeff hc
    have h1 := ediv_mul_le_real (intShiftL c truncBits) hD2
    have hcast : ((intShiftL c truncBits : ℤ) : ℝ) = (c : ℝ) * (2 : ℝ) ^ truncBits := by
      rw [intShiftL_eq]; push_cast; ring
    have h2 : ((fl c : ℤ) : ℝ) * (D2 : ℝ) ≤ (2 : ℝ) ^ truncBits * (c : ℝ) := by
      dsimp only [fl, d2Int]; linarith
    nlinarith
  have hodd : ∀ (c : ℤ) (coeff : ℝ), -1 ≤ coeff →
      ((fl c : ℤ) : ℝ) * (D2 : ℝ) * coeff ≤
        (2 : ℝ) ^ truncBits * (c : ℝ) * coeff + ((rem c : ℤ) : ℝ) := by
    intro c coeff hc
    have h1 : Int.ediv (intShiftL c truncBits) (D2 : ℤ) * (D2 : ℤ) +
        Int.emod (intShiftL c truncBits) (D2 : ℤ) = intShiftL c truncBits :=
      Int.ediv_mul_add_emod _ _
    have h2 : 0 ≤ Int.emod (intShiftL c truncBits) (D2 : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hD2.ne')
    have h1r : ((fl c : ℤ) : ℝ) * (D2 : ℝ) + ((rem c : ℤ) : ℝ) = (c : ℝ) * (2 : ℝ) ^ truncBits := by
      dsimp only [fl, rem, d2Int]
      rw [Int.ofNat_eq_natCast]
      have hcast : ((intShiftL c truncBits : ℤ) : ℝ) = (c : ℝ) * (2 : ℝ) ^ truncBits := by
        rw [intShiftL_eq]; push_cast; ring
      have h1r' : ((Int.ediv (intShiftL c truncBits) (D2 : ℤ) : ℤ) : ℝ) * (D2 : ℝ) +
          ((Int.emod (intShiftL c truncBits) (D2 : ℤ) : ℤ) : ℝ) = ((intShiftL c truncBits : ℤ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have h2r : (0 : ℝ) ≤ ((rem c : ℤ) : ℝ) := by
      dsimp only [rem, d2Int]; rw [Int.ofNat_eq_natCast]; exact_mod_cast h2
    nlinarith
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs1, hs2⟩
  have hspow_ge : ∀ m : ℕ, -1 ≤ s ^ (2 * m + 1) := fun m => by
    have h1 : |s ^ (2 * m + 1)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs_abs
    exact (abs_le.mp h1).1
  have hv1 : v ≤ 1 := by linarith
  have hw1 : w ≤ 1 := by linarith
  have hv_odd : ∀ m : ℕ, -1 ≤ v * s ^ (2 * m + 1) := fun m => by
    have := hspow_ge m; nlinarith
  have hw_odd : ∀ m : ℕ, -1 ≤ w * s ^ (2 * m + 1) := fun m => by
    have := hspow_ge m; nlinarith
  have hq00 : ((q0Vec.v0 : ℤ) : ℝ) * (D2 : ℝ) ≤
      (2 : ℝ) ^ truncBits * (raw0 0 : ℝ) -
      ((((rem (raw0 1) : ℤ) : ℝ) + ((rem (raw0 3) : ℤ) : ℝ) + ((rem (raw0 5) : ℤ) : ℝ) +
        ((rem (raw0 7) : ℤ) : ℝ) + ((rem (raw0 9) : ℤ) : ℝ) + ((rem (raw0 11) : ℤ) : ℝ)) +
       (((rem (rawV 1) : ℤ) : ℝ) + ((rem (rawV 3) : ℤ) : ℝ) + ((rem (rawV 5) : ℤ) : ℝ) +
        ((rem (rawV 7) : ℤ) : ℝ) + ((rem (rawV 9) : ℤ) : ℝ) + ((rem (rawV 11) : ℤ) : ℝ)) +
       (((rem (rawW 1) : ℤ) : ℝ) + ((rem (rawW 3) : ℤ) : ℝ) + ((rem (rawW 5) : ℤ) : ℝ) +
        ((rem (rawW 7) : ℤ) : ℝ) + ((rem (rawW 9) : ℤ) : ℝ) + ((rem (rawW 11) : ℤ) : ℝ))) := by
    have h1 := ediv_mul_le_real (Int.sub (intShiftL (raw0 0) truncBits) errOdd) hD2
    have hcast : ((Int.sub (intShiftL (raw0 0) truncBits) errOdd : ℤ) : ℝ) =
        (2 : ℝ) ^ truncBits * (raw0 0 : ℝ) -
        ((((rem (raw0 1) : ℤ) : ℝ) + ((rem (raw0 3) : ℤ) : ℝ) + ((rem (raw0 5) : ℤ) : ℝ) +
          ((rem (raw0 7) : ℤ) : ℝ) + ((rem (raw0 9) : ℤ) : ℝ) + ((rem (raw0 11) : ℤ) : ℝ)) +
         (((rem (rawV 1) : ℤ) : ℝ) + ((rem (rawV 3) : ℤ) : ℝ) + ((rem (rawV 5) : ℤ) : ℝ) +
          ((rem (rawV 7) : ℤ) : ℝ) + ((rem (rawV 9) : ℤ) : ℝ) + ((rem (rawV 11) : ℤ) : ℝ)) +
         (((rem (rawW 1) : ℤ) : ℝ) + ((rem (rawW 3) : ℤ) : ℝ) + ((rem (rawW 5) : ℤ) : ℝ) +
          ((rem (rawW 7) : ℤ) : ℝ) + ((rem (rawW 9) : ℤ) : ℝ) + ((rem (rawW 11) : ℤ) : ℝ))) := by
      simp only [errOdd, err0, errV, errW, int_sub_eq, int_add_eq, intShiftL_eq]
      push_cast; ring
    change ((Int.ediv (Int.sub (intShiftL (raw0 0) truncBits) errOdd) (Int.ofNat D2) : ℤ) : ℝ) * (D2 : ℝ) ≤ _
    linarith
  have e02 := heven (raw0 2) (s ^ 2) (sq_nonneg s)
  have e04 := heven (raw0 4) (s ^ 4) (by positivity)
  have e06 := heven (raw0 6) (s ^ 6) (by positivity)
  have e08 := heven (raw0 8) (s ^ 8) (by positivity)
  have e010 := heven (raw0 10) (s ^ 10) (by positivity)
  have e012 := heven (raw0 12) (s ^ 12) (by positivity)
  have ev0 := heven (rawV 0) v hv
  have ev2 := heven (rawV 2) (v * s ^ 2) (by positivity)
  have ev4 := heven (rawV 4) (v * s ^ 4) (by positivity)
  have ev6 := heven (rawV 6) (v * s ^ 6) (by positivity)
  have ev8 := heven (rawV 8) (v * s ^ 8) (by positivity)
  have ev10 := heven (rawV 10) (v * s ^ 10) (by positivity)
  have ev12 := heven (rawV 12) (v * s ^ 12) (by positivity)
  have ew0 := heven (rawW 0) w hw
  have ew2 := heven (rawW 2) (w * s ^ 2) (by positivity)
  have ew4 := heven (rawW 4) (w * s ^ 4) (by positivity)
  have ew6 := heven (rawW 6) (w * s ^ 6) (by positivity)
  have ew8 := heven (rawW 8) (w * s ^ 8) (by positivity)
  have ew10 := heven (rawW 10) (w * s ^ 10) (by positivity)
  have ew12 := heven (rawW 12) (w * s ^ 12) (by positivity)
  have o01 := hodd (raw0 1) s hs1
  have o03 := hodd (raw0 3) (s ^ 3) (hspow_ge 1)
  have o05 := hodd (raw0 5) (s ^ 5) (hspow_ge 2)
  have o07 := hodd (raw0 7) (s ^ 7) (hspow_ge 3)
  have o09 := hodd (raw0 9) (s ^ 9) (hspow_ge 4)
  have o011 := hodd (raw0 11) (s ^ 11) (hspow_ge 5)
  have ov1 := hodd (rawV 1) (v * s) (by simpa using hv_odd 0)
  have ov3 := hodd (rawV 3) (v * s ^ 3) (hv_odd 1)
  have ov5 := hodd (rawV 5) (v * s ^ 5) (hv_odd 2)
  have ov7 := hodd (rawV 7) (v * s ^ 7) (hv_odd 3)
  have ov9 := hodd (rawV 9) (v * s ^ 9) (hv_odd 4)
  have ov11 := hodd (rawV 11) (v * s ^ 11) (hv_odd 5)
  have ow1 := hodd (rawW 1) (w * s) (by simpa using hw_odd 0)
  have ow3 := hodd (rawW 3) (w * s ^ 3) (hw_odd 1)
  have ow5 := hodd (rawW 5) (w * s ^ 5) (hw_odd 2)
  have ow7 := hodd (rawW 7) (w * s ^ 7) (hw_odd 3)
  have ow9 := hodd (rawW 9) (w * s ^ 9) (hw_odd 4)
  have ow11 := hodd (rawW 11) (w * s ^ 11) (hw_odd 5)
  simp only [evalVec13R, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one, mul_one]
  linarith

/-! ## Section 3: Lifting `evalTruncPacked` into `Vec13P` -/

lemma sum_natAbs_get2D_le_l1Poly2D (QF : Poly2DInt) :
    ∑ d ∈ Finset.range 9, ∑ iw ∈ Finset.range (d + 1), (get2D QF (d - iw) iw).natAbs ≤ l1Poly2D QF := by
  have hrow_sum : ∀ (P : Poly2DInt) (ib : ℕ),
      ∑ ia ∈ Finset.range (9 - ib), (get2D P ia ib).natAbs ≤
        match listGet? P ib with | none => 0 | some r => l1Row r := by
    intro P ib
    cases hg : listGet? P ib with
    | none => simp [get2D, hg]
    | some r =>
      have hge : ∀ (r : Poly1DInt) (m : ℕ), ∑ ia ∈ Finset.range m, (get1D r ia).natAbs ≤ l1Row r := by
        intro r; induction r with
        | nil => intro m; simp [get1D, l1Row]
        | cons c r ih =>
          intro m; cases m with
          | zero => simp
          | succ m' =>
            rw [Finset.sum_range_succ']; simp only [get1D, l1Row, nat_add_eq]
            have := ih m'; omega
      simpa [get2D, hg] using hge r (9 - ib)
  have hlist_sum : ∀ (P : Poly2DInt) (m : ℕ),
      ∑ ib ∈ Finset.range m, (match listGet? P ib with | none => 0 | some r => l1Row r) ≤ l1Poly2D P := by
    intro P; induction P with
    | nil => intro m; simp [listGet?, l1Poly2D]
    | cons r rs ih =>
      intro m; cases m with
      | zero => simp
      | succ m' =>
        rw [Finset.sum_range_succ']; simp only [listGet?, l1Poly2D, nat_add_eq]
        have := ih m'; omega
  have hreidx : ∑ d ∈ Finset.range 9, ∑ iw ∈ Finset.range (d + 1), (get2D QF (d - iw) iw).natAbs =
      ∑ ib ∈ Finset.range 9, ∑ ia ∈ Finset.range (9 - ib), (get2D QF ia ib).natAbs := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  rw [hreidx]
  exact (Finset.sum_le_sum fun ib _ => hrow_sum QF ib).trans (hlist_sum QF 9)

/-- Lift `evalHom8Lin` into a degree-8 homogeneous polynomial in `P3`. -/
lemma evalHom8Lin_sound (B : ℕ) (c0 cv cw : ℤ) :
    let P : P3 := (C c0 * SAB3 + C cv * V3 + C cw * W3) * SAB3 ^ 7
    P.IsHomogeneous 8 ∧
    keval B P = evalHom8Lin (mkCtx2D B) c0 cv cw ∧
    polyL1 P ≤ 6561 * (c0.natAbs + cv.natAbs + cw.natAbs) ∧
    ∀ u v w : ℝ, u + v + w = 1 → reval u v w P = (c0 : ℝ) + (cv : ℝ) * v + (cw : ℝ) * w := by
  intro P
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((isHomog_C_mul _ isHomog_SAB3).add (isHomog_C_mul _ isHomog_V3)).add
      (isHomog_C_mul _ isHomog_W3)).mul (isHomog_pow isHomog_SAB3 7)
  · unfold evalHom8Lin
    split_ifs with h0
    · simp only [Bool.and_eq_true, intIsZero_iff] at h0
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
      simp [P]
    · simp only [P, keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3, keval_SAB3,
        mulSAB7_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq, int_add_eq,
        two_pow_nine_mul]
  · have h1 : polyL1 (C c0 * SAB3 + C cv * V3 + C cw * W3) ≤ 3 * (c0.natAbs + cv.natAbs + cw.natAbs) := by
      have ha := polyL1_add (C c0 * SAB3 + C cv * V3) (C cw * W3)
      have hb := polyL1_add (C c0 * SAB3) (C cv * V3)
      have hc := polyL1_C_mul_SAB3 c0
      have hd : polyL1 (C cv * V3) = cv.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
      have he : polyL1 (C cw * W3) = cw.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
      omega
    calc polyL1 P
        ≤ polyL1 (C c0 * SAB3 + C cv * V3 + C cw * W3) * polyL1 (SAB3 ^ 7) := polyL1_mul _ _
      _ ≤ (3 * (c0.natAbs + cv.natAbs + cw.natAbs)) * 3 ^ 7 :=
          Nat.mul_le_mul h1 (polyL1_SAB3_pow 7)
      _ = 6561 * (c0.natAbs + cv.natAbs + cw.natAbs) := by ring
  · intro u v w hsum
    simp only [P, reval_add, reval_mul, reval_pow, reval_C, reval_V3, reval_W3, reval_SAB3, hsum]
    ring

private lemma keval_sum {ι : Type*} (B : ℕ) (s : Finset ι) (f : ι → P3) :
    keval B (∑ i ∈ s, f i) = ∑ i ∈ s, keval B (f i) := by
  unfold keval; exact map_sum _ _ _

private lemma reval_sum {ι : Type*} (u v w : ℝ) (s : Finset ι) (f : ι → P3) :
    reval u v w (∑ i ∈ s, f i) = ∑ i ∈ s, reval u v w (f i) := by
  unfold reval; exact map_sum _ _ _

/-- Lift `evalHom8F` into a degree-8 homogeneous polynomial in `P3`. -/
lemma evalHom8F_sound (B : ℕ) {QF : Poly2DInt} (hQF : degLe2D QF 8) :
    ∃ PF : P3, PF.IsHomogeneous 8 ∧
      keval B PF = evalHom8F (mkCtx2D B) QF ∧
      polyL1 PF ≤ 6561 * l1Poly2D QF ∧
      ∀ u v w : ℝ, u + v + w = 1 → reval u v w PF = evalPoly2D QF v w := by
  let sdP : ℕ → P3 := fun d =>
    ∑ iw ∈ Finset.range (d + 1), C (get2D QF (d - iw) iw) * V3 ^ (d - iw) * W3 ^ iw
  let PF : P3 := ∑ d ∈ Finset.range 9, sdP d * SAB3 ^ (8 - d)
  let slot : ℕ → ℕ → ℤ := fun iv iw =>
    let c := get2D QF iv iw
    if intIsZero c then 0
    else intShiftL c (Nat.add (Nat.mul iv (mkCtx2D B).B) (Nat.mul iw (mkCtx2D B).B9))
  refine ⟨PF, ?_, ?_, ?_, ?_⟩
  · have hsd : ∀ d, (sdP d).IsHomogeneous d := fun d => by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun iw hiw => ?_
      rw [Finset.mem_range] at hiw
      have hvw : (V3 ^ (d - iw) * W3 ^ iw).IsHomogeneous d := by
        have h1 := (isHomog_pow isHomog_V3 (d - iw)).mul (isHomog_pow isHomog_W3 iw)
        simpa [one_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ hiw)] using h1
      simpa [mul_assoc] using isHomog_C_mul (get2D QF (d - iw) iw) hvw
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [Finset.mem_range] at hd
    have h1 := (hsd d).mul (isHomog_pow isHomog_SAB3 (8 - d))
    simpa [one_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ hd)] using h1
  · have hslot : ∀ iv iw, slot iv iw =
        get2D QF iv iw * ((2 : ℤ) ^ B) ^ iv * (((2 : ℤ) ^ B) ^ 9) ^ iw := by
      intro iv iw
      dsimp only [slot]
      split_ifs with h0
      · rw [(intIsZero_iff _).mp h0]; ring
      · simp only [intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq, nat_add_eq, nat_mul_eq, pow_add]
        have hp1 : (2 : ℤ) ^ (iv * B) = ((2 : ℤ) ^ B) ^ iv := by rw [mul_comm, pow_mul]
        have hp2 : (2 : ℤ) ^ (iw * (9 * B)) = (((2 : ℤ) ^ B) ^ 9) ^ iw := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        rw [hp1, hp2]; ring
    have hsd_k : ∀ d, keval B (sdP d) = evalHom8F.sumDeg slot d d 0 := by
      intro d
      have hgo : ∀ (m : ℕ) (acc : ℤ),
          evalHom8F.sumDeg slot d m acc =
            acc + ∑ iw ∈ Finset.range (m + 1),
              get2D QF (d - iw) iw * ((2 : ℤ) ^ B) ^ (d - iw) * (((2 : ℤ) ^ B) ^ 9) ^ iw := by
        intro m
        induction m with
        | zero =>
          intro acc
          rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
          simp only [evalHom8F.sumDeg, Nat.sub_zero, int_add_eq, hslot]
        | succ m ih =>
          intro acc
          unfold evalHom8F.sumDeg
          rw [ih]
          conv_rhs => rw [Finset.sum_range_succ]
          simp only [int_add_eq, nat_add_eq, hslot]
          rw [show Nat.sub d (m + 1) = d - (m + 1) from rfl]
          ring
      rw [hgo d 0, zero_add]
      simp only [sdP, keval_sum, keval_mul, keval_pow, keval_C, keval_V3, keval_W3]
    unfold evalHom8F
    dsimp only [PF]
    rw [keval_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      keval_mul, keval_pow, keval_SAB3, Nat.sub_zero, mulSAB_eq, int_add_eq]
    have hs0 := hsd_k 0; have hs1 := hsd_k 1; have hs2 := hsd_k 2; have hs3 := hsd_k 3
    have hs4 := hsd_k 4; have hs5 := hsd_k 5; have hs6 := hsd_k 6; have hs7 := hsd_k 7
    have hs8 := hsd_k 8
    dsimp only [slot] at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    ring
  · calc polyL1 PF
        ≤ ∑ d ∈ Finset.range 9, polyL1 (sdP d * SAB3 ^ (8 - d)) := polyL1_sum_le _ _
      _ ≤ ∑ d ∈ Finset.range 9, ∑ iw ∈ Finset.range (d + 1),
            (get2D QF (d - iw) iw).natAbs * 6561 := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_range] at hd
          have h1 : polyL1 (sdP d * SAB3 ^ (8 - d)) ≤ polyL1 (sdP d) * 3 ^ (8 - d) :=
            (polyL1_mul _ _).trans (Nat.mul_le_mul_left _ (polyL1_SAB3_pow (8 - d)))
          have h2 : polyL1 (sdP d) ≤ ∑ iw ∈ Finset.range (d + 1), (get2D QF (d - iw) iw).natAbs := by
            refine (polyL1_sum_le _ _).trans (Finset.sum_le_sum fun iw _ => ?_)
            have : C (get2D QF (d - iw) iw) * V3 ^ (d - iw) * W3 ^ iw =
                C (get2D QF (d - iw) iw) * (V3 ^ (d - iw) * W3 ^ iw) := by ring
            rw [this]
            exact polyL1_C_mul_VW _ _ _
          have h3 : 3 ^ (8 - d) ≤ 6561 := by
            calc 3 ^ (8 - d) ≤ 3 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 6561 := by norm_num
          calc polyL1 (sdP d * SAB3 ^ (8 - d))
              ≤ (∑ iw ∈ Finset.range (d + 1), (get2D QF (d - iw) iw).natAbs) * 6561 :=
                h1.trans (Nat.mul_le_mul h2 h3)
            _ = ∑ iw ∈ Finset.range (d + 1), (get2D QF (d - iw) iw).natAbs * 6561 := by
                rw [Finset.sum_mul]
      _ = 6561 * ∑ d ∈ Finset.range 9, ∑ iw ∈ Finset.range (d + 1), (get2D QF (d - iw) iw).natAbs := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun iw _ => mul_comm _ _
      _ ≤ 6561 * l1Poly2D QF := Nat.mul_le_mul_left 6561 (sum_natAbs_get2D_le_l1Poly2D QF)
  · intro u v w hsum
    simp only [PF, sdP, reval_sum, reval_mul, reval_pow, reval_C, reval_V3, reval_W3, reval_SAB3,
      hsum, one_pow, mul_one]
    rw [evalPoly2D_eq_sum hQF]
    have hreidx : ∑ d ∈ Finset.range 9, ∑ iw ∈ Finset.range (d + 1),
          (get2D QF (d - iw) iw : ℝ) * v ^ (d - iw) * w ^ iw =
        ∑ ib ∈ Finset.range 9,
          (∑ ia ∈ Finset.range (9 - ib), (get2D QF ia ib : ℝ) * v ^ ia) * w ^ ib := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring
    rw [hreidx]
    refine Finset.sum_congr rfl fun ib hib => ?_
    rw [Finset.mem_range] at hib
    congr 1
    have hrow_deg : degLe1D (match listGet? QF ib with | none => [] | some r => r) (8 - ib) := by
      intro k hk
      have hz := hQF k ib (by omega)
      unfold get2D at hz
      cases hg : listGet? QF ib with
      | none => rfl
      | some r => rw [hg] at hz; exact hz
    have h9 : 9 - ib = 8 - ib + 1 := by omega
    rw [h9]
    cases hg : listGet? QF ib with
    | none =>
      simp only [evalPoly1D, get2D, hg, Int.cast_zero, zero_mul, Finset.sum_const_zero]
    | some r =>
      have hr : degLe1D r (8 - ib) := by simpa [hg] using hrow_deg
      rw [evalPoly1D_eq_sum hr v]
      refine Finset.sum_congr rfl fun ia _ => ?_
      simp [get2D, hg]

/-- **Master `evalTruncPacked` lift**: returns `vp : Vec13P` matching `evalTruncPacked`
with exact `L¹` bound and real evaluation `evalPoly2D QF v w + evalVec13R q0 s + v·evalVec13R qv s + w·evalVec13R qw s`. -/
theorem evalTruncPacked_sound (B : ℕ) {QF : Poly2DInt} (hQF : degLe2D QF 8) (q0 qv qw : Vec13) :
    ∃ vp : Vec13P, vp.homog8 ∧
      vp.toVec13 B = (evalTruncPacked (mkCtx2D B) QF q0 qv qw).1 ∧
      vp.l1 ≤ (evalTruncPacked (mkCtx2D B) QF q0 qv qw).2 ∧
      ∀ u v w s : ℝ, u + v + w = 1 →
        vp.evalR u v w s = evalPoly2D QF v w + evalVec13R q0 s + v * evalVec13R qv s + w * evalVec13R qw s := by
  obtain ⟨PF, hPFh, hPFk, hPFl1, hPFr⟩ := evalHom8F_sound B hQF
  let linP (c0 cv cw : ℤ) : P3 := (C c0 * SAB3 + C cv * V3 + C cw * W3) * SAB3 ^ 7
  let vp : Vec13P :=
    ⟨PF + linP q0.v0 qv.v0 qw.v0,
     linP q0.v1 qv.v1 qw.v1, linP q0.v2 qv.v2 qw.v2, linP q0.v3 qv.v3 qw.v3,
     linP q0.v4 qv.v4 qw.v4, linP q0.v5 qv.v5 qw.v5, linP q0.v6 qv.v6 qw.v6,
     linP q0.v7 qv.v7 qw.v7, linP q0.v8 qv.v8 qw.v8, linP q0.v9 qv.v9 qw.v9,
     linP q0.v10 qv.v10 qw.v10, linP q0.v11 qv.v11 qw.v11, linP q0.v12 qv.v12 qw.v12⟩
  have hL := evalHom8Lin_sound B
  refine ⟨vp, ?_, ?_, ?_, ?_⟩
  · exact ⟨hPFh.add (hL q0.v0 qv.v0 qw.v0).1,
      (hL q0.v1 qv.v1 qw.v1).1, (hL q0.v2 qv.v2 qw.v2).1, (hL q0.v3 qv.v3 qw.v3).1,
      (hL q0.v4 qv.v4 qw.v4).1, (hL q0.v5 qv.v5 qw.v5).1, (hL q0.v6 qv.v6 qw.v6).1,
      (hL q0.v7 qv.v7 qw.v7).1, (hL q0.v8 qv.v8 qw.v8).1, (hL q0.v9 qv.v9 qw.v9).1,
      (hL q0.v10 qv.v10 qw.v10).1, (hL q0.v11 qv.v11 qw.v11).1, (hL q0.v12 qv.v12 qw.v12).1⟩
  · simp only [vp, linP, Vec13P.toVec13, evalTruncPacked, keval_add, int_add_eq, hPFk,
      (hL q0.v0 qv.v0 qw.v0).2.1, (hL q0.v1 qv.v1 qw.v1).2.1, (hL q0.v2 qv.v2 qw.v2).2.1,
      (hL q0.v3 qv.v3 qw.v3).2.1, (hL q0.v4 qv.v4 qw.v4).2.1, (hL q0.v5 qv.v5 qw.v5).2.1,
      (hL q0.v6 qv.v6 qw.v6).2.1, (hL q0.v7 qv.v7 qw.v7).2.1, (hL q0.v8 qv.v8 qw.v8).2.1,
      (hL q0.v9 qv.v9 qw.v9).2.1, (hL q0.v10 qv.v10 qw.v10).2.1, (hL q0.v11 qv.v11 qw.v11).2.1,
      (hL q0.v12 qv.v12 qw.v12).2.1]
  · unfold Vec13P.l1 evalTruncPacked l1Vec13
    dsimp only [vp, linP]
    have h0 := (polyL1_add PF _).trans (Nat.add_le_add hPFl1 (hL q0.v0 qv.v0 qw.v0).2.2.1)
    have h1 := (hL q0.v1 qv.v1 qw.v1).2.2.1
    have h2 := (hL q0.v2 qv.v2 qw.v2).2.2.1
    have h3 := (hL q0.v3 qv.v3 qw.v3).2.2.1
    have h4 := (hL q0.v4 qv.v4 qw.v4).2.2.1
    have h5 := (hL q0.v5 qv.v5 qw.v5).2.2.1
    have h6 := (hL q0.v6 qv.v6 qw.v6).2.2.1
    have h7 := (hL q0.v7 qv.v7 qw.v7).2.2.1
    have h8 := (hL q0.v8 qv.v8 qw.v8).2.2.1
    have h9 := (hL q0.v9 qv.v9 qw.v9).2.2.1
    have h10 := (hL q0.v10 qv.v10 qw.v10).2.2.1
    have h11 := (hL q0.v11 qv.v11 qw.v11).2.2.1
    have h12 := (hL q0.v12 qv.v12 qw.v12).2.2.1
    simp only [nat_add_eq, nat_mul_eq]
    omega
  · intro u v w s hsum
    simp only [vp, linP, Vec13P.evalR, evalVec13R, reval_add, hPFr u v w hsum,
      (hL q0.v0 qv.v0 qw.v0).2.2.2 u v w hsum, (hL q0.v1 qv.v1 qw.v1).2.2.2 u v w hsum,
      (hL q0.v2 qv.v2 qw.v2).2.2.2 u v w hsum, (hL q0.v3 qv.v3 qw.v3).2.2.2 u v w hsum,
      (hL q0.v4 qv.v4 qw.v4).2.2.2 u v w hsum, (hL q0.v5 qv.v5 qw.v5).2.2.2 u v w hsum,
      (hL q0.v6 qv.v6 qw.v6).2.2.2 u v w hsum, (hL q0.v7 qv.v7 qw.v7).2.2.2 u v w hsum,
      (hL q0.v8 qv.v8 qw.v8).2.2.2 u v w hsum, (hL q0.v9 qv.v9 qw.v9).2.2.2 u v w hsum,
      (hL q0.v10 qv.v10 qw.v10).2.2.2 u v w hsum, (hL q0.v11 qv.v11 qw.v11).2.2.2 u v w hsum,
      (hL q0.v12 qv.v12 qw.v12).2.2.2 u v w hsum]
    ring

end YuQ9.Cert.Poly3D


