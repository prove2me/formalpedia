-- Prove2me | Definitions.hex_a3.hex_54.Def_YuQ9_Interior_SlabSoundCore
-- name    : YuQ9_Interior_SlabSoundCore
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T16:49:19.369872+00:00
-- url     : https://prove2.me/theorems/a354f97e-0be9-5301-9f99-e9af1c0385ce
-- title:
--   YuQ9.Interior.SlabSoundCore: verbatim lift of upstream YuQ9/Interior/SlabSoundCore.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Interior/SlabSoundCore.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 13 public constants. The header carries only the provider cards the body actually needs, and the whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_04.hex_52.Def_YuQ9_Cert_LeafPolyBridge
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Data.Fintype.Fin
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
import Mathlib.Data.Nat.Choose.Sum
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
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Interior.SlabSoundCore`: Core Soundness Combinators for Interior Slabs (`q9_cover.json.gz`)

Provides zero-`sorry`, zero-`native_decide` bridge combinators connecting already-compiled
`Slab{K:02d}Poly3D` (`decide +kernel` 3D positivity shards) and `Part3D` root-grid partition
certificates to `SlabStrict` (without importing heavy exterior `Poly3D`/Fourier shards!).
`YuQ9.Interior.Assembly` connects `SlabStrict (3/20) (15/16)` directly to
`YuQ9.Exterior.InteriorBoxStrict` and `YuQ9.Exterior.monotoneQ9Strict_of_interior_uncond`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open QStab
open YuQ9.Base97
open YuQ9.Cert
open YuQ9.Cert.Poly3D
open YuQ9.Cert.LeafPolyBridge

/-- Strict `q = 9` stability on the interior `ρ`-slab `[rLo, rHi]` intersected with the
compact interior box `β ∈ [0, 15/16], v ∈ [0, 29/32], β² + v ∈ [2/5, 29/32]`. -/
def SlabStrict (rLo rHi : ℝ) : Prop :=
  ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N} {ρ : ℝ},
    YuQ9.Spec.IsBalanced g → YuQ9.Spec.IsBoolean g → YuQ9.Bridge.IsMonotone g →
    (∀ i : Fin N, |QStab.fc g {i}| ≤ QStab.fc g {i₀}) →
    (0 ≤ QStab.fc g {i₀} ∧ QStab.fc g {i₀} ≤ 15 / 16) →
    (0 ≤ QStab.W1 g - QStab.fc g {i₀} ^ 2 ∧ QStab.W1 g - QStab.fc g {i₀} ^ 2 ≤ 29 / 32) →
    (2 / 5 ≤ QStab.W1 g ∧ QStab.W1 g ≤ 29 / 32) →
    rLo ≤ ρ → ρ ≤ rHi →
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ

/-- Exact unweighted Lorenz hinge expression for channel `ch` at `(r0, tau)`. -/
noncomputable def lorenzChanHingeReal (r0 : ℝ) (ch : LorenzChan) (tau a b : ℝ) : ℝ :=
  match ch with
  | .b       => max 0 (b - tau)
  | .oneSubB => max 0 (1 - b - tau)
  | .u       => (1 / 2) * max 0 ((1 + a - b) / 2 - tau) + (1 / 2) * max 0 ((1 - a - b) / 2 - tau)
  | .v       => (1 / 2) * max 0 ((1 + a + b) / 2 - tau) + (1 / 2) * max 0 ((1 - a + b) / 2 - tau)
  | .f       => (1 / 4) * max 0 ((1 + a + r0 * b) / 2 - tau) +
                (1 / 4) * max 0 ((1 - a - r0 * b) / 2 - tau) +
                (1 / 4) * max 0 ((1 + a - r0 * b) / 2 - tau) +
                (1 / 4) * max 0 ((1 - a + r0 * b) / 2 - tau)

/-- Unweighted Lorenz channel upper bound on `[0, r0] × [bLo, bHi]`:
exact typed seam for Track F2 (`YuQ9.Ell.SOSChannelSound`). -/
def LorenzBoundValid (r0 bLo bHi : ℝ) (ch : LorenzChan) (tau rhs : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι) (r : ℝ),
    0 ≤ r → r ≤ r0 → bLo ≤ S.β → S.β ≤ bHi →
    E (fun z => lorenzChanHingeReal r0 ch tau (S.a r z) (S.b r z)) ≤ rhs

lemma lorenzCutPolyReal_eq_mul (r0 : ℝ) (u : LorenzCutUse) (a b : ℝ) :
    lorenzCutPolyReal r0 u a b =
      Base97Sound.ratReal u.w * lorenzChanHingeReal r0 u.ch (Base97Sound.ratReal u.tau) a b := by
  unfold lorenzCutPolyReal lorenzChanHingeReal
  cases u.ch <;> ring

/-- Factors out nonnegative dual weight `u.w ≥ 0` from `LorenzCutValid` to unweighted `LorenzBoundValid`. -/
theorem lorenzCutValid_of_bound {r0 bLo bHi : ℝ} {u : LorenzCutUse}
    (hw_nn : 0 ≤ Base97Sound.ratReal u.w)
    (hb : LorenzBoundValid r0 bLo bHi u.ch (Base97Sound.ratReal u.tau) (Base97Sound.ratReal u.rhs)) :
    LorenzCutValid r0 bLo bHi u := by
  intro ι _ _ S r hr0 hrr0 hbLo hbHi
  have hrew : (fun z => lorenzCutPolyReal r0 u (S.a r z) (S.b r z)) =
      fun z => Base97Sound.ratReal u.w * lorenzChanHingeReal r0 u.ch (Base97Sound.ratReal u.tau) (S.a r z) (S.b r z) :=
    funext fun z => lorenzCutPolyReal_eq_mul r0 u (S.a r z) (S.b r z)
  rw [hrew, E_smul]
  exact mul_le_mul_of_nonneg_left (hb S r hr0 hrr0 hbLo hbHi) hw_nn

/-- Pure-`Bool` check that every Lorenz cut weight in a shard is nonnegative (`0 ≤ u.w`). -/
def shardLorenzWNonneg (lfs : List CertLeafData) : Bool :=
  lfs.all fun lf => lf.lorenz.all fun u => Base97Eval.qLe (0, 1) u.w

/-- Pure-`Bool` check across a list of shards that every Lorenz cut weight is nonnegative. -/
def shardsLorenzWNonneg (shs : List (List CertLeafData)) : Bool :=
  shs.all shardLorenzWNonneg

theorem shardLorenzWNonneg_sound {lfs : List CertLeafData} (h : shardLorenzWNonneg lfs = true) :
    ∀ lf ∈ lfs, ∀ u ∈ lf.lorenz, 0 ≤ Base97Sound.ratReal u.w := by
  intro lf hlf u hu
  have h1 := List.all_eq_true.mp h lf hlf
  have h2 := List.all_eq_true.mp h1 u hu
  have h3 := (Base97Sound.qLe_sound h2).2.2
  rwa [show Base97Sound.ratReal (0, 1) = 0 by unfold Base97Sound.ratReal; norm_num] at h3

/-- Generalized lockstep shard soundness supporting arbitrary active Lorenz cuts! -/
theorem checkShardAgainstPoly3D_sound_lorenz {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e) :
    ∀ {lfs : List CertLeafData} {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)},
      (∀ lf ∈ lfs, ∀ u ∈ lf.lorenz,
        LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →
      checkShardAgainstPoly3D fTable allow1 allow2 lfs entries = true →
      entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true →
      ∀ lf ∈ lfs, LeafCertified allow1 allow2 lf
  | [], _, _, _, _, _, h => nomatch h
  | lf :: lfs, (id1, c1, s1, cert1) :: (id2, c2, s2, cert2) :: (id3, c3, s3, cert3) :: es,
      hlor, hchk, hpoly, x, hx => by
    unfold checkShardAgainstPoly3D at hchk
    obtain ⟨_, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hchk
    obtain ⟨_, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
    obtain ⟨_, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
    obtain ⟨_, h4⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
    obtain ⟨_, h5⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
    obtain ⟨_, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
    obtain ⟨hleaf, hrest⟩ := (YuQ9.Cert.band_eq_true _ _).mp h6
    simp only [List.all_cons, Bool.and_eq_true] at hpoly
    obtain ⟨hp1, hp2, hp3, hprest⟩ := hpoly
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkCertLeaf_sound hfTable (hlor x (List.mem_cons_self ..)) hleaf hp1 hp2 hp3
    · exact checkShardAgainstPoly3D_sound_lorenz hfTable
        (fun y hy => hlor y (List.mem_cons_of_mem _ hy)) hrest hprest x hx'
  | _ :: _, [], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk
  | _ :: _, [_], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk
  | _ :: _, [_, _], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk

/-- Single-shard step combinator for zero-Lorenz interior slabs (`allow1 = true, allow2 = true`). -/
theorem shard_step_noLorenz {fTable : List FourierCutEntry}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List CertLeafData} {rest : List (List CertLeafData)}
    {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)}
    (hbr : checkShardAgainstPoly3D fTable true true sh entries = true)
    (hpo : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true)
    (htail : rest.all shardNoLorenz = true → ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :
    (sh :: rest).all shardNoLorenz = true →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, LeafCertified true true lf := by
  intro hnl s hs
  simp only [List.all_cons, Bool.and_eq_true] at hnl
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkShardAgainstPoly3D_sound hfTable (shardNoLorenz_sound hnl.1) hbr hpo
  · exact htail hnl.2 s hs'

/-- Single-shard step combinator for active-Lorenz interior slabs (`allow1 = true, allow2 = true`). -/
theorem shard_step_lorenz {fTable : List FourierCutEntry}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List CertLeafData} {rest : List (List CertLeafData)}
    {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)}
    (hbr : checkShardAgainstPoly3D fTable true true sh entries = true)
    (hpo : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true)
    (htail : (∀ s ∈ rest, ∀ lf ∈ s, ∀ u ∈ lf.lorenz,
      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →
      ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :
    (∀ s ∈ sh :: rest, ∀ lf ∈ s, ∀ u ∈ lf.lorenz,
      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, LeafCertified true true lf := by
  intro hlor s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkShardAgainstPoly3D_sound_lorenz hfTable (hlor s (List.mem_cons_self ..)) hbr hpo
  · exact htail (fun s' hs'' => hlor s' (List.mem_cons_of_mem _ hs'')) s hs'

/-- Master zero-smooth interior slab theorem: turns a slab's contiguous `r`-subslab `RootGrid3D`
certificates + certified `leafShards` + `exclTable` into `SlabStrict domain.rLo.toReal domain.rHi.toReal`. -/
theorem slabStrict_of_std_slabs
    {domain : Box3D} {subSlabs : List Interval1Q}
    {exclTable : List FourierExclEntry} {leafShards : List (List CertLeafData)}
    (hbLo : domain.bLo.toReal = 0) (hbHi : domain.bHi.toReal = 15 / 16)
    (hvLo : domain.vLo.toReal = 0) (hvHi : domain.vHi.toReal = 29 / 32)
    (hCover : checkIntervals1D domain.rLo domain.rHi subSlabs = true)
    (hSubGrids : ∀ iv ∈ subSlabs, ∃ g : RootGrid3D ExtLeaf,
      checkRootGrid3D (checkExtLeaf true true exclTable leafShards)
        ⟨iv.lo, iv.hi, domain.bLo, domain.bHi, domain.vLo, domain.vHi⟩ g = true ∧
      gridNoW1Gt25 g = true)
    (hExclTable : ∀ e ∈ exclTable, FourierExclValid e)
    (hShardsCert : ∀ sh ∈ leafShards, ∀ lf ∈ sh, LeafCertified true true lf) :
    SlabStrict domain.rLo.toReal domain.rHi.toReal := by
  intro N g i₀ ρ hbal hB hmono hmax ⟨hβ_lo, hβ_hi⟩ ⟨hv_lo, hv_hi⟩ ⟨hW_lo, hW_hi⟩ hρ_lo hρ_hi
  have hmem : MemBox3D domain ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) :=
    ⟨hρ_lo, hρ_hi, by rw [hbLo]; exact hβ_lo, by rw [hbHi]; exact hβ_hi,
     by rw [hvLo]; exact hv_lo, by rw [hvHi]; exact hv_hi⟩
  have hleaf := checkExtLeaf_sound (allow1 := true) (allow2 := true) (guardGt25 := true)
    (exclTable := exclTable) (leafShards := leafShards)
    hExclTable hShardsCert hbal hB hmono hmax (fun _ => hW_hi) (fun _ => hW_lo) (fun h => by cases h)
  have hleaf' : ∀ (box : Box3D) (lf : ExtLeaf),
      YuQ9.Cert.band (isNotW1Gt25 lf) (checkExtLeaf true true exclTable leafShards box lf) = true →
      ∀ r β v, MemBox3D box r β v →
        β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
        YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
    intro box lf hok
    exact hleaf box lf (by simpa using hok)
  have hcov : ∀ r β v, MemBox3D domain r β v →
      β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
      YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
    refine slabCover3D_sharded hCover ?_
    intro iv hiv
    obtain ⟨grid, hok, hno⟩ := hSubGrids iv hiv
    exact rootGrid3D_sound hleaf' (checkRootGrid3D_strengthen_noW1Gt25 hok hno)
  exact hcov ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) hmem rfl rfl

/-- Glues two adjacent `SlabStrict` intervals `[a, b]` and `[b, c]` into `[a, c]`. -/
theorem slabStrict_trans {a b c : ℝ} (h1 : SlabStrict a b) (h2 : SlabStrict b c) :
    SlabStrict a c := by
  intro N g i₀ ρ hbal hB hmono hmax hβ hv hW hlo hhi
  rcases le_total ρ b with hle | hge
  · exact h1 hbal hB hmono hmax hβ hv hW hlo hle
  · exact h2 hbal hB hmono hmax hβ hv hW hge hhi

end YuQ9.Interior


