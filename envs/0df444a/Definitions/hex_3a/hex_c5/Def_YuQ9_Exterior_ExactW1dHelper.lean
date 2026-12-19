-- Prove2me | Definitions.hex_3a.hex_c5.Def_YuQ9_Exterior_ExactW1dHelper
-- name    : YuQ9_Exterior_ExactW1dHelper
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T19:34:02.401209+00:00
-- url     : https://prove2.me/theorems/3ac536fb-7b2c-5b1e-bc36-fa1c7723b779
-- title:
--   YuQ9.Exterior.ExactW1dHelper: verbatim lift of upstream YuQ9/Exterior/ExactW1dHelper.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Exterior/ExactW1dHelper.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 8 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_8a.hex_63.Def_YuQ9_Cert_FourierSound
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
import Mathlib.Combinatorics.Additive.Dissociation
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
import Mathlib.Data.Nat.Choose.Basic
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
import Mathlib.Data.Set.Basic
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
import Mathlib.Order.Filter.Defs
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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.ExactW1dHelper`: Zero-Rounding Exact-`ℚ` `W₁(d)` Cell Retilt Soundness

Provides exact real `ratReal` wrappers around `checkXtildeVExclLoop`, `checkXtildeExclLoop`,
`triv`, and `checkCellExcl`, eliminating the `2⁻⁹⁶` outward `Ball96` rounding loss in
`checkRetiltCell` when a cell bound equals `uGlob` identically (e.g. `1/20 = 1/20` in `C23`,
`17/250 = 17/250` in `C24`, `13/200 = 13/200` in `C33`, `20387/81920` in `C41`,
`975/4096` in `C43`).
-/

set_option autoImplicit false

namespace YuQ9.Exterior.ExactW1d

open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Cert.FourierSound YuQ9.Fourier

/-- Exact real `x̃_V` bound from `checkXtildeVExclLoop` (zero `Ball96` retilt loss!). -/
theorem xtildeVCap_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ uTV : QPair}
    {tail : List XtildeVExclPanel}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hchk : (if qLe (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) uTV then true
      else checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ uTV
        (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) tail) = true) :
    S.W1d + (S.v - ratReal vLoQ) ≤ ratReal uTV := by
  have htri := (trivXtildeVMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn
    hBlo hBhi hVlo hVhi).2
  cases hq : qLe (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) uTV
  · rw [hq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_contra hgt
    push Not at hgt
    exact checkXtildeVExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
      hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tail uTV hgt.le (Or.inr hgt) hchk
  · exact htri.trans (qLe_sound hq).2.2

/-- Exact real `x̃` bound from `checkXtildeExclLoop` (zero `Ball96` retilt loss!). -/
theorem xtildeCap_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ uT : QPair}
    {tail : List XtildeExclPanel}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hchk : (if qLe (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) uT then true
      else checkXtildeExclLoop bLoQ bHiQ vLoQ vHiQ uT
        (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) tail) = true) :
    S.W1d + 2 * ratReal bLoQ * (S.β - ratReal bLoQ) + (S.v - ratReal vLoQ) ≤ ratReal uT := by
  have htri := (trivXtildeMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hBlo hBhi hVlo hVhi).2
  have hx_le : S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal uT := by
    cases hq : qLe (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) uT
    · rw [hq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_contra hgt
      push Not at hgt
      exact checkXtildeExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
        hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tail (xPrevQ := uT) hgt.le (Or.inr hgt) hchk
    · exact htri.trans (qLe_sound hq).2.2
  have hsq : 2 * ratReal bLoQ * (S.β - ratReal bLoQ) ≤ S.β ^ 2 - ratReal bLoQ ^ 2 := by
    nlinarith [sq_nonneg (S.β - ratReal bLoQ)]
  linarith

/-- Exact real trivial Parseval bound `W₁(d) ≤ 1 - β² - v`. -/
theorem w1d_triv_parseval {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι) :
    S.W1d ≤ 1 - S.β ^ 2 - S.v := by
  have hbud := S.abs_Delta_le_budget
  linarith [abs_nonneg S.Delta]

/-- Exact real `W₁(d) ≤ β (1 - β)`. -/
theorem w1d_triv_b1mb {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι) :
    S.W1d ≤ S.β * (1 - S.β) :=
  w1d_le_beta_mul_one_sub S

/-- Pure-`ℝ` retilt for `xtildeVCap` (local slope `0` in `β`, `1` in `v`). -/
theorem xtildeV_retilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 uTV : ℝ)
    (hB0 : b0 ≤ S.β) (hB1 : S.β ≤ b1) (hV0 : v0 ≤ S.v) (hV1 : S.v ≤ v1)
    (hBound : S.W1d + (S.v - v0) ≤ uTV)
    (hCorners : uTV + gBG * (b0 - bLoG) + gVG * (v0 - vLoG) +
      max gBG 0 * (b1 - b0) + max (gVG - 1) 0 * (v1 - v0) ≤ uGlob) :
    S.W1d + gBG * (S.β - bLoG) + gVG * (S.v - vLoG) ≤ uGlob := by
  have hdb : 0 ≤ S.β - b0 := by linarith
  have hdb1 : S.β - b0 ≤ b1 - b0 := by linarith
  have hdv : 0 ≤ S.v - v0 := by linarith
  have hdv1 : S.v - v0 ≤ v1 - v0 := by linarith
  have h1 : gBG * (S.β - b0) ≤ max gBG 0 * (b1 - b0) :=
    (mul_le_mul_of_nonneg_right (le_max_left gBG 0) hdb).trans
      (mul_le_mul_of_nonneg_left hdb1 (le_max_right gBG 0))
  have h2 : (gVG - 1) * (S.v - v0) ≤ max (gVG - 1) 0 * (v1 - v0) :=
    (mul_le_mul_of_nonneg_right (le_max_left (gVG - 1) 0) hdv).trans
      (mul_le_mul_of_nonneg_left hdv1 (le_max_right (gVG - 1) 0))
  linarith

/-- Pure-`ℝ` retilt for `xtildeCap` (local slope `2 * b0` in `β`, `1` in `v`). -/
theorem xtilde_retilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 uT : ℝ)
    (hB0 : b0 ≤ S.β) (hB1 : S.β ≤ b1) (hV0 : v0 ≤ S.v) (hV1 : S.v ≤ v1)
    (hBound : S.W1d + 2 * b0 * (S.β - b0) + (S.v - v0) ≤ uT)
    (hCorners : uT + gBG * (b0 - bLoG) + gVG * (v0 - vLoG) +
      max (gBG - 2 * b0) 0 * (b1 - b0) + max (gVG - 1) 0 * (v1 - v0) ≤ uGlob) :
    S.W1d + gBG * (S.β - bLoG) + gVG * (S.v - vLoG) ≤ uGlob := by
  have hdb : 0 ≤ S.β - b0 := by linarith
  have hdb1 : S.β - b0 ≤ b1 - b0 := by linarith
  have hdv : 0 ≤ S.v - v0 := by linarith
  have hdv1 : S.v - v0 ≤ v1 - v0 := by linarith
  have h1 : (gBG - 2 * b0) * (S.β - b0) ≤ max (gBG - 2 * b0) 0 * (b1 - b0) :=
    (mul_le_mul_of_nonneg_right (le_max_left (gBG - 2 * b0) 0) hdb).trans
      (mul_le_mul_of_nonneg_left hdb1 (le_max_right (gBG - 2 * b0) 0))
  have h2 : (gVG - 1) * (S.v - v0) ≤ max (gVG - 1) 0 * (v1 - v0) :=
    (mul_le_mul_of_nonneg_right (le_max_left (gVG - 1) 0) hdv).trans
      (mul_le_mul_of_nonneg_left hdv1 (le_max_right (gVG - 1) 0))
  linarith

/-- One `exact` sub-cell split: `[a, m]` and `[m, b]`. -/
theorem split_interval {x a m b : ℝ} {P : Prop}
    (hx0 : a ≤ x) (hx1 : x ≤ b)
    (hL : a ≤ x → x ≤ m → P) (hR : m ≤ x → x ≤ b → P) : P := by
  rcases le_total x m with h | h
  · exact hL hx0 h
  · exact hR h hx1

/-- `ratReal` agrees definitionally between `Base97Sound` and `FourierSound`. -/
theorem ratReal_eq (q : ℤ × ℕ) :
    YuQ9.Cert.Base97Sound.ratReal q = YuQ9.Cert.FourierSound.ratReal q := rfl

end YuQ9.Exterior.ExactW1d


