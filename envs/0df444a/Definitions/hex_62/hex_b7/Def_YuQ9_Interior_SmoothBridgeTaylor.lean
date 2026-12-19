-- Prove2me | Definitions.hex_62.hex_b7.Def_YuQ9_Interior_SmoothBridgeTaylor
-- name    : YuQ9_Interior_SmoothBridgeTaylor
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T17:55:46.150437+00:00
-- url     : https://prove2.me/theorems/62b765d9-d357-5c52-8236-eff8aa6f7683
-- title:
--   Upstream lift: YuQ9.Interior.SmoothBridgeTaylor
-- statement:
--   Verbatim lift of the upstream file YuQ9.Interior.SmoothBridgeTaylor from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Exact `k`-th derivative `d^k/dy^k [exp(-g * y²)]` via 2-term Hermite recurrence. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_e9.hex_d5.Def_YuQ9_Interior_SmoothBridgeAux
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
# `YuQ9.Interior.SmoothBridgeSound`: Real Soundness of Smooth (`low_beta`) Panel/Tail Bridge

Proves real-number soundness of every checker in `YuQ9.Interior.SmoothBridgeEval`:
1. Exact Hermite derivative recurrences `expDeriv`, `erfDeriv` (`hasDerivAt_expDeriv`,
   `hasDerivAt_erfDeriv`) and elementary Taylor–Lagrange remainder bound (`taylor_rem_bound`).
2. `Ball96` soundness of `expDerivs10`, `expDerivs5`, `erfDerivs6`, `erfDerivs10`,
   `shiftPoly6`, `shiftPoly10`, `foldExpYTaylor`, `foldErfLinTaylor`.
3. `checkSmoothPanel_sound` (on `T₀ × [ya, yb]`) and `checkSmoothTail_sound` (on `T₀ × [K, ∞)`).
4. `checkStatePanels_sound` (contiguous tiling of `[0, K]`), `checkSmoothLeaf_sound`,
   `checkSmoothShardAgainstLowBeta_sound`, `smoothShard_step_noLorenz`, `smoothShard_step_lorenz`,
   and `slabStrict_of_int_slabs` unifying standard (`Poly3D`) and smooth (`LowBeta`) interior slabs!
-/

set_option autoImplicit false

namespace YuQ9.Interior.SmoothBridge

open Finset YuHalf.Cert QStab YuQ9.Cert YuQ9.Cert.Base97Eval YuQ9.Cert.Base97Sound
open YuQ9.Cert.Poly3D YuQ9.Cert.LeafPolyBridge YuQ9.Base97 YuQ9.Base97.BernsteinUr
open YuQ9.Fourier YuQ9.Tails

/-! ## 1. `Ball96` `.ok` / `absMax` & `RatQ` Helpers -/

lemma hbsel_true_s {α : Type} (t e : α) : LeafPolyBridge.bsel true t e = t := rfl
lemma hbsel_false_s {α : Type} (t e : α) : LeafPolyBridge.bsel false t e = e := rfl

lemma neg_ok_s (a : B) : (B.neg a).ok = a.ok := rfl

lemma sub_ok_iff_s (a b : B) : (B.sub a b).ok = true ↔ a.ok = true ∧ b.ok = true := by
  change (B.add a (B.neg b)).ok = true ↔ _
  rw [Base97Sound.add_ok_iff, neg_ok_s]

lemma Bmem_absMax_self (a : B) : Bmem a.absMax a.absMax.mid := by
  intro _
  rw [Bin_iff_Icc]
  have hrad : a.absMax.rad = 0 := by unfold B.absMax B.rad; simp
  unfold B.lbOf B.ubOf
  rw [hrad]; simp

lemma abs_le_absMax_mid {a : B} {x : ℝ} (ha : Bmem a x) (hok : a.ok = true) :
    |x| ≤ a.absMax.mid :=
  (B.absMax_spec (ha hok)).2.2.2

lemma absMax_mid_nonneg (a : B) : 0 ≤ a.absMax.mid :=
  (B.absMax_spec (Base97Sound.Bin_ubOf a)).2.2.1

lemma ratQToQ_toReal (q : RatQ) : (ratQToQ q).toReal = evalRatQ q := rfl

lemma ratQLe_sound {q1 q2 : RatQ} (h : ratQLe q1 q2 = true) :
    0 < q1.den ∧ 0 < q2.den ∧ evalRatQ q1 ≤ evalRatQ q2 := by
  obtain ⟨h1, h2, hle⟩ := YuQ9.Cert.qLe_sound h
  exact ⟨Nat.blt_eq.mp h1, Nat.blt_eq.mp h2, hle⟩

lemma ratQEq_sound {q1 q2 : RatQ} (h : ratQEq q1 q2 = true) :
    0 < q1.den ∧ 0 < q2.den ∧ evalRatQ q1 = evalRatQ q2 := by
  obtain ⟨h1, h2, heq⟩ := YuQ9.Cert.qEq_sound h
  exact ⟨Nat.blt_eq.mp h1, Nat.blt_eq.mp h2, heq⟩

/-! ## 2. Exact Hermite Derivative Recurrences & Elementary Taylor–Lagrange Remainder -/

/-- Exact `k`-th derivative `d^k/dy^k [exp(-g * y²)]` via 2-term Hermite recurrence. -/
noncomputable def expDeriv (g : ℝ) : ℕ → ℝ → ℝ
  | 0, y => Real.exp (-(g * y ^ 2))
  | 1, y => -(2 * g) * y * Real.exp (-(g * y ^ 2))
  | k + 2, y => -(2 * g) * (y * expDeriv g (k + 1) y + ((k + 1 : ℕ) : ℝ) * expDeriv g k y)

lemma hasDerivAt_expDeriv (g : ℝ) : ∀ (k : ℕ) (y : ℝ), HasDerivAt (expDeriv g k) (expDeriv g (k + 1) y) y
  | 0, y => by
    have h1 : HasDerivAt (fun z => -(g * z ^ 2)) (-(g * (2 * y ^ (2 - 1)))) y :=
      ((hasDerivAt_pow 2 y).const_mul g).neg
    exact h1.exp.congr_deriv (by simp [expDeriv]; ring)
  | 1, y => by
    have h0 := hasDerivAt_expDeriv g 0 y
    have hlin : HasDerivAt (fun z => -(2 * g) * z) (-(2 * g) * 1) y :=
      (hasDerivAt_id y).const_mul (-(2 * g))
    exact (hlin.mul h0).congr_deriv (by simp [expDeriv]; ring)
  | k + 2, y => by
    have ih1 := hasDerivAt_expDeriv g (k + 1) y
    have ih0 := hasDerivAt_expDeriv g k y
    have h1 : HasDerivAt (fun z => z * expDeriv g (k + 1) z)
        (1 * expDeriv g (k + 1) y + y * expDeriv g (k + 2) y) y :=
      (hasDerivAt_id y).mul ih1
    have h2 : HasDerivAt (fun z => ((k + 1 : ℕ) : ℝ) * expDeriv g k z)
        (((k + 1 : ℕ) : ℝ) * expDeriv g (k + 1) y) y :=
      ih0.const_mul _
    have h3 := (h1.add h2).const_mul (-(2 * g))
    exact h3.congr_deriv (by
      simp only [expDeriv, Nat.cast_add, Nat.cast_one]
      ring)

/-- Exact `k`-th derivative `d^k/dy^k [erf(β * y)]`. -/
noncomputable def erfDeriv (β : ℝ) : ℕ → ℝ → ℝ
  | 0, y => erf (β * y)
  | k + 1, y => (2 * β / Real.sqrt Real.pi) * expDeriv (β ^ 2) k y

lemma hasDerivAt_erfDeriv (β : ℝ) : ∀ (k : ℕ) (y : ℝ), HasDerivAt (erfDeriv β k) (erfDeriv β (k + 1) y) y
  | 0, y => by
    have hlin : HasDerivAt (fun z => β * z) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hcomp : HasDerivAt (fun z => erfIntReal (β * z)) (Real.exp (-((β * y) ^ 2)) * (β * 1)) y :=
      (hasDerivAt_erfIntReal (β * y)).comp y hlin
    have hmul : HasDerivAt (fun z => (2 / Real.sqrt Real.pi) * erfIntReal (β * z))
        ((2 / Real.sqrt Real.pi) * (Real.exp (-((β * y) ^ 2)) * (β * 1))) y :=
      hcomp.const_mul (2 / Real.sqrt Real.pi)
    refine hmul.congr_deriv ?_
    simp only [erfDeriv, expDeriv]
    rw [show (β * y) ^ 2 = β ^ 2 * y ^ 2 by ring]
    ring
  | k + 1, y =>
    (hasDerivAt_expDeriv (β ^ 2) k y).const_mul (2 * β / Real.sqrt Real.pi)

/-- Telescoping derivative of the backward Taylor sum `t ↦ ∑_{k=0}^n (d k t / k!) * (y - t)^k`. -/
private lemma hasDerivAt_taylorBackSum {d : ℕ → ℝ → ℝ}
    (hd : ∀ k z, HasDerivAt (d k) (d (k + 1) z) z) (y : ℝ) :
    ∀ (n : ℕ) (t : ℝ),
      HasDerivAt (fun s => ∑ k ∈ Finset.range (n + 1), (d k s / (Nat.factorial k : ℝ)) * (y - s) ^ k)
        ((d (n + 1) t / (Nat.factorial n : ℝ)) * (y - t) ^ n) t
  | 0, t => by
    have hfun : (fun s => ∑ k ∈ Finset.range (0 + 1), (d k s / (Nat.factorial k : ℝ)) * (y - s) ^ k) = d 0 := by
      funext s; simp
    rw [hfun]; simpa using hd 0 t
  | n + 1, t => by
    have ih := hasDerivAt_taylorBackSum hd y n t
    have hterm : HasDerivAt (fun s => (d (n + 1) s / (Nat.factorial (n + 1) : ℝ)) * (y - s) ^ (n + 1))
        ((d (n + 2) t / (Nat.factorial (n + 1) : ℝ)) * (y - t) ^ (n + 1) -
         (d (n + 1) t / (Nat.factorial n : ℝ)) * (y - t) ^ n) t := by
      have h1 : HasDerivAt (fun s => d (n + 1) s / (Nat.factorial (n + 1) : ℝ))
          (d (n + 2) t / (Nat.factorial (n + 1) : ℝ)) t :=
        (hd (n + 1) t).div_const _
      have h2 : HasDerivAt (fun s => (y - s) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (y - t) ^ n * (-1)) t := by
        have hsub : HasDerivAt (fun s => y - s) (-1) t :=
          (hasDerivAt_id' t).const_sub y
        exact (hasDerivAt_pow (n + 1) (y - t)).comp t hsub
      refine (h1.mul h2).congr_deriv ?_
      have hfac : ((Nat.factorial (n + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      rw [hfac]; field_simp [hn1, hfn]; ring
    have hsum := ih.add hterm
    have hfun : (fun s => ∑ k ∈ Finset.range (n + 2), (d k s / (Nat.factorial k : ℝ)) * (y - s) ^ k) =
        fun s => (∑ k ∈ Finset.range (n + 1), (d k s / (Nat.factorial k : ℝ)) * (y - s) ^ k) +
          (d (n + 1) s / (Nat.factorial (n + 1) : ℝ)) * (y - s) ^ (n + 1) := by
      funext s; exact Finset.sum_range_succ _ (n + 1)
    rw [hfun]
    exact hsum.congr_deriv (by ring)

/-- Elementary Taylor–Lagrange remainder bound for any smooth derivative tower `d : ℕ → ℝ → ℝ`
on `[ya, yb]` around `ym ∈ [ya, yb]`. -/
lemma taylor_rem_bound {d : ℕ → ℝ → ℝ} (hd : ∀ k z, HasDerivAt (d k) (d (k + 1) z) z)
    {n : ℕ} {ya yb ym y M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ z, ya ≤ z → z ≤ yb → |d (n + 1) z| ≤ M)
    (hym1 : ya ≤ ym) (hym2 : ym ≤ yb) (hy1 : ya ≤ y) (hy2 : y ≤ yb) :
    |d 0 y - ∑ k ∈ Finset.range (n + 1), (d k ym / (Nat.factorial k : ℝ)) * (y - ym) ^ k| ≤
      M * |y - ym| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  let g : ℝ → ℝ := fun s => ∑ k ∈ Finset.range (n + 1), (d k s / (Nat.factorial k : ℝ)) * (y - s) ^ k
  have hgy : g y = d 0 y := by
    dsimp only [g]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [sub_self, zero_pow hk, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  have hg' : ∀ s, HasDerivAt g ((d (n + 1) s / (Nat.factorial n : ℝ)) * (y - s) ^ n) s :=
    hasDerivAt_taylorBackSum hd y n
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg' s).continuousAt
  have hfac : ((Nat.factorial (n + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [abs_le]
  rcases le_total ym y with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hphi_deriv : ∀ s, HasDerivAt (fun t => -g t - M * (y - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
        ((M - d (n + 1) s) * (y - s) ^ n / (Nat.factorial n : ℝ)) s := by
      intro s
      have h1 := (hg' s).neg
      have hsub : HasDerivAt (fun t => y - t) (-1) s := (hasDerivAt_id' s).const_sub y
      have h2 : HasDerivAt (fun t => M * (y - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (M * (((n + 1 : ℕ) : ℝ) * (y - s) ^ n * (-1)) / (Nat.factorial (n + 1) : ℝ)) s :=
        ((hsub.pow (n + 1)).const_mul M).div_const _
      refine (h1.sub h2).congr_deriv ?_
      rw [hfac]; field_simp [hn1_ne, hfn_pos.ne']; ring
    have hpsi_deriv : ∀ s, HasDerivAt (fun t => g t - M * (y - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
        ((M + d (n + 1) s) * (y - s) ^ n / (Nat.factorial n : ℝ)) s := by
      intro s
      have hsub : HasDerivAt (fun t => y - t) (-1) s := (hasDerivAt_id' s).const_sub y
      have h2 : HasDerivAt (fun t => M * (y - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (M * (((n + 1 : ℕ) : ℝ) * (y - s) ^ n * (-1)) / (Nat.factorial (n + 1) : ℝ)) s :=
        ((hsub.pow (n + 1)).const_mul M).div_const _
      refine ((hg' s).sub h2).congr_deriv ?_
      rw [hfac]; field_simp [hn1_ne, hfn_pos.ne']; ring
    have hup := le_of_hasDerivAt_nonneg hle
      (continuous_iff_continuousAt.mpr fun s => (hphi_deriv s).continuousAt).continuousOn
      (fun s _ => hphi_deriv s) (fun s hs => by
        have hbd := abs_le.mp (hbound s (hym1.trans hs.1.le) (hs.2.le.trans hy2))
        have hys : 0 ≤ y - s := sub_nonneg.mpr hs.2.le
        exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hys n)) hfn_pos.le)
    have hlo := le_of_hasDerivAt_nonneg hle
      (continuous_iff_continuousAt.mpr fun s => (hpsi_deriv s).continuousAt).continuousOn
      (fun s _ => hpsi_deriv s) (fun s hs => by
        have hbd := abs_le.mp (hbound s (hym1.trans hs.1.le) (hs.2.le.trans hy2))
        have hys : 0 ≤ y - s := sub_nonneg.mpr hs.2.le
        exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hys n)) hfn_pos.le)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, sub_zero, hgy] at hup hlo
    constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
    have hphi_deriv : ∀ s, HasDerivAt (fun t => M * (t - y) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) - g t)
        ((M * (s - y) ^ n - d (n + 1) s * (y - s) ^ n) / (Nat.factorial n : ℝ)) s := by
      intro s
      have hsub : HasDerivAt (fun t => t - y) 1 s := (hasDerivAt_id' s).sub_const y
      have h1 : HasDerivAt (fun t => M * (t - y) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (M * (((n + 1 : ℕ) : ℝ) * (s - y) ^ n * 1) / (Nat.factorial (n + 1) : ℝ)) s :=
        ((hsub.pow (n + 1)).const_mul M).div_const _
      refine (h1.sub (hg' s)).congr_deriv ?_
      rw [hfac]; field_simp [hn1_ne, hfn_pos.ne']
    have hpsi_deriv : ∀ s, HasDerivAt (fun t => M * (t - y) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) + g t)
        ((M * (s - y) ^ n + d (n + 1) s * (y - s) ^ n) / (Nat.factorial n : ℝ)) s := by
      intro s
      have hsub : HasDerivAt (fun t => t - y) 1 s := (hasDerivAt_id' s).sub_const y
      have h1 : HasDerivAt (fun t => M * (t - y) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (M * (((n + 1 : ℕ) : ℝ) * (s - y) ^ n * 1) / (Nat.factorial (n + 1) : ℝ)) s :=
        ((hsub.pow (n + 1)).const_mul M).div_const _
      refine (h1.add (hg' s)).congr_deriv ?_
      rw [hfac]; field_simp [hn1_ne, hfn_pos.ne']
    have hup := le_of_hasDerivAt_nonneg hge
      (continuous_iff_continuousAt.mpr fun s => (hphi_deriv s).continuousAt).continuousOn
      (fun s _ => hphi_deriv s) (fun s hs => by
        have hbd := hbound s (hy1.trans hs.1.le) (hs.2.le.trans hym2)
        have hsy : 0 ≤ s - y := sub_nonneg.mpr hs.1.le
        have hpow : |(y - s) ^ n| = (s - y) ^ n := by
          rw [abs_pow, show |y - s| = s - y by rw [abs_sub_comm, abs_of_nonneg hsy]]
        have habs : |d (n + 1) s * (y - s) ^ n| ≤ M * (s - y) ^ n := by
          rw [abs_mul, hpow]; exact mul_le_mul_of_nonneg_right hbd (pow_nonneg hsy n)
        exact div_nonneg (by linarith [(abs_le.mp habs).2]) hfn_pos.le)
    have hlo := le_of_hasDerivAt_nonneg hge
      (continuous_iff_continuousAt.mpr fun s => (hpsi_deriv s).continuousAt).continuousOn
      (fun s _ => hpsi_deriv s) (fun s hs => by
        have hbd := hbound s (hy1.trans hs.1.le) (hs.2.le.trans hym2)
        have hsy : 0 ≤ s - y := sub_nonneg.mpr hs.1.le
        have hpow : |(y - s) ^ n| = (s - y) ^ n := by
          rw [abs_pow, show |y - s| = s - y by rw [abs_sub_comm, abs_of_nonneg hsy]]
        have habs : |d (n + 1) s * (y - s) ^ n| ≤ M * (s - y) ^ n := by
          rw [abs_mul, hpow]; exact mul_le_mul_of_nonneg_right hbd (pow_nonneg hsy n)
        exact div_nonneg (by linarith [(abs_le.mp habs).1]) hfn_pos.le)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, zero_sub, zero_add, hgy] at hup hlo
    constructor <;> linarith

/-! ## 3. `Ball96` Vector Soundness (`Vec6`, `Vec10`, `expDerivs`, `erfDerivs`, `shiftPoly`) -/

structure Vec6R where
  v0 : ℝ
  v1 : ℝ
  v2 : ℝ
  v3 : ℝ
  v4 : ℝ
  v5 : ℝ

structure Vec10R where
  v0 : ℝ
  v1 : ℝ
  v2 : ℝ
  v3 : ℝ
  v4 : ℝ
  v5 : ℝ
  v6 : ℝ
  v7 : ℝ
  v8 : ℝ
  v9 : ℝ

def Vec6R.zero : Vec6R := ⟨0, 0, 0, 0, 0, 0⟩
def Vec10R.zero : Vec10R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Vec6R.eval (v : Vec6R) (u : ℝ) : ℝ :=
  v.v0 + v.v1 * u + v.v2 * u ^ 2 + v.v3 * u ^ 3 + v.v4 * u ^ 4 + v.v5 * u ^ 5

def Vec10R.eval (v : Vec10R) (u : ℝ) : ℝ :=
  v.v0 + v.v1 * u + v.v2 * u ^ 2 + v.v3 * u ^ 3 + v.v4 * u ^ 4 +
  v.v5 * u ^ 5 + v.v6 * u ^ 6 + v.v7 * u ^ 7 + v.v8 * u ^ 8 + v.v9 * u ^ 9

def Vec6Mem (b : Vec6) (r : Vec6R) : Prop :=
  Bmem b.v0 r.v0 ∧ Bmem b.v1 r.v1 ∧ Bmem b.v2 r.v2 ∧
  Bmem b.v3 r.v3 ∧ Bmem b.v4 r.v4 ∧ Bmem b.v5 r.v5

def Vec10Mem (b : Vec10) (r : Vec10R) : Prop :=
  Bmem b.v0 r.v0 ∧ Bmem b.v1 r.v1 ∧ Bmem b.v2 r.v2 ∧ Bmem b.v3 r.v3 ∧ Bmem b.v4 r.v4 ∧
  Bmem b.v5 r.v5 ∧ Bmem b.v6 r.v6 ∧ Bmem b.v7 r.v7 ∧ Bmem b.v8 r.v8 ∧ Bmem b.v9 r.v9

lemma Vec6Mem_zero : Vec6Mem Vec6.zero Vec6R.zero :=
  ⟨Bmem_zero, Bmem_zero, Bmem_zero, Bmem_zero, Bmem_zero, Bmem_zero⟩

lemma Vec10Mem_zero : Vec10Mem Vec10.zero Vec10R.zero :=
  ⟨Bmem_zero, Bmem_zero, Bmem_zero, Bmem_zero, Bmem_zero,
   Bmem_zero, Bmem_zero, Bmem_zero, Bmem_zero, Bmem_zero⟩

lemma Bmem_invFact (n : ℕ) : Bmem (B.ofRat 1 n) ((1 : ℝ) / (n : ℝ)) := by
  simpa using Bmem_ofRat 1 n

lemma Bmem_natInt (n : ℕ) : Bmem (B.ofInt (n : ℤ)) (n : ℝ) := by
  simpa using Bmem_ofInt (n : ℤ)

private lemma expDerivs10_Bmem {gB zB : B} {g z : ℝ} (hg : Bmem gB g) (hz : Bmem zB z) :
    Vec10Mem (expDerivs10 gB zB).1
      ⟨expDeriv g 0 z, expDeriv g 1 z, expDeriv g 2 z, expDeriv g 3 z, expDeriv g 4 z,
       expDeriv g 5 z, expDeriv g 6 z, expDeriv g 7 z, expDeriv g 8 z, expDeriv g 9 z⟩ ∧
    Bmem (expDerivs10 gB zB).2 (expDeriv g 10 z) := by
  change (fun r : Vec10 × B =>
    Vec10Mem r.1
      ⟨expDeriv g 0 z, expDeriv g 1 z, expDeriv g 2 z, expDeriv g 3 z, expDeriv g 4 z,
       expDeriv g 5 z, expDeriv g 6 z, expDeriv g 7 z, expDeriv g 8 z, expDeriv g 9 z⟩ ∧
    Bmem r.2 (expDeriv g 10 z)) (expDerivs10 gB zB)
  unfold expDerivs10
  extract_lets m2g d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  dsimp only [Vec10Mem]
  have hm2g : Bmem m2g (-(2 * g)) := Bmem_rw' (Bmem_neg (Bmem_scalePow2 hg 1)) (by norm_num; ring)
  have hd0 : Bmem d0 (expDeriv g 0 z) := Bmem_exp (Bmem_neg (Bmem_mul hg (Bmem_sq hz)))
  have hd1 : Bmem d1 (expDeriv g 1 z) := Bmem_mul (Bmem_mul hm2g hz) hd0
  have hd2 : Bmem d2 (expDeriv g 2 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd1) hd0)) (by simp [expDeriv])
  have hd3 : Bmem d3 (expDeriv g 3 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd2) (Bmem_mul (Bmem_ofInt 2) hd1))) (by simp [expDeriv])
  have hd4 : Bmem d4 (expDeriv g 4 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd3) (Bmem_mul (Bmem_ofInt 3) hd2))) (by simp [expDeriv])
  have hd5 : Bmem d5 (expDeriv g 5 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd4) (Bmem_mul (Bmem_ofInt 4) hd3))) (by simp [expDeriv])
  have hd6 : Bmem d6 (expDeriv g 6 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd5) (Bmem_mul (Bmem_ofInt 5) hd4))) (by simp [expDeriv])
  have hd7 : Bmem d7 (expDeriv g 7 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd6) (Bmem_mul (Bmem_ofInt 6) hd5))) (by simp [expDeriv])
  have hd8 : Bmem d8 (expDeriv g 8 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd7) (Bmem_mul (Bmem_ofInt 7) hd6))) (by simp [expDeriv])
  have hd9 : Bmem d9 (expDeriv g 9 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd8) (Bmem_mul (Bmem_ofInt 8) hd7))) (by simp [expDeriv])
  have hd10 : Bmem d10 (expDeriv g 10 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd9) (Bmem_mul (Bmem_ofInt 9) hd8))) (by simp [expDeriv])
  exact ⟨⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩, hd10⟩

private lemma expDerivs5_Bmem {gB zB : B} {g z : ℝ} (hg : Bmem gB g) (hz : Bmem zB z) :
    let t := expDerivs5 gB zB
    Bmem t.1 (expDeriv g 0 z) ∧ Bmem t.2.1 (expDeriv g 1 z) ∧ Bmem t.2.2.1 (expDeriv g 2 z) ∧
    Bmem t.2.2.2.1 (expDeriv g 3 z) ∧ Bmem t.2.2.2.2.1 (expDeriv g 4 z) ∧ Bmem t.2.2.2.2.2 (expDeriv g 5 z) := by
  change (fun t : B × B × B × B × B × B =>
    Bmem t.1 (expDeriv g 0 z) ∧ Bmem t.2.1 (expDeriv g 1 z) ∧ Bmem t.2.2.1 (expDeriv g 2 z) ∧
    Bmem t.2.2.2.1 (expDeriv g 3 z) ∧ Bmem t.2.2.2.2.1 (expDeriv g 4 z) ∧ Bmem t.2.2.2.2.2 (expDeriv g 5 z))
    (expDerivs5 gB zB)
  unfold expDerivs5
  extract_lets m2g d0 d1 d2 d3 d4 d5
  dsimp only
  have hm2g : Bmem m2g (-(2 * g)) := Bmem_rw' (Bmem_neg (Bmem_scalePow2 hg 1)) (by norm_num; ring)
  have hd0 : Bmem d0 (expDeriv g 0 z) := Bmem_exp (Bmem_neg (Bmem_mul hg (Bmem_sq hz)))
  have hd1 : Bmem d1 (expDeriv g 1 z) := Bmem_mul (Bmem_mul hm2g hz) hd0
  have hd2 : Bmem d2 (expDeriv g 2 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd1) hd0)) (by simp [expDeriv])
  have hd3 : Bmem d3 (expDeriv g 3 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd2) (Bmem_mul (Bmem_ofInt 2) hd1))) (by simp [expDeriv])
  have hd4 : Bmem d4 (expDeriv g 4 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd3) (Bmem_mul (Bmem_ofInt 3) hd2))) (by simp [expDeriv])
  have hd5 : Bmem d5 (expDeriv g 5 z) := Bmem_rw' (Bmem_mul hm2g (Bmem_add (Bmem_mul hz hd4) (Bmem_mul (Bmem_ofInt 4) hd3))) (by simp [expDeriv])
  exact ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩

private lemma erfDerivs6_Bmem {bB zB : B} {β z : ℝ} (hβ : Bmem bB β) (hz : Bmem zB z) :
    Vec6Mem (erfDerivs6 bB zB).1
      ⟨erfDeriv β 0 z, erfDeriv β 1 z, erfDeriv β 2 z,
       erfDeriv β 3 z, erfDeriv β 4 z, erfDeriv β 5 z⟩ ∧
    Bmem (erfDerivs6 bB zB).2 (erfDeriv β 6 z) := by
  have hexp := expDerivs5_Bmem (Bmem_sq hβ) hz
  change (fun r : Vec6 × B =>
    Vec6Mem r.1
      ⟨erfDeriv β 0 z, erfDeriv β 1 z, erfDeriv β 2 z,
       erfDeriv β 3 z, erfDeriv β 4 z, erfDeriv β 5 z⟩ ∧
    Bmem r.2 (erfDeriv β 6 z)) (erfDerivs6 bB zB)
  unfold erfDerivs6
  extract_lets e0 sc
  rcases h : expDerivs5 (B.sq bB) zB with ⟨d0, d1, d2, d3, d4, d5⟩
  rw [h] at hexp
  dsimp only [Vec6Mem] at hexp ⊢
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hexp
  have he0 : Bmem e0 (erfDeriv β 0 z) := Bmem_erf (Bmem_mul hβ hz)
  have hsc : Bmem sc (2 * β / Real.sqrt Real.pi) :=
    Bmem_rw' (Bmem_scalePow2 (Bmem_mul hβ Bmem_invSqrtPiBall) 1) (by norm_num; ring)
  exact ⟨⟨he0, Bmem_mul hsc hd0, Bmem_mul hsc hd1, Bmem_mul hsc hd2, Bmem_mul hsc hd3, Bmem_mul hsc hd4⟩,
    Bmem_mul hsc hd5⟩

private lemma erfDerivs10_Bmem {bB zB : B} {β z : ℝ} (hβ : Bmem bB β) (hz : Bmem zB z) :
    Vec10Mem (erfDerivs10 bB zB).1
      ⟨erfDeriv β 0 z, erfDeriv β 1 z, erfDeriv β 2 z, erfDeriv β 3 z, erfDeriv β 4 z,
       erfDeriv β 5 z, erfDeriv β 6 z, erfDeriv β 7 z, erfDeriv β 8 z, erfDeriv β 9 z⟩ ∧
    Bmem (erfDerivs10 bB zB).2 (erfDeriv β 10 z) := by
  have hexp := expDerivs10_Bmem (Bmem_sq hβ) hz
  change (fun r : Vec10 × B =>
    Vec10Mem r.1
      ⟨erfDeriv β 0 z, erfDeriv β 1 z, erfDeriv β 2 z, erfDeriv β 3 z, erfDeriv β 4 z,
       erfDeriv β 5 z, erfDeriv β 6 z, erfDeriv β 7 z, erfDeriv β 8 z, erfDeriv β 9 z⟩ ∧
    Bmem r.2 (erfDeriv β 10 z)) (erfDerivs10 bB zB)
  unfold erfDerivs10
  extract_lets e0 sc
  rcases h : expDerivs10 (B.sq bB) zB with ⟨ds, d10⟩
  rw [h] at hexp
  dsimp only [Vec10Mem] at hexp ⊢
  obtain ⟨⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩, _⟩ := hexp
  have he0 : Bmem e0 (erfDeriv β 0 z) := Bmem_erf (Bmem_mul hβ hz)
  have hsc : Bmem sc (2 * β / Real.sqrt Real.pi) :=
    Bmem_rw' (Bmem_scalePow2 (Bmem_mul hβ Bmem_invSqrtPiBall) 1) (by norm_num; ring)
  exact ⟨⟨he0, Bmem_mul hsc hd0, Bmem_mul hsc hd1, Bmem_mul hsc hd2, Bmem_mul hsc hd3,
          Bmem_mul hsc hd4, Bmem_mul hsc hd5, Bmem_mul hsc hd6, Bmem_mul hsc hd7, Bmem_mul hsc hd8⟩,
    Bmem_mul hsc hd9⟩

lemma shiftPoly6_sound_aux {pB : Vec6} {pR : Vec6R} {ymB y2 y3 y4 y5 : B} {ym : ℝ}
    (hp : Vec6Mem pB pR) (hym : Bmem ymB ym)
    (hy2 : Bmem y2 (ym ^ 2)) (hy3 : Bmem y3 (ym ^ 3))
    (hy4 : Bmem y4 (ym ^ 4)) (hy5 : Bmem y5 (ym ^ 5)) :
    ∃ aR : Vec6R,
      Vec6Mem ⟨
        B.add pB.v0 (B.add (B.mul pB.v1 ymB) (B.add (B.mul pB.v2 y2)
          (B.add (B.mul pB.v3 y3) (B.add (B.mul pB.v4 y4) (B.mul pB.v5 y5))))),
        B.add pB.v1 (B.add (B.mul (B.ofInt 2) (B.mul pB.v2 ymB))
          (B.add (B.mul (B.ofInt 3) (B.mul pB.v3 y2))
          (B.add (B.mul (B.ofInt 4) (B.mul pB.v4 y3)) (B.mul (B.ofInt 5) (B.mul pB.v5 y4))))),
        B.add pB.v2 (B.add (B.mul (B.ofInt 3) (B.mul pB.v3 ymB))
          (B.add (B.mul (B.ofInt 6) (B.mul pB.v4 y2)) (B.mul (B.ofInt 10) (B.mul pB.v5 y3)))),
        B.add pB.v3 (B.add (B.mul (B.ofInt 4) (B.mul pB.v4 ymB)) (B.mul (B.ofInt 10) (B.mul pB.v5 y2))),
        B.add pB.v4 (B.mul (B.ofInt 5) (B.mul pB.v5 ymB)),
        pB.v5⟩ aR ∧ ∀ y : ℝ, aR.eval (y - ym) = pR.eval y := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  refine ⟨⟨
    pR.v0 + (pR.v1 * ym + (pR.v2 * ym ^ 2 + (pR.v3 * ym ^ 3 + (pR.v4 * ym ^ 4 + pR.v5 * ym ^ 5)))),
    pR.v1 + ((2 : ℤ) * (pR.v2 * ym) + ((3 : ℤ) * (pR.v3 * ym ^ 2) + ((4 : ℤ) * (pR.v4 * ym ^ 3) + (5 : ℤ) * (pR.v5 * ym ^ 4)))),
    pR.v2 + ((3 : ℤ) * (pR.v3 * ym) + ((6 : ℤ) * (pR.v4 * ym ^ 2) + (10 : ℤ) * (pR.v5 * ym ^ 3))),
    pR.v3 + ((4 : ℤ) * (pR.v4 * ym) + (10 : ℤ) * (pR.v5 * ym ^ 2)),
    pR.v4 + (5 : ℤ) * (pR.v5 * ym),
    pR.v5⟩, ?_, fun y => by simp only [Vec6R.eval]; norm_num; ring⟩
  exact ⟨
    Bmem_add h0 (Bmem_add (Bmem_mul h1 hym) (Bmem_add (Bmem_mul h2 hy2)
      (Bmem_add (Bmem_mul h3 hy3) (Bmem_add (Bmem_mul h4 hy4) (Bmem_mul h5 hy5))))),
    Bmem_add h1 (Bmem_add (Bmem_mul (Bmem_ofInt 2) (Bmem_mul h2 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 3) (Bmem_mul h3 hy2))
      (Bmem_add (Bmem_mul (Bmem_ofInt 4) (Bmem_mul h4 hy3))
                (Bmem_mul (Bmem_ofInt 5) (Bmem_mul h5 hy4))))),
    Bmem_add h2 (Bmem_add (Bmem_mul (Bmem_ofInt 3) (Bmem_mul h3 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 6) (Bmem_mul h4 hy2))
                (Bmem_mul (Bmem_ofInt 10) (Bmem_mul h5 hy3)))),
    Bmem_add h3 (Bmem_add (Bmem_mul (Bmem_ofInt 4) (Bmem_mul h4 hym))
                (Bmem_mul (Bmem_ofInt 10) (Bmem_mul h5 hy2))),
    Bmem_add h4 (Bmem_mul (Bmem_ofInt 5) (Bmem_mul h5 hym)),
    h5⟩

lemma shiftPoly6_sound {pB : Vec6} {pR : Vec6R} {ymB : B} {ym : ℝ}
    (hp : Vec6Mem pB pR) (hym : Bmem ymB ym) :
    ∃ aR : Vec6R, Vec6Mem (shiftPoly6 pB ymB) aR ∧ ∀ y : ℝ, aR.eval (y - ym) = pR.eval y := by
  unfold shiftPoly6
  set y2 := B.sq ymB
  set y3 := B.mul y2 ymB
  set y4 := B.sq y2
  set y5 := B.mul y4 ymB
  have hy2 : Bmem y2 (ym ^ 2) := Bmem_sq hym
  have hy3 : Bmem y3 (ym ^ 3) := Bmem_rw' (Bmem_mul hy2 hym) (by ring)
  have hy4 : Bmem y4 (ym ^ 4) := Bmem_rw' (Bmem_sq hy2) (by ring)
  have hy5 : Bmem y5 (ym ^ 5) := Bmem_rw' (Bmem_mul hy4 hym) (by ring)
  exact shiftPoly6_sound_aux hp hym hy2 hy3 hy4 hy5

lemma shiftPoly10_sound_aux {pB : Vec10} {pR : Vec10R}
    {ymB y2 y3 y4 y5 y6 y7 y8 y9 : B} {ym : ℝ}
    (hp : Vec10Mem pB pR) (hym : Bmem ymB ym)
    (hy2 : Bmem y2 (ym ^ 2)) (hy3 : Bmem y3 (ym ^ 3))
    (hy4 : Bmem y4 (ym ^ 4)) (hy5 : Bmem y5 (ym ^ 5))
    (hy6 : Bmem y6 (ym ^ 6)) (hy7 : Bmem y7 (ym ^ 7))
    (hy8 : Bmem y8 (ym ^ 8)) (hy9 : Bmem y9 (ym ^ 9)) :
    ∃ gR : Vec10R,
      Vec10Mem ⟨
        B.add pB.v0 (B.add (B.mul pB.v1 ymB) (B.add (B.mul pB.v2 y2) (B.add (B.mul pB.v3 y3)
          (B.add (B.mul pB.v4 y4) (B.add (B.mul pB.v5 y5) (B.add (B.mul pB.v6 y6)
          (B.add (B.mul pB.v7 y7) (B.add (B.mul pB.v8 y8) (B.mul pB.v9 y9))))))))),
        B.add pB.v1 (B.add (B.mul (B.ofInt 2) (B.mul pB.v2 ymB))
          (B.add (B.mul (B.ofInt 3) (B.mul pB.v3 y2)) (B.add (B.mul (B.ofInt 4) (B.mul pB.v4 y3))
          (B.add (B.mul (B.ofInt 5) (B.mul pB.v5 y4)) (B.add (B.mul (B.ofInt 6) (B.mul pB.v6 y5))
          (B.add (B.mul (B.ofInt 7) (B.mul pB.v7 y6)) (B.add (B.mul (B.ofInt 8) (B.mul pB.v8 y7))
                 (B.mul (B.ofInt 9) (B.mul pB.v9 y8))))))))),
        B.add pB.v2 (B.add (B.mul (B.ofInt 3) (B.mul pB.v3 ymB))
          (B.add (B.mul (B.ofInt 6) (B.mul pB.v4 y2)) (B.add (B.mul (B.ofInt 10) (B.mul pB.v5 y3))
          (B.add (B.mul (B.ofInt 15) (B.mul pB.v6 y4)) (B.add (B.mul (B.ofInt 21) (B.mul pB.v7 y5))
          (B.add (B.mul (B.ofInt 28) (B.mul pB.v8 y6)) (B.mul (B.ofInt 36) (B.mul pB.v9 y7)))))))),
        B.add pB.v3 (B.add (B.mul (B.ofInt 4) (B.mul pB.v4 ymB))
          (B.add (B.mul (B.ofInt 10) (B.mul pB.v5 y2)) (B.add (B.mul (B.ofInt 20) (B.mul pB.v6 y3))
          (B.add (B.mul (B.ofInt 35) (B.mul pB.v7 y4)) (B.add (B.mul (B.ofInt 56) (B.mul pB.v8 y5))
                 (B.mul (B.ofInt 84) (B.mul pB.v9 y6))))))),
        B.add pB.v4 (B.add (B.mul (B.ofInt 5) (B.mul pB.v5 ymB))
          (B.add (B.mul (B.ofInt 15) (B.mul pB.v6 y2)) (B.add (B.mul (B.ofInt 35) (B.mul pB.v7 y3))
          (B.add (B.mul (B.ofInt 70) (B.mul pB.v8 y4)) (B.mul (B.ofInt 126) (B.mul pB.v9 y5)))))),
        B.add pB.v5 (B.add (B.mul (B.ofInt 6) (B.mul pB.v6 ymB))
          (B.add (B.mul (B.ofInt 21) (B.mul pB.v7 y2)) (B.add (B.mul (B.ofInt 56) (B.mul pB.v8 y3))
                 (B.mul (B.ofInt 126) (B.mul pB.v9 y4))))),
        B.add pB.v6 (B.add (B.mul (B.ofInt 7) (B.mul pB.v7 ymB))
          (B.add (B.mul (B.ofInt 28) (B.mul pB.v8 y2)) (B.mul (B.ofInt 84) (B.mul pB.v9 y3)))),
        B.add pB.v7 (B.add (B.mul (B.ofInt 8) (B.mul pB.v8 ymB)) (B.mul (B.ofInt 36) (B.mul pB.v9 y2))),
        B.add pB.v8 (B.mul (B.ofInt 9) (B.mul pB.v9 ymB)),
        pB.v9⟩ gR ∧ ∀ y : ℝ, gR.eval (y - ym) = pR.eval y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  refine ⟨⟨
    pR.v0 + (pR.v1 * ym + (pR.v2 * ym ^ 2 + (pR.v3 * ym ^ 3 + (pR.v4 * ym ^ 4 + (pR.v5 * ym ^ 5 +
      (pR.v6 * ym ^ 6 + (pR.v7 * ym ^ 7 + (pR.v8 * ym ^ 8 + pR.v9 * ym ^ 9)))))))),
    pR.v1 + ((2 : ℤ) * (pR.v2 * ym) + ((3 : ℤ) * (pR.v3 * ym ^ 2) + ((4 : ℤ) * (pR.v4 * ym ^ 3) +
      ((5 : ℤ) * (pR.v5 * ym ^ 4) + ((6 : ℤ) * (pR.v6 * ym ^ 5) + ((7 : ℤ) * (pR.v7 * ym ^ 6) +
      ((8 : ℤ) * (pR.v8 * ym ^ 7) + (9 : ℤ) * (pR.v9 * ym ^ 8)))))))),
    pR.v2 + ((3 : ℤ) * (pR.v3 * ym) + ((6 : ℤ) * (pR.v4 * ym ^ 2) + ((10 : ℤ) * (pR.v5 * ym ^ 3) +
      ((15 : ℤ) * (pR.v6 * ym ^ 4) + ((21 : ℤ) * (pR.v7 * ym ^ 5) + ((28 : ℤ) * (pR.v8 * ym ^ 6) +
       (36 : ℤ) * (pR.v9 * ym ^ 7))))))),
    pR.v3 + ((4 : ℤ) * (pR.v4 * ym) + ((10 : ℤ) * (pR.v5 * ym ^ 2) + ((20 : ℤ) * (pR.v6 * ym ^ 3) +
      ((35 : ℤ) * (pR.v7 * ym ^ 4) + ((56 : ℤ) * (pR.v8 * ym ^ 5) + (84 : ℤ) * (pR.v9 * ym ^ 6)))))),
    pR.v4 + ((5 : ℤ) * (pR.v5 * ym) + ((15 : ℤ) * (pR.v6 * ym ^ 2) + ((35 : ℤ) * (pR.v7 * ym ^ 3) +
      ((70 : ℤ) * (pR.v8 * ym ^ 4) + (126 : ℤ) * (pR.v9 * ym ^ 5))))),
    pR.v5 + ((6 : ℤ) * (pR.v6 * ym) + ((21 : ℤ) * (pR.v7 * ym ^ 2) + ((56 : ℤ) * (pR.v8 * ym ^ 3) +
      (126 : ℤ) * (pR.v9 * ym ^ 4)))),
    pR.v6 + ((7 : ℤ) * (pR.v7 * ym) + ((28 : ℤ) * (pR.v8 * ym ^ 2) + (84 : ℤ) * (pR.v9 * ym ^ 3))),
    pR.v7 + ((8 : ℤ) * (pR.v8 * ym) + (36 : ℤ) * (pR.v9 * ym ^ 2)),
    pR.v8 + (9 : ℤ) * (pR.v9 * ym),
    pR.v9⟩, ?_, fun y => by simp only [Vec10R.eval]; norm_num; ring⟩
  exact ⟨
    Bmem_add h0 (Bmem_add (Bmem_mul h1 hym) (Bmem_add (Bmem_mul h2 hy2) (Bmem_add (Bmem_mul h3 hy3)
      (Bmem_add (Bmem_mul h4 hy4) (Bmem_add (Bmem_mul h5 hy5) (Bmem_add (Bmem_mul h6 hy6)
      (Bmem_add (Bmem_mul h7 hy7) (Bmem_add (Bmem_mul h8 hy8) (Bmem_mul h9 hy9))))))))),
    Bmem_add h1 (Bmem_add (Bmem_mul (Bmem_ofInt 2) (Bmem_mul h2 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 3) (Bmem_mul h3 hy2))
      (Bmem_add (Bmem_mul (Bmem_ofInt 4) (Bmem_mul h4 hy3))
      (Bmem_add (Bmem_mul (Bmem_ofInt 5) (Bmem_mul h5 hy4))
      (Bmem_add (Bmem_mul (Bmem_ofInt 6) (Bmem_mul h6 hy5))
      (Bmem_add (Bmem_mul (Bmem_ofInt 7) (Bmem_mul h7 hy6))
      (Bmem_add (Bmem_mul (Bmem_ofInt 8) (Bmem_mul h8 hy7))
                (Bmem_mul (Bmem_ofInt 9) (Bmem_mul h9 hy8))))))))),
    Bmem_add h2 (Bmem_add (Bmem_mul (Bmem_ofInt 3) (Bmem_mul h3 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 6) (Bmem_mul h4 hy2))
      (Bmem_add (Bmem_mul (Bmem_ofInt 10) (Bmem_mul h5 hy3))
      (Bmem_add (Bmem_mul (Bmem_ofInt 15) (Bmem_mul h6 hy4))
      (Bmem_add (Bmem_mul (Bmem_ofInt 21) (Bmem_mul h7 hy5))
      (Bmem_add (Bmem_mul (Bmem_ofInt 28) (Bmem_mul h8 hy6))
                (Bmem_mul (Bmem_ofInt 36) (Bmem_mul h9 hy7)))))))),
    Bmem_add h3 (Bmem_add (Bmem_mul (Bmem_ofInt 4) (Bmem_mul h4 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 10) (Bmem_mul h5 hy2))
      (Bmem_add (Bmem_mul (Bmem_ofInt 20) (Bmem_mul h6 hy3))
      (Bmem_add (Bmem_mul (Bmem_ofInt 35) (Bmem_mul h7 hy4))
      (Bmem_add (Bmem_mul (Bmem_ofInt 56) (Bmem_mul h8 hy5))
                (Bmem_mul (Bmem_ofInt 84) (Bmem_mul h9 hy6))))))),
    Bmem_add h4 (Bmem_add (Bmem_mul (Bmem_ofInt 5) (Bmem_mul h5 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 15) (Bmem_mul h6 hy2))
      (Bmem_add (Bmem_mul (Bmem_ofInt 35) (Bmem_mul h7 hy3))
      (Bmem_add (Bmem_mul (Bmem_ofInt 70) (Bmem_mul h8 hy4))
                (Bmem_mul (Bmem_ofInt 126) (Bmem_mul h9 hy5)))))),
    Bmem_add h5 (Bmem_add (Bmem_mul (Bmem_ofInt 6) (Bmem_mul h6 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 21) (Bmem_mul h7 hy2))
      (Bmem_add (Bmem_mul (Bmem_ofInt 56) (Bmem_mul h8 hy3))
                (Bmem_mul (Bmem_ofInt 126) (Bmem_mul h9 hy4))))),
    Bmem_add h6 (Bmem_add (Bmem_mul (Bmem_ofInt 7) (Bmem_mul h7 hym))
      (Bmem_add (Bmem_mul (Bmem_ofInt 28) (Bmem_mul h8 hy2))
                (Bmem_mul (Bmem_ofInt 84) (Bmem_mul h9 hy3)))),
    Bmem_add h7 (Bmem_add (Bmem_mul (Bmem_ofInt 8) (Bmem_mul h8 hym))
                (Bmem_mul (Bmem_ofInt 36) (Bmem_mul h9 hy2))),
    Bmem_add h8 (Bmem_mul (Bmem_ofInt 9) (Bmem_mul h9 hym)),
    h9⟩

lemma shiftPoly10_sound {pB : Vec10} {pR : Vec10R} {ymB : B} {ym : ℝ}
    (hp : Vec10Mem pB pR) (hym : Bmem ymB ym) :
    ∃ gR : Vec10R, Vec10Mem (shiftPoly10 pB ymB) gR ∧ ∀ y : ℝ, gR.eval (y - ym) = pR.eval y := by
  unfold shiftPoly10
  set y2 := B.sq ymB
  set y3 := B.mul y2 ymB
  set y4 := B.sq y2
  set y5 := B.mul y4 ymB
  set y6 := B.mul y4 y2
  set y7 := B.mul y6 ymB
  set y8 := B.sq y4
  set y9 := B.mul y8 ymB
  have hy2 : Bmem y2 (ym ^ 2) := Bmem_sq hym
  have hy3 : Bmem y3 (ym ^ 3) := Bmem_rw' (Bmem_mul hy2 hym) (by ring)
  have hy4 : Bmem y4 (ym ^ 4) := Bmem_rw' (Bmem_sq hy2) (by ring)
  have hy5 : Bmem y5 (ym ^ 5) := Bmem_rw' (Bmem_mul hy4 hym) (by ring)
  have hy6 : Bmem y6 (ym ^ 6) := Bmem_rw' (Bmem_mul hy4 hy2) (by ring)
  have hy7 : Bmem y7 (ym ^ 7) := Bmem_rw' (Bmem_mul hy6 hym) (by ring)
  have hy8 : Bmem y8 (ym ^ 8) := Bmem_rw' (Bmem_sq hy4) (by ring)
  have hy9 : Bmem y9 (ym ^ 9) := Bmem_rw' (Bmem_mul hy8 hym) (by ring)
  exact shiftPoly10_sound_aux hp hym hy2 hy3 hy4 hy5 hy6 hy7 hy8 hy9

/-! ## 4. Taylor Accumulators (`foldExpYTaylor`, `foldErfLinTaylor`), Active `ep3`, & `sumErfNetQ` -/

private lemma Vec10_addScaled_Bmem {aB dB : Vec10} {aR dR : Vec10R} {wB : B} {w : ℝ}
    (ha : Vec10Mem aB aR) (hw : Bmem wB w) (hd : Vec10Mem dB dR) :
    Vec10Mem (Vec10.addScaled aB wB dB)
      ⟨aR.v0 + w * dR.v0,
       aR.v1 + w * dR.v1,
       aR.v2 + w * ((1 / 2) * dR.v2),
       aR.v3 + w * ((1 / 6) * dR.v3),
       aR.v4 + w * ((1 / 24) * dR.v4),
       aR.v5 + w * ((1 / 120) * dR.v5),
       aR.v6 + w * ((1 / 720) * dR.v6),
       aR.v7 + w * ((1 / 5040) * dR.v7),
       aR.v8 + w * ((1 / 40320) * dR.v8),
       aR.v9 + w * ((1 / 362880) * dR.v9)⟩ :=
  ⟨Bmem_add ha.1 (Bmem_mul hw hd.1),
   Bmem_add ha.2.1 (Bmem_mul hw hd.2.1),
   Bmem_add ha.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 2) hd.2.2.1)),
   Bmem_add ha.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 6) hd.2.2.2.1)),
   Bmem_add ha.2.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 24) hd.2.2.2.2.1)),
   Bmem_add ha.2.2.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 120) hd.2.2.2.2.2.1)),
   Bmem_add ha.2.2.2.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 720) hd.2.2.2.2.2.2.1)),
   Bmem_add ha.2.2.2.2.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 5040) hd.2.2.2.2.2.2.2.1)),
   Bmem_add ha.2.2.2.2.2.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 40320) hd.2.2.2.2.2.2.2.2.1)),
   Bmem_add ha.2.2.2.2.2.2.2.2.2 (Bmem_mul hw (Bmem_mul (Bmem_invFact 362880) hd.2.2.2.2.2.2.2.2.2))⟩

private lemma Vec6_addScaled_Bmem {aB dB : Vec6} {aR dR : Vec6R} {wB : B} {w : ℝ}
    (ha : Vec6Mem aB aR) (hw : Bmem wB w) (hd : Vec6Mem dB dR) :
    Vec6Mem (Vec6.addScaled aB wB dB)
      ⟨aR.v0 + w * dR.v0,
       aR.v1 + w * dR.v1,
       aR.v2 + w * ((1 / 2) * dR.v2),
       aR.v3 + w * ((1 / 6) * dR.v3),
       aR.v4 + w * ((1 / 24) * dR.v4),
       aR.v5 + w * ((1 / 120) * dR.v5)⟩ :=
  ⟨Bmem_add ha.1 (Bmem_mul hw hd.1),
   Bmem_add ha.2.1 (Bmem_mul hw hd.2.1),
   Bmem_add ha.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 2) hd.2.2.1)),
   Bmem_add ha.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 6) hd.2.2.2.1)),
   Bmem_add ha.2.2.2.2.1 (Bmem_mul hw (Bmem_mul (Bmem_invFact 24) hd.2.2.2.2.1)),
   Bmem_add ha.2.2.2.2.2 (Bmem_mul hw (Bmem_mul (Bmem_invFact 120) hd.2.2.2.2.2))⟩

private lemma sum10_taylor_eq (d : ℕ → ℝ) (z : ℝ) :
    ∑ k ∈ Finset.range 10, (d k / (Nat.factorial k : ℝ)) * z ^ k =
      d 0 + d 1 * z + ((1 / 2) * d 2) * z ^ 2 + ((1 / 6) * d 3) * z ^ 3 +
      ((1 / 24) * d 4) * z ^ 4 + ((1 / 120) * d 5) * z ^ 5 + ((1 / 720) * d 6) * z ^ 6 +
      ((1 / 5040) * d 7) * z ^ 7 + ((1 / 40320) * d 8) * z ^ 8 + ((1 / 362880) * d 9) * z ^ 9 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

private lemma sum6_taylor_eq (d : ℕ → ℝ) (z : ℝ) :
    ∑ k ∈ Finset.range 6, (d k / (Nat.factorial k : ℝ)) * z ^ k =
      d 0 + d 1 * z + ((1 / 2) * d 2) * z ^ 2 + ((1 / 6) * d 3) * z ^ 3 +
      ((1 / 24) * d 4) * z ^ 4 + ((1 / 120) * d 5) * z ^ 5 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]; ring

private lemma vec10R_addScaled_eval (c : Vec10R) (w : ℝ) (d : ℕ → ℝ) (z : ℝ) :
    (Vec10R.mk (c.v0 + w * d 0) (c.v1 + w * d 1) (c.v2 + w * ((1 / 2) * d 2))
      (c.v3 + w * ((1 / 6) * d 3)) (c.v4 + w * ((1 / 24) * d 4)) (c.v5 + w * ((1 / 120) * d 5))
      (c.v6 + w * ((1 / 720) * d 6)) (c.v7 + w * ((1 / 5040) * d 7))
      (c.v8 + w * ((1 / 40320) * d 8)) (c.v9 + w * ((1 / 362880) * d 9))).eval z =
      c.eval z + w * (d 0 + d 1 * z + ((1 / 2) * d 2) * z ^ 2 + ((1 / 6) * d 3) * z ^ 3 +
        ((1 / 24) * d 4) * z ^ 4 + ((1 / 120) * d 5) * z ^ 5 + ((1 / 720) * d 6) * z ^ 6 +
        ((1 / 5040) * d 7) * z ^ 7 + ((1 / 40320) * d 8) * z ^ 8 + ((1 / 362880) * d 9) * z ^ 9) := by
  simp only [Vec10R.eval]; ring

private lemma vec6R_addScaled_eval (c : Vec6R) (w : ℝ) (d : ℕ → ℝ) (z : ℝ) :
    (Vec6R.mk (c.v0 + w * d 0) (c.v1 + w * d 1) (c.v2 + w * ((1 / 2) * d 2))
      (c.v3 + w * ((1 / 6) * d 3)) (c.v4 + w * ((1 / 24) * d 4)) (c.v5 + w * ((1 / 120) * d 5))).eval z =
      c.eval z + w * (d 0 + d 1 * z + ((1 / 2) * d 2) * z ^ 2 + ((1 / 6) * d 3) * z ^ 3 +
        ((1 / 24) * d 4) * z ^ 4 + ((1 / 120) * d 5) * z ^ 5) := by
  simp only [Vec6R.eval]; ring

lemma vec10R_sub_eval (c g : Vec10R) (z : ℝ) :
    c.eval z - g.eval z =
      (c.v0 - g.v0) + (c.v1 - g.v1) * z + (c.v2 - g.v2) * z ^ 2 + (c.v3 - g.v3) * z ^ 3 +
      (c.v4 - g.v4) * z ^ 4 + (c.v5 - g.v5) * z ^ 5 + (c.v6 - g.v6) * z ^ 6 +
      (c.v7 - g.v7) * z ^ 7 + (c.v8 - g.v8) * z ^ 8 + (c.v9 - g.v9) * z ^ 9 := by
  simp only [Vec10R.eval]; ring

lemma vec6R_mul_sub_eval (a : ℝ) (c g : Vec6R) (z : ℝ) :
    a * (c.eval z - g.eval z) =
      a * (c.v0 - g.v0) + a * ((c.v1 - g.v1) * z) + a * ((c.v2 - g.v2) * z ^ 2) +
      a * ((c.v3 - g.v3) * z ^ 3) + a * ((c.v4 - g.v4) * z ^ 4) + a * ((c.v5 - g.v5) * z ^ 5) := by
  simp only [Vec6R.eval]; ring

private lemma add_sub_add_mul_eq (f c w e t : ℝ) :
    (f + w * e) - (c + w * t) = (f - c) + w * (e - t) := by ring

private lemma foldExpYTaylor_cons (ymB ivB h10Fac : B) (u : ExpYUse) (rest : List ExpYUse)
    (cB : Vec10) (rB : B) {dsM : Vec10} {d10M : B} {dsIv : Vec10} {d10Iv : B}
    (h1 : expDerivs10 (Base97Eval.qToB u.g) ymB = (dsM, d10M))
    (h2 : expDerivs10 (Base97Eval.qToB u.g) ivB = (dsIv, d10Iv)) :
    foldExpYTaylor ymB ivB h10Fac (u :: rest) (cB, rB) =
      let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
      foldExpYTaylor ymB ivB h10Fac rest
        (Vec10.addScaled cB wNetB dsM, B.add rB (B.mul (B.mul wNetB.absMax d10Iv.absMax) h10Fac)) := by
  conv_lhs => unfold foldExpYTaylor
  extract_lets gB wNetB
  rw [h1, h2]

lemma foldExpYTaylor_ok_mono (ymB ivB h10Fac : B) :
    ∀ (l : List ExpYUse) (c : Vec10) (r : B),
      (foldExpYTaylor ymB ivB h10Fac l (c, r)).2.ok = true → r.ok = true
  | [], _, _, h => h
  | x :: xs, c, r, h => by
    rcases hx1 : expDerivs10 (Base97Eval.qToB x.g) ymB with ⟨_, _⟩
    rcases hx2 : expDerivs10 (Base97Eval.qToB x.g) ivB with ⟨_, _⟩
    rw [foldExpYTaylor_cons ymB ivB h10Fac x xs c r hx1 hx2] at h
    dsimp only at h
    exact ((Base97Sound.add_ok_iff _ _).mp (foldExpYTaylor_ok_mono ymB ivB h10Fac xs _ _ h)).1

private lemma foldExpYTaylor_step_bound {ya yb g wNet rR : ℝ}
    {cR : Vec10R} {f : ℝ → ℝ} {wNetB d10Iv : B}
    (hyab : ya ≤ yb) (hwNetM : Bmem wNetB wNet) (hwNet_ok : wNetB.ok = true)
    (hM : ∀ z, ya ≤ z → z ≤ yb → |expDeriv g 10 z| ≤ d10Iv.absMax.mid)
    (hbd : ∀ y, ya ≤ y → y ≤ yb → |f y - cR.eval (y - (ya + yb) / 2)| ≤ rR) :
    ∀ y, ya ≤ y → y ≤ yb →
      |(f y + wNet * Real.exp (-(g * y ^ 2))) -
        (Vec10R.mk
          (cR.v0 + wNet * expDeriv g 0 ((ya + yb) / 2))
          (cR.v1 + wNet * expDeriv g 1 ((ya + yb) / 2))
          (cR.v2 + wNet * ((1 / 2) * expDeriv g 2 ((ya + yb) / 2)))
          (cR.v3 + wNet * ((1 / 6) * expDeriv g 3 ((ya + yb) / 2)))
          (cR.v4 + wNet * ((1 / 24) * expDeriv g 4 ((ya + yb) / 2)))
          (cR.v5 + wNet * ((1 / 120) * expDeriv g 5 ((ya + yb) / 2)))
          (cR.v6 + wNet * ((1 / 720) * expDeriv g 6 ((ya + yb) / 2)))
          (cR.v7 + wNet * ((1 / 5040) * expDeriv g 7 ((ya + yb) / 2)))
          (cR.v8 + wNet * ((1 / 40320) * expDeriv g 8 ((ya + yb) / 2)))
          (cR.v9 + wNet * ((1 / 362880) * expDeriv g 9 ((ya + yb) / 2)))).eval (y - (ya + yb) / 2)| ≤
        rR + wNetB.absMax.mid * d10Iv.absMax.mid * (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ)) := by
  intro y hy1 hy2
  set ym := (ya + yb) / 2
  set h := (yb - ya) / 2
  have htay := taylor_rem_bound (hasDerivAt_expDeriv g) (n := 9) (ym := ym)
    (absMax_mid_nonneg d10Iv) hM (by dsimp only [ym]; linarith) (by dsimp only [ym]; linarith) hy1 hy2
  rw [sum10_taylor_eq (fun k => expDeriv g k ym) (y - ym)] at htay
  have hu_le : |y - ym| ≤ h := by
    rw [abs_le]; constructor <;> dsimp [ym, h] <;> linarith
  have htay2 : |expDeriv g 0 y - (expDeriv g 0 ym + expDeriv g 1 ym * (y - ym) +
      ((1 / 2) * expDeriv g 2 ym) * (y - ym) ^ 2 + ((1 / 6) * expDeriv g 3 ym) * (y - ym) ^ 3 +
      ((1 / 24) * expDeriv g 4 ym) * (y - ym) ^ 4 + ((1 / 120) * expDeriv g 5 ym) * (y - ym) ^ 5 +
      ((1 / 720) * expDeriv g 6 ym) * (y - ym) ^ 6 + ((1 / 5040) * expDeriv g 7 ym) * (y - ym) ^ 7 +
      ((1 / 40320) * expDeriv g 8 ym) * (y - ym) ^ 8 + ((1 / 362880) * expDeriv g 9 ym) * (y - ym) ^ 9)| ≤
      d10Iv.absMax.mid * (h ^ 10 / (Nat.factorial 10 : ℝ)) := by
    refine htay.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu_le 10) (by positivity))
      (absMax_mid_nonneg d10Iv)
  have hterm_bd : |wNet * (Real.exp (-(g * y ^ 2)) - (expDeriv g 0 ym + expDeriv g 1 ym * (y - ym) +
      ((1 / 2) * expDeriv g 2 ym) * (y - ym) ^ 2 + ((1 / 6) * expDeriv g 3 ym) * (y - ym) ^ 3 +
      ((1 / 24) * expDeriv g 4 ym) * (y - ym) ^ 4 + ((1 / 120) * expDeriv g 5 ym) * (y - ym) ^ 5 +
      ((1 / 720) * expDeriv g 6 ym) * (y - ym) ^ 6 + ((1 / 5040) * expDeriv g 7 ym) * (y - ym) ^ 7 +
      ((1 / 40320) * expDeriv g 8 ym) * (y - ym) ^ 8 + ((1 / 362880) * expDeriv g 9 ym) * (y - ym) ^ 9))| ≤
      wNetB.absMax.mid * d10Iv.absMax.mid * (h ^ 10 / (Nat.factorial 10 : ℝ)) := by
    rw [abs_mul, mul_assoc wNetB.absMax.mid]
    exact mul_le_mul (abs_le_absMax_mid hwNetM hwNet_ok) htay2 (abs_nonneg _) (absMax_mid_nonneg wNetB)
  rw [vec10R_addScaled_eval cR wNet (fun k => expDeriv g k ym) (y - ym), add_sub_add_mul_eq]
  exact (abs_add_le _ _).trans (add_le_add (hbd y hy1 hy2) hterm_bd)

lemma foldExpYTaylor_sound {ya yb : ℝ} (hyab : ya ≤ yb)
    {ymB ivB h10Fac : B}
    (hymB : Bmem ymB ((ya + yb) / 2))
    (hivB : ∀ z, ya ≤ z → z ≤ yb → Bmem ivB z)
    (hh10 : Bmem h10Fac (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ))) :
    ∀ (es : List ExpYUse) (cB : Vec10) (cR : Vec10R) (rB : B) (rR : ℝ) (f : ℝ → ℝ),
      Vec10Mem cB cR → Bmem rB rR →
      (∀ y, ya ≤ y → y ≤ yb → |f y - cR.eval (y - (ya + yb) / 2)| ≤ rR) →
      (foldExpYTaylor ymB ivB h10Fac es (cB, rB)).2.ok = true →
      ∃ cR' : Vec10R, ∃ rR' : ℝ,
        Vec10Mem (foldExpYTaylor ymB ivB h10Fac es (cB, rB)).1 cR' ∧
        Bmem (foldExpYTaylor ymB ivB h10Fac es (cB, rB)).2 rR' ∧
        ∀ y, ya ≤ y → y ≤ yb →
          |(f y + evalExpYListReal es y) - cR'.eval (y - (ya + yb) / 2)| ≤ rR' := by
  intro es; induction es with
  | nil =>
    intro cB cR rB rR f hcM hrM hbd _
    exact ⟨cR, rR, hcM, hrM, fun y h1 h2 => by simpa [evalExpYListReal] using hbd y h1 h2⟩
  | cons u rest ih =>
    intro cB cR rB rR f hcM hrM hbd hok
    have step : ∀ {dsM : Vec10} {d10M : B} {dsIv : Vec10} {d10Iv : B},
        expDerivs10 (Base97Eval.qToB u.g) ymB = (dsM, d10M) →
        expDerivs10 (Base97Eval.qToB u.g) ivB = (dsIv, d10Iv) →
        ∃ cR' : Vec10R, ∃ rR' : ℝ,
          Vec10Mem (foldExpYTaylor ymB ivB h10Fac (u :: rest) (cB, rB)).1 cR' ∧
          Bmem (foldExpYTaylor ymB ivB h10Fac (u :: rest) (cB, rB)).2 rR' ∧
          ∀ y, ya ≤ y → y ≤ yb →
            |(f y + evalExpYListReal (u :: rest) y) - cR'.eval (y - (ya + yb) / 2)| ≤ rR' := by
      intro dsM d10M dsIv d10Iv hdsM hdsIv
      rw [foldExpYTaylor_cons ymB ivB h10Fac u rest cB rB hdsM hdsIv] at hok ⊢
      dsimp only at hok ⊢
      let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
      have hr1_ok : (B.add rB (B.mul (B.mul wNetB.absMax d10Iv.absMax) h10Fac)).ok = true :=
        foldExpYTaylor_ok_mono ymB ivB h10Fac rest _ _ hok
      have hterm_ok := ((Base97Sound.add_ok_iff _ _).mp hr1_ok).2
      have hmul_ok := ((Base97Sound.mul_ok_iff _ _).mp hterm_ok).1
      have hwNet_ok : wNetB.ok = true := by
        have h := ((Base97Sound.mul_ok_iff _ _).mp hmul_ok).1; rwa [Base97Sound.absMax_ok] at h
      have hd10_ok : d10Iv.ok = true := by
        have h := ((Base97Sound.mul_ok_iff _ _).mp hmul_ok).2; rwa [Base97Sound.absMax_ok] at h
      have hgM : Bmem (Base97Eval.qToB u.g) (ratReal u.g) := Bmem_qToB u.g
      have hwNetM : Bmem wNetB (ratReal u.wPos - ratReal u.wNeg) := Bmem_sub (Bmem_qToB u.wPos) (Bmem_qToB u.wNeg)
      have hdm : Vec10Mem dsM
          ⟨expDeriv (ratReal u.g) 0 ((ya + yb) / 2), expDeriv (ratReal u.g) 1 ((ya + yb) / 2),
           expDeriv (ratReal u.g) 2 ((ya + yb) / 2), expDeriv (ratReal u.g) 3 ((ya + yb) / 2),
           expDeriv (ratReal u.g) 4 ((ya + yb) / 2), expDeriv (ratReal u.g) 5 ((ya + yb) / 2),
           expDeriv (ratReal u.g) 6 ((ya + yb) / 2), expDeriv (ratReal u.g) 7 ((ya + yb) / 2),
           expDeriv (ratReal u.g) 8 ((ya + yb) / 2), expDeriv (ratReal u.g) 9 ((ya + yb) / 2)⟩ := by
        have hh := (expDerivs10_Bmem hgM hymB).1; rwa [hdsM] at hh
      have hc1M := Vec10_addScaled_Bmem hcM hwNetM hdm
      dsimp only at hc1M
      have hr1M : Bmem (B.add rB (B.mul (B.mul wNetB.absMax d10Iv.absMax) h10Fac))
          (rR + wNetB.absMax.mid * d10Iv.absMax.mid * (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ))) :=
        Bmem_add hrM (Bmem_mul (Bmem_mul (Bmem_absMax_self wNetB) (Bmem_absMax_self d10Iv)) hh10)
      have hM : ∀ z, ya ≤ z → z ≤ yb → |expDeriv (ratReal u.g) 10 z| ≤ d10Iv.absMax.mid := fun z hz1 hz2 => by
        have hh := (expDerivs10_Bmem hgM (hivB z hz1 hz2)).2; rw [hdsIv] at hh; exact abs_le_absMax_mid hh hd10_ok
      have hbd1 := foldExpYTaylor_step_bound hyab hwNetM hwNet_ok hM hbd
      obtain ⟨cR', rR', hc', hr', hbd'⟩ :=
        ih _ _ _ _
          (fun y => f y + (ratReal u.wPos - ratReal u.wNeg) * Real.exp (-(ratReal u.g * y ^ 2)))
          hc1M hr1M hbd1 hok
      exact ⟨cR', rR', hc', hr', fun y h1 h2 => by simpa [evalExpYListReal, add_assoc] using hbd' y h1 h2⟩
    exact step Prod.mk.eta.symm Prod.mk.eta.symm

private lemma foldErfLinTaylor_cons_zero (bp : BoxParams) (ymB ivB h6Fac h10Fac : B)
    (u : ErfLinUse) (rest : List ErfLinUse) (cB : Vec10) (aB : Vec6) (r1B raB : B)
    {dsAM : Vec6} {e6M : B} {dsAIv : Vec6} {e6Bound : B}
    (ha1 : erfDerivs6 (Base97Eval.qToB u.beta0) ymB = (dsAM, e6M))
    (ha2 : erfDerivs6 (Base97Eval.qToB u.beta0) ivB = (dsAIv, e6Bound)) :
    foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB) =
      let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
      foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac rest
        (cB, Vec6.addScaled aB wNetB dsAM, r1B, B.add raB (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac)) := by
  conv_lhs => unfold foldErfLinTaylor
  extract_lets b0B wNetB
  rw [ha1, ha2]

private lemma foldErfLinTaylor_cons_neg1 (bp : BoxParams) (ymB ivB h6Fac h10Fac : B)
    (u : ErfLinUse) (rest : List ErfLinUse) (cB : Vec10) (aB : Vec6) (r1B raB : B)
    {dsAM : Vec6} {e6M : B} {dsAIv : Vec6} {e6Bound : B}
    {dsCM : Vec10} {e10M : B} {dsCIv : Vec10} {e10Iv : B}
    (ha1 : erfDerivs6 (Base97Eval.qToB u.beta0) ymB = (dsAM, e6M))
    (ha2 : erfDerivs6 (Base97Eval.qToB u.beta0) ivB = (dsAIv, e6Bound))
    (hc1 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ymB = (dsCM, e10M))
    (hc2 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ivB = (dsCIv, e10Iv)) :
    foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB) =
      let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
      foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac rest
        (Vec10.addScaled cB wNetB dsCM, Vec6.addScaled aB wNetB dsAM,
         B.add r1B (B.mul (B.mul wNetB.absMax e10Iv.absMax) h10Fac),
         B.add raB (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac)) := by
  conv_lhs => unfold foldErfLinTaylor
  extract_lets b0B wNetB
  rw [ha1, ha2]
  dsimp only
  rw [hc1, hc2]

private lemma foldErfLinTaylor_cons_pos1 (bp : BoxParams) (ymB ivB h6Fac h10Fac : B)
    (u : ErfLinUse) (rest : List ErfLinUse) (cB : Vec10) (aB : Vec6) (r1B raB : B)
    {dsAM : Vec6} {e6M : B} {dsAIv : Vec6} {e6Bound : B}
    {dsCM : Vec10} {e10M : B} {dsCIv : Vec10} {e10Iv : B}
    (ha1 : erfDerivs6 (Base97Eval.qToB u.beta0) ymB = (dsAM, e6M))
    (ha2 : erfDerivs6 (Base97Eval.qToB u.beta0) ivB = (dsAIv, e6Bound))
    (hc1 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ymB = (dsCM, e10M))
    (hc2 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ivB = (dsCIv, e10Iv)) :
    foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB) =
      let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
      foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac rest
        (Vec10.addScaled cB (B.neg wNetB) dsCM, Vec6.addScaled aB wNetB dsAM,
         B.add r1B (B.mul (B.mul (B.neg wNetB).absMax e10Iv.absMax) h10Fac),
         B.add raB (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac)) := by
  conv_lhs => unfold foldErfLinTaylor
  extract_lets b0B wNetB
  rw [ha1, ha2]
  dsimp only
  rw [hc1, hc2]

lemma foldErfLinTaylor_ok_mono (bp : BoxParams) (st : SrcState) (ymB ivB h6Fac h10Fac : B) :
    ∀ (es : List ErfLinUse) (cB : Vec10) (aB : Vec6) (r1B raB : B),
      (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).2.2.1.ok = true →
      (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).2.2.2.ok = true →
      r1B.ok = true ∧ raB.ok = true
  | [], _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | u :: rest, cB, aB, r1B, raB, h1, h2 => by
    rcases ha1 : erfDerivs6 (Base97Eval.qToB u.beta0) ymB with ⟨_, _⟩
    rcases ha2 : erfDerivs6 (Base97Eval.qToB u.beta0) ivB with ⟨_, _⟩
    cases st with
    | zero =>
      rw [foldErfLinTaylor_cons_zero bp ymB ivB h6Fac h10Fac u rest cB aB r1B raB ha1 ha2] at h1 h2
      dsimp only at h1 h2
      obtain ⟨hr1, hra⟩ := foldErfLinTaylor_ok_mono bp .zero ymB ivB h6Fac h10Fac rest _ _ _ _ h1 h2
      exact ⟨hr1, ((Base97Sound.add_ok_iff _ _).mp hra).1⟩
    | neg1 =>
      rcases hc1 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ymB with ⟨_, _⟩
      rcases hc2 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ivB with ⟨_, _⟩
      rw [foldErfLinTaylor_cons_neg1 bp ymB ivB h6Fac h10Fac u rest cB aB r1B raB ha1 ha2 hc1 hc2] at h1 h2
      dsimp only at h1 h2
      obtain ⟨hr1, hra⟩ := foldErfLinTaylor_ok_mono bp .neg1 ymB ivB h6Fac h10Fac rest _ _ _ _ h1 h2
      exact ⟨((Base97Sound.add_ok_iff _ _).mp hr1).1, ((Base97Sound.add_ok_iff _ _).mp hra).1⟩
    | pos1 =>
      rcases hc1 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ymB with ⟨_, _⟩
      rcases hc2 : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ivB with ⟨_, _⟩
      rw [foldErfLinTaylor_cons_pos1 bp ymB ivB h6Fac h10Fac u rest cB aB r1B raB ha1 ha2 hc1 hc2] at h1 h2
      dsimp only at h1 h2
      obtain ⟨hr1, hra⟩ := foldErfLinTaylor_ok_mono bp .pos1 ymB ivB h6Fac h10Fac rest _ _ _ _ h1 h2
      exact ⟨((Base97Sound.add_ok_iff _ _).mp hr1).1, ((Base97Sound.add_ok_iff _ _).mp hra).1⟩

private lemma foldErfLinTaylor_fa_step_bound {ya yb b0 wNet raR : ℝ}
    {aR : Vec6R} {fa : ℝ → ℝ} {wNetB e6Bound : B}
    (hyab : ya ≤ yb) (hwNetM : Bmem wNetB wNet) (hw_ok : wNetB.ok = true)
    (hM : ∀ z, ya ≤ z → z ≤ yb → |erfDeriv b0 6 z| ≤ e6Bound.absMax.mid)
    (hfa : ∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR) :
    ∀ y, ya ≤ y → y ≤ yb →
      |(fa y + wNet * erf (b0 * y)) -
        (Vec6R.mk
          (aR.v0 + wNet * erfDeriv b0 0 ((ya + yb) / 2))
          (aR.v1 + wNet * erfDeriv b0 1 ((ya + yb) / 2))
          (aR.v2 + wNet * ((1 / 2) * erfDeriv b0 2 ((ya + yb) / 2)))
          (aR.v3 + wNet * ((1 / 6) * erfDeriv b0 3 ((ya + yb) / 2)))
          (aR.v4 + wNet * ((1 / 24) * erfDeriv b0 4 ((ya + yb) / 2)))
          (aR.v5 + wNet * ((1 / 120) * erfDeriv b0 5 ((ya + yb) / 2)))).eval (y - (ya + yb) / 2)| ≤
        raR + wNetB.absMax.mid * e6Bound.absMax.mid * (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ)) := by
  intro y hy1 hy2
  set ym := (ya + yb) / 2
  set h := (yb - ya) / 2
  have htay := taylor_rem_bound (hasDerivAt_erfDeriv b0) (n := 5) (ym := ym)
    (absMax_mid_nonneg e6Bound) hM (by dsimp only [ym]; linarith) (by dsimp only [ym]; linarith) hy1 hy2
  rw [sum6_taylor_eq (fun k => erfDeriv b0 k ym) (y - ym)] at htay
  have hu_le : |y - ym| ≤ h := by rw [abs_le]; constructor <;> dsimp [ym, h] <;> linarith
  have htay2 : |erfDeriv b0 0 y - (erfDeriv b0 0 ym + erfDeriv b0 1 ym * (y - ym) +
      ((1 / 2) * erfDeriv b0 2 ym) * (y - ym) ^ 2 + ((1 / 6) * erfDeriv b0 3 ym) * (y - ym) ^ 3 +
      ((1 / 24) * erfDeriv b0 4 ym) * (y - ym) ^ 4 + ((1 / 120) * erfDeriv b0 5 ym) * (y - ym) ^ 5)| ≤
      e6Bound.absMax.mid * (h ^ 6 / (Nat.factorial 6 : ℝ)) := by
    refine htay.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu_le 6) (by positivity))
      (absMax_mid_nonneg e6Bound)
  have hterm_bd : |wNet * (erf (b0 * y) - (erfDeriv b0 0 ym + erfDeriv b0 1 ym * (y - ym) +
      ((1 / 2) * erfDeriv b0 2 ym) * (y - ym) ^ 2 + ((1 / 6) * erfDeriv b0 3 ym) * (y - ym) ^ 3 +
      ((1 / 24) * erfDeriv b0 4 ym) * (y - ym) ^ 4 + ((1 / 120) * erfDeriv b0 5 ym) * (y - ym) ^ 5))| ≤
      wNetB.absMax.mid * e6Bound.absMax.mid * (h ^ 6 / (Nat.factorial 6 : ℝ)) := by
    rw [abs_mul, mul_assoc wNetB.absMax.mid]
    exact mul_le_mul (abs_le_absMax_mid hwNetM hw_ok) htay2 (abs_nonneg _) (absMax_mid_nonneg wNetB)
  rw [vec6R_addScaled_eval aR wNet (fun k => erfDeriv b0 k ym) (y - ym), add_sub_add_mul_eq]
  exact (abs_add_le _ _).trans (add_le_add (hfa y hy1 hy2) hterm_bd)

private lemma foldErfLinTaylor_fc_step_bound {ya yb βst wc r1R : ℝ}
    {cR : Vec10R} {fc : ℝ → ℝ} {wcB e10Iv : B}
    (hyab : ya ≤ yb) (hwcM : Bmem wcB wc) (hw_ok : wcB.ok = true)
    (hM : ∀ z, ya ≤ z → z ≤ yb → |erfDeriv βst 10 z| ≤ e10Iv.absMax.mid)
    (hfc : ∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R) :
    ∀ y, ya ≤ y → y ≤ yb →
      |(fc y + wc * erf (βst * y)) -
        (Vec10R.mk
          (cR.v0 + wc * erfDeriv βst 0 ((ya + yb) / 2))
          (cR.v1 + wc * erfDeriv βst 1 ((ya + yb) / 2))
          (cR.v2 + wc * ((1 / 2) * erfDeriv βst 2 ((ya + yb) / 2)))
          (cR.v3 + wc * ((1 / 6) * erfDeriv βst 3 ((ya + yb) / 2)))
          (cR.v4 + wc * ((1 / 24) * erfDeriv βst 4 ((ya + yb) / 2)))
          (cR.v5 + wc * ((1 / 120) * erfDeriv βst 5 ((ya + yb) / 2)))
          (cR.v6 + wc * ((1 / 720) * erfDeriv βst 6 ((ya + yb) / 2)))
          (cR.v7 + wc * ((1 / 5040) * erfDeriv βst 7 ((ya + yb) / 2)))
          (cR.v8 + wc * ((1 / 40320) * erfDeriv βst 8 ((ya + yb) / 2)))
          (cR.v9 + wc * ((1 / 362880) * erfDeriv βst 9 ((ya + yb) / 2)))).eval (y - (ya + yb) / 2)| ≤
        r1R + wcB.absMax.mid * e10Iv.absMax.mid * (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ)) := by
  intro y hy1 hy2
  set ym := (ya + yb) / 2
  set h := (yb - ya) / 2
  have htay := taylor_rem_bound (hasDerivAt_erfDeriv βst) (n := 9) (ym := ym)
    (absMax_mid_nonneg e10Iv) hM (by dsimp only [ym]; linarith) (by dsimp only [ym]; linarith) hy1 hy2
  rw [sum10_taylor_eq (fun k => erfDeriv βst k ym) (y - ym)] at htay
  have hu_le : |y - ym| ≤ h := by rw [abs_le]; constructor <;> dsimp [ym, h] <;> linarith
  have htay2 : |erfDeriv βst 0 y - (erfDeriv βst 0 ym + erfDeriv βst 1 ym * (y - ym) +
      ((1 / 2) * erfDeriv βst 2 ym) * (y - ym) ^ 2 + ((1 / 6) * erfDeriv βst 3 ym) * (y - ym) ^ 3 +
      ((1 / 24) * erfDeriv βst 4 ym) * (y - ym) ^ 4 + ((1 / 120) * erfDeriv βst 5 ym) * (y - ym) ^ 5 +
      ((1 / 720) * erfDeriv βst 6 ym) * (y - ym) ^ 6 + ((1 / 5040) * erfDeriv βst 7 ym) * (y - ym) ^ 7 +
      ((1 / 40320) * erfDeriv βst 8 ym) * (y - ym) ^ 8 + ((1 / 362880) * erfDeriv βst 9 ym) * (y - ym) ^ 9)| ≤
      e10Iv.absMax.mid * (h ^ 10 / (Nat.factorial 10 : ℝ)) := by
    refine htay.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu_le 10) (by positivity))
      (absMax_mid_nonneg e10Iv)
  have hterm_bd : |wc * (erf (βst * y) - (erfDeriv βst 0 ym + erfDeriv βst 1 ym * (y - ym) +
      ((1 / 2) * erfDeriv βst 2 ym) * (y - ym) ^ 2 + ((1 / 6) * erfDeriv βst 3 ym) * (y - ym) ^ 3 +
      ((1 / 24) * erfDeriv βst 4 ym) * (y - ym) ^ 4 + ((1 / 120) * erfDeriv βst 5 ym) * (y - ym) ^ 5 +
      ((1 / 720) * erfDeriv βst 6 ym) * (y - ym) ^ 6 + ((1 / 5040) * erfDeriv βst 7 ym) * (y - ym) ^ 7 +
      ((1 / 40320) * erfDeriv βst 8 ym) * (y - ym) ^ 8 + ((1 / 362880) * erfDeriv βst 9 ym) * (y - ym) ^ 9))| ≤
      wcB.absMax.mid * e10Iv.absMax.mid * (h ^ 10 / (Nat.factorial 10 : ℝ)) := by
    rw [abs_mul, mul_assoc wcB.absMax.mid]
    exact mul_le_mul (abs_le_absMax_mid hwcM hw_ok) htay2 (abs_nonneg _) (absMax_mid_nonneg wcB)
  rw [vec10R_addScaled_eval cR wc (fun k => erfDeriv βst k ym) (y - ym), add_sub_add_mul_eq]
  exact (abs_add_le _ _).trans (add_le_add (hfc y hy1 hy2) hterm_bd)

private lemma foldErfLinTaylor_step_zero {bp : BoxParams} {r β v : ℝ} (_hbp : bp.Sound r β v)
    {ya yb : ℝ} (hyab : ya ≤ yb) {ymB ivB h6Fac h10Fac : B}
    (hymB : Bmem ymB ((ya + yb) / 2)) (hivB : ∀ z, ya ≤ z → z ≤ yb → Bmem ivB z)
    (hh6 : Bmem h6Fac (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ)))
    (u : ErfLinUse) (rest : List ErfLinUse)
    (cB : Vec10) (cR : Vec10R) (aB : Vec6) (aR : Vec6R)
    (r1B : B) (r1R : ℝ) (raB : B) (raR : ℝ) (fc fa : ℝ → ℝ)
    (hcM : Vec10Mem cB cR) (haM : Vec6Mem aB aR) (hr1M : Bmem r1B r1R) (hraM : Bmem raB raR)
    (hfc : ∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R)
    (hfa : ∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR)
    (hok1 : (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.1.ok = true)
    (hok2 : (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.2.ok = true)
    {dsAM : Vec6} {e6M : B} {dsAIv : Vec6} {e6Bound : B}
    (hda6M : erfDerivs6 (Base97Eval.qToB u.beta0) ymB = (dsAM, e6M))
    (hda6Iv : erfDerivs6 (Base97Eval.qToB u.beta0) ivB = (dsAIv, e6Bound))
    (ih : ∀ (cB : Vec10) (cR : Vec10R) (aB : Vec6) (aR : Vec6R)
      (r1B : B) (r1R : ℝ) (raB : B) (raR : ℝ) (fc fa : ℝ → ℝ),
      Vec10Mem cB cR → Vec6Mem aB aR → Bmem r1B r1R → Bmem raB raR →
      (∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R) →
      (∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR) →
      (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.1.ok = true →
      (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.2.ok = true →
      ∃ cR' : Vec10R, ∃ aR' : Vec6R, ∃ r1R' raR' : ℝ,
        Vec10Mem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).1 cR' ∧
        Vec6Mem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.1 aR' ∧
        Bmem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.1 r1R' ∧
        Bmem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.2 raR' ∧
        ∀ a y : ℝ, |a| ≤ 1 → ya ≤ y → y ≤ yb →
          (fc y + a * fa y + evalErfLinListReal bp rest SrcState.zero.cReal a y) ≥
            cR'.eval (y - (ya + yb) / 2) + a * aR'.eval (y - (ya + yb) / 2) - (r1R' + raR')) :
    ∃ cR' : Vec10R, ∃ aR' : Vec6R, ∃ r1R' raR' : ℝ,
      Vec10Mem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).1 cR' ∧
      Vec6Mem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.1 aR' ∧
      Bmem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.1 r1R' ∧
      Bmem (foldErfLinTaylor bp .zero ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.2 raR' ∧
      ∀ a y : ℝ, |a| ≤ 1 → ya ≤ y → y ≤ yb →
        (fc y + a * fa y + evalErfLinListReal bp (u :: rest) SrcState.zero.cReal a y) ≥
          cR'.eval (y - (ya + yb) / 2) + a * aR'.eval (y - (ya + yb) / 2) - (r1R' + raR') := by
  rw [foldErfLinTaylor_cons_zero bp ymB ivB h6Fac h10Fac u rest cB aB r1B raB hda6M hda6Iv] at hok1 hok2 ⊢
  dsimp only at hok1 hok2 ⊢
  let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
  let b0 := ratReal u.beta0
  let wNet := ratReal u.wPos - ratReal u.wNeg
  have hra_ok : (B.add raB (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac)).ok = true :=
    (foldErfLinTaylor_ok_mono bp .zero ymB ivB h6Fac h10Fac rest _ _ _ _ hok1 hok2).2
  have hm_ok := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hra_ok).2).1
  have hw_ok : wNetB.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hm_ok).1; rwa [Base97Sound.absMax_ok] at h
  have he6_ok : e6Bound.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hm_ok).2; rwa [Base97Sound.absMax_ok] at h
  have hb0M : Bmem (Base97Eval.qToB u.beta0) b0 := Bmem_qToB u.beta0
  have hwNetM : Bmem wNetB wNet := Bmem_sub (Bmem_qToB u.wPos) (Bmem_qToB u.wNeg)
  have hdaM : Vec6Mem dsAM
      ⟨erfDeriv b0 0 ((ya + yb) / 2), erfDeriv b0 1 ((ya + yb) / 2), erfDeriv b0 2 ((ya + yb) / 2),
       erfDeriv b0 3 ((ya + yb) / 2), erfDeriv b0 4 ((ya + yb) / 2), erfDeriv b0 5 ((ya + yb) / 2)⟩ := by
    have hh := (erfDerivs6_Bmem hb0M hymB).1; rwa [hda6M] at hh
  have ha1M := Vec6_addScaled_Bmem haM hwNetM hdaM
  dsimp only at ha1M
  have hra1M : Bmem (B.add raB (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac))
      (raR + wNetB.absMax.mid * e6Bound.absMax.mid * (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ))) :=
    Bmem_add hraM (Bmem_mul (Bmem_mul (Bmem_absMax_self wNetB) (Bmem_absMax_self e6Bound)) hh6)
  have hM : ∀ z, ya ≤ z → z ≤ yb → |erfDeriv b0 6 z| ≤ e6Bound.absMax.mid := fun z hz1 hz2 => by
    have hh := (erfDerivs6_Bmem hb0M (hivB z hz1 hz2)).2; rw [hda6Iv] at hh; exact abs_le_absMax_mid hh he6_ok
  have hfa1 := foldErfLinTaylor_fa_step_bound hyab hwNetM hw_ok hM hfa
  obtain ⟨cR', aR', r1R', raR', hc', ha', hr1', hra', hge⟩ :=
    ih cB cR _ _ r1B r1R _ _ fc (fun y => fa y + wNet * erf (b0 * y))
      hcM ha1M hr1M hra1M hfc hfa1 hok1 hok2
  refine ⟨cR', aR', r1R', raR', hc', ha', hr1', hra', fun a y ha1 hy1 hy2 => ?_⟩
  have h1 := hge a y ha1 hy1 hy2
  have heq : fc y + a * fa y + evalErfLinListReal bp (u :: rest) SrcState.zero.cReal a y =
      fc y + a * (fa y + wNet * erf (b0 * y)) + evalErfLinListReal bp rest SrcState.zero.cReal a y := by
    simp only [evalErfLinListReal, SrcState.cReal, b0, wNet]; ring
  linarith

private lemma foldErfLinTaylor_step_neg1 {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {ya yb : ℝ} (hyab : ya ≤ yb) {ymB ivB h6Fac h10Fac : B}
    (hymB : Bmem ymB ((ya + yb) / 2)) (hivB : ∀ z, ya ≤ z → z ≤ yb → Bmem ivB z)
    (hh6 : Bmem h6Fac (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ)))
    (hh10 : Bmem h10Fac (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ)))
    (u : ErfLinUse) (rest : List ErfLinUse)
    (cB : Vec10) (cR : Vec10R) (aB : Vec6) (aR : Vec6R)
    (r1B : B) (r1R : ℝ) (raB : B) (raR : ℝ) (fc fa : ℝ → ℝ)
    (hcM : Vec10Mem cB cR) (haM : Vec6Mem aB aR) (hr1M : Bmem r1B r1R) (hraM : Bmem raB raR)
    (hfc : ∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R)
    (hfa : ∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR)
    (hok1 : (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.1.ok = true)
    (hok2 : (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.2.ok = true)
    {dsAM : Vec6} {e6M : B} {dsAIv : Vec6} {e6Bound : B}
    {dsCM : Vec10} {e10M : B} {dsCIv : Vec10} {e10Iv : B}
    (hda6M : erfDerivs6 (Base97Eval.qToB u.beta0) ymB = (dsAM, e6M))
    (hda6Iv : erfDerivs6 (Base97Eval.qToB u.beta0) ivB = (dsAIv, e6Bound))
    (hdc10M : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ymB = (dsCM, e10M))
    (hdc10Iv : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ivB = (dsCIv, e10Iv))
    (ih : ∀ (cB : Vec10) (cR : Vec10R) (aB : Vec6) (aR : Vec6R)
      (r1B : B) (r1R : ℝ) (raB : B) (raR : ℝ) (fc fa : ℝ → ℝ),
      Vec10Mem cB cR → Vec6Mem aB aR → Bmem r1B r1R → Bmem raB raR →
      (∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R) →
      (∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR) →
      (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.1.ok = true →
      (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.2.ok = true →
      ∃ cR' : Vec10R, ∃ aR' : Vec6R, ∃ r1R' raR' : ℝ,
        Vec10Mem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).1 cR' ∧
        Vec6Mem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.1 aR' ∧
        Bmem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.1 r1R' ∧
        Bmem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.2 raR' ∧
        ∀ a y : ℝ, |a| ≤ 1 → ya ≤ y → y ≤ yb →
          (fc y + a * fa y + evalErfLinListReal bp rest SrcState.neg1.cReal a y) ≥
            cR'.eval (y - (ya + yb) / 2) + a * aR'.eval (y - (ya + yb) / 2) - (r1R' + raR')) :
    ∃ cR' : Vec10R, ∃ aR' : Vec6R, ∃ r1R' raR' : ℝ,
      Vec10Mem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).1 cR' ∧
      Vec6Mem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.1 aR' ∧
      Bmem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.1 r1R' ∧
      Bmem (foldErfLinTaylor bp .neg1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.2 raR' ∧
      ∀ a y : ℝ, |a| ≤ 1 → ya ≤ y → y ≤ yb →
        (fc y + a * fa y + evalErfLinListReal bp (u :: rest) SrcState.neg1.cReal a y) ≥
          cR'.eval (y - (ya + yb) / 2) + a * aR'.eval (y - (ya + yb) / 2) - (r1R' + raR') := by
  rw [foldErfLinTaylor_cons_neg1 bp ymB ivB h6Fac h10Fac u rest cB aB r1B raB hda6M hda6Iv hdc10M hdc10Iv] at hok1 hok2 ⊢
  dsimp only at hok1 hok2 ⊢
  let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
  let b0 := ratReal u.beta0
  let wNet := ratReal u.wPos - ratReal u.wNeg
  let βst := betaStar b0 (ratReal bp.rLo) (ratReal bp.rHi) (ratReal bp.vLo) (ratReal bp.vHi)
  obtain ⟨hr1_ok, hra_ok⟩ := foldErfLinTaylor_ok_mono bp .neg1 ymB ivB h6Fac h10Fac rest _ _ _ _ hok1 hok2
  have hb0M : Bmem (Base97Eval.qToB u.beta0) b0 := Bmem_qToB u.beta0
  have hwNetM : Bmem wNetB wNet := Bmem_sub (Bmem_qToB u.wPos) (Bmem_qToB u.wNeg)
  have hbStM : Bmem (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) βst :=
    Base97Sound.Bmem_betaStarBall hb0M hbp.rLoB_ok hbp.rHiB_ok hbp.vLoB_ok hbp.vHiB_ok
  have hdaM : Vec6Mem dsAM
      ⟨erfDeriv b0 0 ((ya + yb) / 2), erfDeriv b0 1 ((ya + yb) / 2), erfDeriv b0 2 ((ya + yb) / 2),
       erfDeriv b0 3 ((ya + yb) / 2), erfDeriv b0 4 ((ya + yb) / 2), erfDeriv b0 5 ((ya + yb) / 2)⟩ := by
    have hh := (erfDerivs6_Bmem hb0M hymB).1; rwa [hda6M] at hh
  have ha1M := Vec6_addScaled_Bmem haM hwNetM hdaM
  dsimp only at ha1M
  have hra1M : Bmem (B.add raB (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac))
      (raR + wNetB.absMax.mid * e6Bound.absMax.mid * (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ))) :=
    Bmem_add hraM (Bmem_mul (Bmem_mul (Bmem_absMax_self wNetB) (Bmem_absMax_self e6Bound)) hh6)
  have hma_ok := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hra_ok).2).1
  have hw_ok : wNetB.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hma_ok).1; rwa [Base97Sound.absMax_ok] at h
  have he6_ok : e6Bound.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hma_ok).2; rwa [Base97Sound.absMax_ok] at h
  have hMa : ∀ z, ya ≤ z → z ≤ yb → |erfDeriv b0 6 z| ≤ e6Bound.absMax.mid := fun z hz1 hz2 => by
    have hh := (erfDerivs6_Bmem hb0M (hivB z hz1 hz2)).2; rw [hda6Iv] at hh; exact abs_le_absMax_mid hh he6_ok
  have hfa1 := foldErfLinTaylor_fa_step_bound hyab hwNetM hw_ok hMa hfa
  have hdcM : Vec10Mem dsCM
      ⟨erfDeriv βst 0 ((ya + yb) / 2), erfDeriv βst 1 ((ya + yb) / 2), erfDeriv βst 2 ((ya + yb) / 2),
       erfDeriv βst 3 ((ya + yb) / 2), erfDeriv βst 4 ((ya + yb) / 2), erfDeriv βst 5 ((ya + yb) / 2),
       erfDeriv βst 6 ((ya + yb) / 2), erfDeriv βst 7 ((ya + yb) / 2), erfDeriv βst 8 ((ya + yb) / 2),
       erfDeriv βst 9 ((ya + yb) / 2)⟩ := by
    have hh := (erfDerivs10_Bmem hbStM hymB).1; rwa [hdc10M] at hh
  have hc1M := Vec10_addScaled_Bmem hcM hwNetM hdcM
  dsimp only at hc1M
  have hr11M : Bmem (B.add r1B (B.mul (B.mul wNetB.absMax e10Iv.absMax) h10Fac))
      (r1R + wNetB.absMax.mid * e10Iv.absMax.mid * (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ))) :=
    Bmem_add hr1M (Bmem_mul (Bmem_mul (Bmem_absMax_self wNetB) (Bmem_absMax_self e10Iv)) hh10)
  have hmc_ok := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hr1_ok).2).1
  have he10_ok : e10Iv.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hmc_ok).2; rwa [Base97Sound.absMax_ok] at h
  have hMc : ∀ z, ya ≤ z → z ≤ yb → |erfDeriv βst 10 z| ≤ e10Iv.absMax.mid := fun z hz1 hz2 => by
    have hh := (erfDerivs10_Bmem hbStM (hivB z hz1 hz2)).2; rw [hdc10Iv] at hh; exact abs_le_absMax_mid hh he10_ok
  have hfc1 := foldErfLinTaylor_fc_step_bound hyab hwNetM hw_ok hMc hfc
  obtain ⟨cR', aR', r1R', raR', hc', ha', hr1', hra', hge⟩ :=
    ih _ _ _ _ _ _ _ _ (fun y => fc y + wNet * erf (βst * y)) (fun y => fa y + wNet * erf (b0 * y))
      hc1M ha1M hr11M hra1M hfc1 hfa1 hok1 hok2
  refine ⟨cR', aR', r1R', raR', hc', ha', hr1', hra', fun a y ha1 hy1 hy2 => ?_⟩
  have h1 := hge a y ha1 hy1 hy2
  have heq : fc y + a * fa y + evalErfLinListReal bp (u :: rest) SrcState.neg1.cReal a y =
      (fc y + wNet * erf (βst * y)) + a * (fa y + wNet * erf (b0 * y)) +
        evalErfLinListReal bp rest SrcState.neg1.cReal a y := by
    simp only [evalErfLinListReal, SrcState.cReal, b0, wNet, βst]; ring
  linarith

private lemma foldErfLinTaylor_step_pos1 {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {ya yb : ℝ} (hyab : ya ≤ yb) {ymB ivB h6Fac h10Fac : B}
    (hymB : Bmem ymB ((ya + yb) / 2)) (hivB : ∀ z, ya ≤ z → z ≤ yb → Bmem ivB z)
    (hh6 : Bmem h6Fac (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ)))
    (hh10 : Bmem h10Fac (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ)))
    (u : ErfLinUse) (rest : List ErfLinUse)
    (cB : Vec10) (cR : Vec10R) (aB : Vec6) (aR : Vec6R)
    (r1B : B) (r1R : ℝ) (raB : B) (raR : ℝ) (fc fa : ℝ → ℝ)
    (hcM : Vec10Mem cB cR) (haM : Vec6Mem aB aR) (hr1M : Bmem r1B r1R) (hraM : Bmem raB raR)
    (hfc : ∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R)
    (hfa : ∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR)
    (hok1 : (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.1.ok = true)
    (hok2 : (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.2.ok = true)
    {dsAM : Vec6} {e6M : B} {dsAIv : Vec6} {e6Bound : B}
    {dsCM : Vec10} {e10M : B} {dsCIv : Vec10} {e10Iv : B}
    (hda6M : erfDerivs6 (Base97Eval.qToB u.beta0) ymB = (dsAM, e6M))
    (hda6Iv : erfDerivs6 (Base97Eval.qToB u.beta0) ivB = (dsAIv, e6Bound))
    (hdc10M : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ymB = (dsCM, e10M))
    (hdc10Iv : erfDerivs10 (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) ivB = (dsCIv, e10Iv))
    (ih : ∀ (cB : Vec10) (cR : Vec10R) (aB : Vec6) (aR : Vec6R)
      (r1B : B) (r1R : ℝ) (raB : B) (raR : ℝ) (fc fa : ℝ → ℝ),
      Vec10Mem cB cR → Vec6Mem aB aR → Bmem r1B r1R → Bmem raB raR →
      (∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R) →
      (∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR) →
      (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.1.ok = true →
      (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.2.ok = true →
      ∃ cR' : Vec10R, ∃ aR' : Vec6R, ∃ r1R' raR' : ℝ,
        Vec10Mem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).1 cR' ∧
        Vec6Mem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.1 aR' ∧
        Bmem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.1 r1R' ∧
        Bmem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac rest (cB, aB, r1B, raB)).2.2.2 raR' ∧
        ∀ a y : ℝ, |a| ≤ 1 → ya ≤ y → y ≤ yb →
          (fc y + a * fa y + evalErfLinListReal bp rest SrcState.pos1.cReal a y) ≥
            cR'.eval (y - (ya + yb) / 2) + a * aR'.eval (y - (ya + yb) / 2) - (r1R' + raR')) :
    ∃ cR' : Vec10R, ∃ aR' : Vec6R, ∃ r1R' raR' : ℝ,
      Vec10Mem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).1 cR' ∧
      Vec6Mem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.1 aR' ∧
      Bmem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.1 r1R' ∧
      Bmem (foldErfLinTaylor bp .pos1 ymB ivB h6Fac h10Fac (u :: rest) (cB, aB, r1B, raB)).2.2.2 raR' ∧
      ∀ a y : ℝ, |a| ≤ 1 → ya ≤ y → y ≤ yb →
        (fc y + a * fa y + evalErfLinListReal bp (u :: rest) SrcState.pos1.cReal a y) ≥
          cR'.eval (y - (ya + yb) / 2) + a * aR'.eval (y - (ya + yb) / 2) - (r1R' + raR') := by
  rw [foldErfLinTaylor_cons_pos1 bp ymB ivB h6Fac h10Fac u rest cB aB r1B raB hda6M hda6Iv hdc10M hdc10Iv] at hok1 hok2 ⊢
  dsimp only at hok1 hok2 ⊢
  let wNetB := B.sub (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)
  let b0 := ratReal u.beta0
  let wNet := ratReal u.wPos - ratReal u.wNeg
  let βst := betaStar b0 (ratReal bp.rLo) (ratReal bp.rHi) (ratReal bp.vLo) (ratReal bp.vHi)
  obtain ⟨hr1_ok, hra_ok⟩ := foldErfLinTaylor_ok_mono bp .pos1 ymB ivB h6Fac h10Fac rest _ _ _ _ hok1 hok2
  have hb0M : Bmem (Base97Eval.qToB u.beta0) b0 := Bmem_qToB u.beta0
  have hwNetM : Bmem wNetB wNet := Bmem_sub (Bmem_qToB u.wPos) (Bmem_qToB u.wNeg)
  have hwcM : Bmem (B.neg wNetB) (-wNet) := Bmem_neg hwNetM
  have hbStM : Bmem (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) βst :=
    Base97Sound.Bmem_betaStarBall hb0M hbp.rLoB_ok hbp.rHiB_ok hbp.vLoB_ok hbp.vHiB_ok
  have hdaM : Vec6Mem dsAM
      ⟨erfDeriv b0 0 ((ya + yb) / 2), erfDeriv b0 1 ((ya + yb) / 2), erfDeriv b0 2 ((ya + yb) / 2),
       erfDeriv b0 3 ((ya + yb) / 2), erfDeriv b0 4 ((ya + yb) / 2), erfDeriv b0 5 ((ya + yb) / 2)⟩ := by
    have hh := (erfDerivs6_Bmem hb0M hymB).1; rwa [hda6M] at hh
  have ha1M := Vec6_addScaled_Bmem haM hwNetM hdaM
  dsimp only at ha1M
  have hra1M : Bmem (B.add raB (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac))
      (raR + wNetB.absMax.mid * e6Bound.absMax.mid * (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ))) :=
    Bmem_add hraM (Bmem_mul (Bmem_mul (Bmem_absMax_self wNetB) (Bmem_absMax_self e6Bound)) hh6)
  have hma_ok := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hra_ok).2).1
  have hw_ok : wNetB.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hma_ok).1; rwa [Base97Sound.absMax_ok] at h
  have he6_ok : e6Bound.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hma_ok).2; rwa [Base97Sound.absMax_ok] at h
  have hMa : ∀ z, ya ≤ z → z ≤ yb → |erfDeriv b0 6 z| ≤ e6Bound.absMax.mid := fun z hz1 hz2 => by
    have hh := (erfDerivs6_Bmem hb0M (hivB z hz1 hz2)).2; rw [hda6Iv] at hh; exact abs_le_absMax_mid hh he6_ok
  have hfa1 := foldErfLinTaylor_fa_step_bound hyab hwNetM hw_ok hMa hfa
  have hdcM : Vec10Mem dsCM
      ⟨erfDeriv βst 0 ((ya + yb) / 2), erfDeriv βst 1 ((ya + yb) / 2), erfDeriv βst 2 ((ya + yb) / 2),
       erfDeriv βst 3 ((ya + yb) / 2), erfDeriv βst 4 ((ya + yb) / 2), erfDeriv βst 5 ((ya + yb) / 2),
       erfDeriv βst 6 ((ya + yb) / 2), erfDeriv βst 7 ((ya + yb) / 2), erfDeriv βst 8 ((ya + yb) / 2),
       erfDeriv βst 9 ((ya + yb) / 2)⟩ := by
    have hh := (erfDerivs10_Bmem hbStM hymB).1; rwa [hdc10M] at hh
  have hc1M := Vec10_addScaled_Bmem hcM hwcM hdcM
  dsimp only at hc1M
  have hr11M : Bmem (B.add r1B (B.mul (B.mul (B.neg wNetB).absMax e10Iv.absMax) h10Fac))
      (r1R + (B.neg wNetB).absMax.mid * e10Iv.absMax.mid * (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ))) :=
    Bmem_add hr1M (Bmem_mul (Bmem_mul (Bmem_absMax_self _) (Bmem_absMax_self e10Iv)) hh10)
  have hmc_ok := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hr1_ok).2).1
  have hwc_ok : (B.neg wNetB).ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hmc_ok).1; rwa [Base97Sound.absMax_ok] at h
  have he10_ok : e10Iv.ok = true := by
    have h := ((Base97Sound.mul_ok_iff _ _).mp hmc_ok).2; rwa [Base97Sound.absMax_ok] at h
  have hMc : ∀ z, ya ≤ z → z ≤ yb → |erfDeriv βst 10 z| ≤ e10Iv.absMax.mid := fun z hz1 hz2 => by
    have hh := (erfDerivs10_Bmem hbStM (hivB z hz1 hz2)).2; rw [hdc10Iv] at hh; exact abs_le_absMax_mid hh he10_ok
  have hfc1 := foldErfLinTaylor_fc_step_bound hyab hwcM hwc_ok hMc hfc
  obtain ⟨cR', aR', r1R', raR', hc', ha', hr1', hra', hge⟩ :=
    ih _ _ _ _ _ _ _ _ (fun y => fc y + (-wNet) * erf (βst * y)) (fun y => fa y + wNet * erf (b0 * y))
      hc1M ha1M hr11M hra1M hfc1 hfa1 hok1 hok2
  refine ⟨cR', aR', r1R', raR', hc', ha', hr1', hra', fun a y ha1 hy1 hy2 => ?_⟩
  have h1 := hge a y ha1 hy1 hy2
  have heq : fc y + a * fa y + evalErfLinListReal bp (u :: rest) SrcState.pos1.cReal a y =
      (fc y + (-wNet) * erf (βst * y)) + a * (fa y + wNet * erf (b0 * y)) +
        evalErfLinListReal bp rest SrcState.pos1.cReal a y := by
    simp only [evalErfLinListReal, SrcState.cReal, b0, wNet, βst]; ring
  linarith

lemma foldErfLinTaylor_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (st : SrcState) {ya yb : ℝ} (hyab : ya ≤ yb)
    {ymB ivB h6Fac h10Fac : B}
    (hymB : Bmem ymB ((ya + yb) / 2))
    (hivB : ∀ z, ya ≤ z → z ≤ yb → Bmem ivB z)
    (hh6 : Bmem h6Fac (((yb - ya) / 2) ^ 6 / (Nat.factorial 6 : ℝ)))
    (hh10 : Bmem h10Fac (((yb - ya) / 2) ^ 10 / (Nat.factorial 10 : ℝ))) :
    ∀ (es : List ErfLinUse) (cB : Vec10) (cR : Vec10R) (aB : Vec6) (aR : Vec6R)
      (r1B : B) (r1R : ℝ) (raB : B) (raR : ℝ) (fc fa : ℝ → ℝ),
      Vec10Mem cB cR → Vec6Mem aB aR → Bmem r1B r1R → Bmem raB raR →
      (∀ y, ya ≤ y → y ≤ yb → |fc y - cR.eval (y - (ya + yb) / 2)| ≤ r1R) →
      (∀ y, ya ≤ y → y ≤ yb → |fa y - aR.eval (y - (ya + yb) / 2)| ≤ raR) →
      (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).2.2.1.ok = true →
      (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).2.2.2.ok = true →
      ∃ cR' : Vec10R, ∃ aR' : Vec6R, ∃ r1R' raR' : ℝ,
        Vec10Mem (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).1 cR' ∧
        Vec6Mem (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).2.1 aR' ∧
        Bmem (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).2.2.1 r1R' ∧
        Bmem (foldErfLinTaylor bp st ymB ivB h6Fac h10Fac es (cB, aB, r1B, raB)).2.2.2 raR' ∧
        ∀ a y : ℝ, |a| ≤ 1 → ya ≤ y → y ≤ yb →
          (fc y + a * fa y + evalErfLinListReal bp es st.cReal a y) ≥
            cR'.eval (y - (ya + yb) / 2) + a * aR'.eval (y - (ya + yb) / 2) - (r1R' + raR') := by
  intro es; induction es with
  | nil =>
    intro cB cR aB aR r1B r1R raB raR fc fa hcM haM hr1M hraM hfc hfa _ _
    exact ⟨cR, aR, r1R, raR, hcM, haM, hr1M, hraM, fun a y ha1 hy1 hy2 => by
      simp only [evalErfLinListReal, add_zero]
      have h1 := (abs_le.mp (hfc y hy1 hy2)).1
      have h2 : |a * (fa y - aR.eval (y - (ya + yb) / 2))| ≤ raR := by
        rw [abs_mul]
        calc |a| * |fa y - aR.eval (y - (ya + yb) / 2)|
            ≤ 1 * raR := mul_le_mul ha1 (hfa y hy1 hy2) (abs_nonneg _) zero_le_one
          _ = raR := one_mul _
      linarith [(abs_le.mp h2).1]⟩
  | cons u rest ih =>
    intro cB cR aB aR r1B r1R raB raR fc fa hcM haM hr1M hraM hfc hfa hok1 hok2
    cases st with
    | zero =>
      exact foldErfLinTaylor_step_zero hbp hyab hymB hivB hh6 u rest cB cR aB aR r1B r1R raB raR fc fa
        hcM haM hr1M hraM hfc hfa hok1 hok2 Prod.mk.eta.symm Prod.mk.eta.symm ih
    | neg1 =>
      exact foldErfLinTaylor_step_neg1 hbp hyab hymB hivB hh6 hh10 u rest cB cR aB aR r1B r1R raB raR fc fa
        hcM haM hr1M hraM hfc hfa hok1 hok2 Prod.mk.eta.symm Prod.mk.eta.symm Prod.mk.eta.symm Prod.mk.eta.symm ih
    | pos1 =>
      exact foldErfLinTaylor_step_pos1 hbp hyab hymB hivB hh6 hh10 u rest cB cR aB aR r1B r1R raB raR fc fa
        hcM haM hr1M hraM hfc hfa hok1 hok2 Prod.mk.eta.symm Prod.mk.eta.symm Prod.mk.eta.symm Prod.mk.eta.symm ih


end YuQ9.Interior.SmoothBridge


