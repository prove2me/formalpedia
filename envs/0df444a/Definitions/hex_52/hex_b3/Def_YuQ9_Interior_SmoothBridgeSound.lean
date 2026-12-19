-- Prove2me | Definitions.hex_52.hex_b3.Def_YuQ9_Interior_SmoothBridgeSound
-- name    : YuQ9_Interior_SmoothBridgeSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T17:59:14.160547+00:00
-- url     : https://prove2.me/theorems/52b3862e-06a9-55fb-b60d-2a926f9f57f1
-- title:
--   Upstream lift: YuQ9.Interior.SmoothBridgeSound
-- statement:
--   Verbatim lift of the upstream file YuQ9.Interior.SmoothBridgeSound from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: **Soundness of `checkSmoothPanel`** on `T₀ × [ya, yb]`: produces `Δ_p` with `Bmem diffPanel Δ_p` such that `evalFull pspec a b y ≤ P_base a b y + ep3 + lorenz + expY + erfLin + Δ_p`! -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_39.hex_19.Def_QStab_Cert_Pair_Leaf
import Definitions.hex_62.hex_b7.Def_YuQ9_Interior_SmoothBridgeTaylor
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
# `YuQ9.Interior.SmoothBridgeSound`: Panel/Tail & Leaf Soundness for Smooth (`low_beta`) Leaves

Builds on `YuQ9.Interior.SmoothBridgeTaylor` to prove:
- `checkSmoothPanel_sound` (on `T₀ × [ya, yb]`),
- `checkSmoothTail_sound` (on `T₀ × [K, ∞)`),
- `checkStatePanels_sound`, `checkSmoothState_sound`, `checkSmoothLeaf_sound`,
- `checkSmoothShardAgainstLowBeta_sound`, `smoothShard_step_noLorenz`, `smoothShard_step_lorenz`,
- `slabStrict_of_int_slabs` (unifying standard `Poly3D` and smooth `LowBeta` interior slabs!).
-/

set_option autoImplicit false

namespace YuQ9.Interior.SmoothBridge

open Finset YuHalf.Cert QStab YuQ9.Cert YuQ9.Cert.Base97Eval YuQ9.Cert.Base97Sound
open YuQ9.Cert.Poly3D YuQ9.Cert.LeafPolyBridge YuQ9.Base97 YuQ9.Base97.BernsteinUr
open YuQ9.Fourier YuQ9.Tails

private lemma addActiveEp3_sound (yBound : RatQ) :
    ∀ (ep3 : List (RatPair × RatPair)) (cTerms : List (ℕ × QInt)) (c00B : B) (c00R : ℝ),
      (∀ p ∈ ep3, Base97Eval.qValid p.1 = true ∧ Base97Eval.qValid p.2 = true ∧ 0 ≤ ratReal p.2) →
      Bmem c00B c00R →
      ∃ c00R' : ℝ,
        Bmem (addActiveEp3 yBound ep3 cTerms c00B).2 c00R' ∧
        ∀ y : ℝ, 0 ≤ y → evalRatQ yBound ≤ y →
          evalUniQ (addActiveEp3 yBound ep3 cTerms c00B).1 y + c00R' ≤
            evalUniQ cTerms y + c00R +
            (ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum
  | [], cTerms, c00B, c00R, _, hc00 =>
    ⟨c00R, hc00, fun _ _ _ => by simp [addActiveEp3]⟩
  | (t, w) :: rest, cTerms, c00B, c00R, hval, hc00 => by
    obtain ⟨ht_v, hw_v, hw_nn⟩ := hval (t, w) (List.mem_cons_self ..)
    have hvalR := fun p hp => hval p (List.mem_cons_of_mem _ hp)
    unfold addActiveEp3
    cases hle : ratQLe ⟨t.1, t.2⟩ yBound
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c00R', hc', hbound⟩ := addActiveEp3_sound yBound rest cTerms c00B c00R hvalR hc00
      refine ⟨c00R', hc', fun y hy0 hyB => (hbound y hy0 hyB).trans ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have hnn : 0 ≤ ratReal w * (max (|y| - ratReal t) 0) ^ 3 :=
        mul_nonneg hw_nn (pow_nonneg (le_max_right _ _) 3)
      linarith
    · simp only [↓reduceIte]
      have htLeB : ratReal t ≤ evalRatQ yBound := (ratQLe_sound hle).2.2
      have htQv : (rpToQ t).valid = true := ht_v
      have hwQv : (rpToQ w).valid = true := hw_v
      have hB1 : Bmem (B.sub c00B (B.mul (Base97Eval.qToB w) (B.powNat (Base97Eval.qToB t) 3)))
          (c00R - ratReal w * ratReal t ^ 3) :=
        Bmem_sub hc00 (Bmem_mul (Bmem_qToB w) (Bmem_powNat (Bmem_qToB t) 3))
      obtain ⟨c00R', hc', hbound⟩ := addActiveEp3_sound yBound rest _ _ _ hvalR hB1
      refine ⟨c00R', hc', fun y hy0 hyB => (hbound y hy0 hyB).trans ?_⟩
      simp only [List.map_cons, List.sum_cons, evalUniQ, abs_of_nonneg hy0,
        max_eq_left (show 0 ≤ y - ratReal t by linarith)]
      have ht2v := qPow_valid htQv 2
      have h1 : (qMulN (QInt.ofInt 3) (qMulN (rpToQ w) (qPow (rpToQ t) 2))).toReal =
          3 * (ratReal w * ratReal t ^ 2) := by
        rw [qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hwQv ht2v), QInt.ofInt_toReal,
            qMulN_toReal hwQv ht2v, qPow_toReal htQv 2, rpToQ_toReal, rpToQ_toReal]
        push_cast; ring
      have h2 : (qMulN (QInt.ofInt (-3)) (qMulN (rpToQ w) (rpToQ t))).toReal =
          -3 * (ratReal w * ratReal t) := by
        rw [qMulN_toReal (QInt.ofInt_valid _) (qMulN_valid hwQv htQv), QInt.ofInt_toReal,
            qMulN_toReal hwQv htQv, rpToQ_toReal, rpToQ_toReal]
        push_cast; ring
      have h3 : (rpToQ w).toReal = ratReal w := rpToQ_toReal w
      rw [h1, h2, h3]
      linarith [show 3 * (ratReal w * ratReal t ^ 2) * y ^ 1 + (-3 * (ratReal w * ratReal t) * y ^ 2 +
          (ratReal w * y ^ 3 + evalUniQ cTerms y)) + (c00R - ratReal w * ratReal t ^ 3) =
          evalUniQ cTerms y + c00R + ratReal w * (y - ratReal t) ^ 3 by ring]

private lemma sumErfNetQ_sound :
    ∀ (es : List ErfLinUse) (acc : QInt),
      acc.valid = true →
      (∀ u ∈ es, Base97Eval.qValid u.wPos = true ∧ Base97Eval.qValid u.wNeg = true) →
      (sumErfNetQ es acc).valid = true ∧
      (sumErfNetQ es acc).toReal =
        acc.toReal + (es.map fun u => ratReal u.wPos - ratReal u.wNeg).sum
  | [], acc, hacc, _ => ⟨hacc, by simp [sumErfNetQ]⟩
  | u :: rest, acc, hacc, hval => by
    obtain ⟨hwp, hwn⟩ := hval u (List.mem_cons_self ..)
    have hwp' : (rpToQ u.wPos).valid = true := hwp
    have hwn' : (rpToQ u.wNeg).valid = true := hwn
    have hsubV : (qSubN (rpToQ u.wPos) (rpToQ u.wNeg)).valid = true := qSubN_valid hwp' hwn'
    have hstepV : (DualPolyAcc.addQSkipZero acc (qSubN (rpToQ u.wPos) (rpToQ u.wNeg))).valid = true :=
      addQSkipZero_valid hacc hsubV
    obtain ⟨hv, hr⟩ := sumErfNetQ_sound rest _ hstepV (fun x hx => hval x (List.mem_cons_of_mem _ hx))
    refine ⟨hv, ?_⟩
    unfold sumErfNetQ
    rw [hr, addQSkipZero_toReal hacc hsubV, qSubN_toReal hwp' hwn', rpToQ_toReal, rpToQ_toReal,
        List.map_cons, List.sum_cons]
    ring

/-! ## 5. Panel & Tail Bridge Soundness (`checkSmoothPanel_sound`, `checkSmoothTail_sound`) -/

private lemma evalUniQ_eq_sum_range (maxDeg : ℕ) :
    ∀ (L : List (ℕ × QInt)), L.all (uniKeyOk maxDeg) = true → ∀ y : ℝ,
      evalUniQ L y = ∑ k ∈ Finset.range maxDeg, (sumUniQ (k + 1) L QInt.zero).toReal * y ^ (k + 1) := by
  intro L hall y
  have hsum : ∀ k, (sumUniQ (k + 1) L QInt.zero).toReal =
      (L.map fun (j, q) => if j = k + 1 then q.toReal else 0).sum := by
    intro k
    have hgo : ∀ (xs : List (ℕ × QInt)) (acc : QInt), acc.valid = true → xs.all (uniKeyOk maxDeg) = true →
        (sumUniQ (k + 1) xs acc).valid = true ∧
        (sumUniQ (k + 1) xs acc).toReal = acc.toReal + (xs.map fun (j, q) => if j = k + 1 then q.toReal else 0).sum := by
      intro xs; induction xs with
      | nil => intro acc ha _; exact ⟨ha, by simp [sumUniQ]⟩
      | cons p rs ih =>
        rcases p with ⟨j, q⟩
        intro acc ha hxs
        simp only [List.all_cons, Bool.and_eq_true] at hxs
        have hqv : q.valid = true := by
          unfold uniKeyOk at hxs
          exact ((YuQ9.Cert.band_eq_true _ _).mp ((YuQ9.Cert.band_eq_true _ _).mp hxs.1).2).2
        unfold sumUniQ
        cases hbeq : Nat.beq j (k + 1)
        · rw [hbsel_false_s]
          obtain ⟨hv, hr⟩ := ih acc ha hxs.2
          have hne : j ≠ k + 1 := fun h => by subst h; rw [Nat.beq_refl] at hbeq; cases hbeq
          exact ⟨hv, by rw [hr, List.map_cons, List.sum_cons]; dsimp only; rw [if_neg hne]; ring⟩
        · rw [hbsel_true_s]
          obtain ⟨hv, hr⟩ := ih _ (addQSkipZero_valid ha hqv) hxs.2
          exact ⟨hv, by
            rw [hr, addQSkipZero_toReal ha hqv, List.map_cons, List.sum_cons]
            dsimp only
            rw [if_pos (Nat.eq_of_beq_eq_true hbeq)]; ring⟩
    simpa using (hgo L QInt.zero QInt.zero_valid hall).2
  simp_rw [hsum]; clear hsum
  induction L with
  | nil => simp [evalUniQ]
  | cons p rest ih =>
    rcases p with ⟨j, q⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hjk : 1 ≤ j ∧ j ≤ maxDeg := by
      unfold uniKeyOk at hall
      exact ⟨Nat.ble_eq.mp ((YuQ9.Cert.band_eq_true _ _).mp hall.1).1,
             Nat.ble_eq.mp ((YuQ9.Cert.band_eq_true _ _).mp ((YuQ9.Cert.band_eq_true _ _).mp hall.1).2).1⟩
    change q.toReal * y ^ j + evalUniQ rest y = _
    rw [ih hall.2]
    simp only [List.map_cons, List.sum_cons]
    have hterm : q.toReal * y ^ j =
        ∑ k ∈ Finset.range maxDeg, (if j = k + 1 then q.toReal else 0) * y ^ (k + 1) := by
      rw [Finset.sum_eq_single (j - 1)]
      · have hj1 : j - 1 + 1 = j := by omega
        rw [hj1, if_pos rfl]
      · intro k _ hk
        have hne : j ≠ k + 1 := by omega
        rw [if_neg hne, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hterm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring

private lemma evalYTerms_eq_sum_range (maxDeg : ℕ) :
    ∀ (L : List (ℕ × ℤ)), L.all (specUniKeyOk 0 maxDeg) = true → ∀ y : ℝ,
      evalYTerms L y = ∑ k ∈ Finset.range (maxDeg + 1), ((sumUniSpec k L 0 : ℤ) : ℝ) * y ^ k := by
  intro L hall y
  have hsum : ∀ k, ((sumUniSpec k L 0 : ℤ) : ℝ) =
      (L.map fun (j, c) => if j = k then (c : ℝ) else 0).sum := by
    intro k
    have hgo : ∀ (xs : List (ℕ × ℤ)) (acc : ℤ),
        ((sumUniSpec k xs acc : ℤ) : ℝ) = (acc : ℝ) + (xs.map fun (j, c) => if j = k then (c : ℝ) else 0).sum := by
      intro xs; induction xs with
      | nil => intro acc; simp [sumUniSpec]
      | cons p rs ih =>
        rcases p with ⟨j, c⟩
        intro acc; unfold sumUniSpec
        cases hbeq : Nat.beq j k
        · rw [hbsel_false_s, ih]
          have hne : j ≠ k := fun h => by subst h; rw [Nat.beq_refl] at hbeq; cases hbeq
          simp [if_neg hne]
        · rw [hbsel_true_s, ih, List.map_cons, List.sum_cons]
          dsimp only; rw [if_pos (Nat.eq_of_beq_eq_true hbeq)]
          change ((acc + c : ℤ) : ℝ) + _ = _; push_cast; ring
    simpa using hgo L 0
  simp_rw [hsum]; clear hsum
  induction L with
  | nil => simp [evalYTerms]
  | cons p rest ih =>
    rcases p with ⟨j, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hjk : j ≤ maxDeg := by
      unfold specUniKeyOk at hall
      exact Nat.ble_eq.mp ((YuQ9.Cert.band_eq_true _ _).mp hall.1).2
    change (c : ℝ) * y ^ j + evalYTerms rest y = _
    rw [ih hall.2]
    simp only [List.map_cons, List.sum_cons]
    have hterm : (c : ℝ) * y ^ j =
        ∑ k ∈ Finset.range (maxDeg + 1), (if j = k then (c : ℝ) else 0) * y ^ k := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro k _ hk; rw [if_neg hk.symm, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hterm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring

private lemma qEqIntDiv_sound_sm {q : QInt} {specNum : ℤ} {denP : ℕ}
    (h : qEqIntDiv q specNum denP = true) :
    q.toReal = (specNum : ℝ) / (denP : ℝ) := by
  unfold qEqIntDiv at h
  obtain ⟨hqv, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hdp, heq⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
  have hdp_pos : 0 < denP := Nat.blt_eq.mp hdp
  have hZ : q.n * Int.ofNat denP = specNum * Int.ofNat q.d := (YuQ9.Cert.intBeq_iff _ _).mp heq
  have hR : (q.n : ℝ) * (denP : ℝ) = (specNum : ℝ) * (q.d : ℝ) := by exact_mod_cast hZ
  exact (div_eq_div_iff (QInt.d_pos hqv).ne' (by exact_mod_cast hdp_pos.ne')).mpr hR

/-- **Soundness of `checkSmoothPanel`** on `T₀ × [ya, yb]`: produces `Δ_p` with `Bmem diffPanel Δ_p`
such that `evalFull pspec a b y ≤ P_base a b y + ep3 + lorenz + expY + erfLin + Δ_p`! -/
lemma checkSmoothPanel_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {acc4 : DualPolyAcc} {Pbase : ℝ → ℝ → ℝ → ℝ} (hacc : acc4.Sound Pbase)
    {ep3 : List (RatPair × RatPair)}
    (hep3_v : ∀ p ∈ ep3, Base97Eval.qValid p.1 = true ∧ Base97Eval.qValid p.2 = true ∧ 0 ≤ ratReal p.2)
    {expY : List ExpYUse} {erfLin : List ErfLinUse}
    {lorenz : List LorenzCutUse}
    (hlor_v : ∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true)
    (st : SrcState) {ya yb : RatQ} {pspec : Poly3DSpec}
    (hok : (checkSmoothPanel bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz) st ya yb pspec).1 = true) :
    ∃ Δp : ℝ,
      Bmem (checkSmoothPanel bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz) st ya yb pspec).2 Δp ∧
      ∀ a b y : ℝ, |a| ≤ 1 → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
        evalFull pspec a b y ≤
          Pbase a b y +
          (ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
          (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum +
          evalExpYListReal expY y +
          evalErfLinListReal bp erfLin st.cReal a y + Δp := by
  unfold checkSmoothPanel at hok ⊢
  set cPair := addActiveEp3 ya ep3 acc4.cTerms acc4.c00B
  dsimp only at hok ⊢
  cases hpoly : LeafPolyBridge.band (Nat.blt 0 pspec.denP)
    (LeafPolyBridge.band (Nat.blt 0 ya.den)
    (LeafPolyBridge.band (Nat.blt 0 yb.den)
    (LeafPolyBridge.band (YuQ9.Cert.intBle 0 ya.num)
    (LeafPolyBridge.band (ratQLe ya yb)
    (LeafPolyBridge.band (checkBiMatch acc4.fTerms pspec.fTerms pspec.denP)
    (LeafPolyBridge.band (checkUniMatch 1 4 acc4.bTerms pspec.bTerms pspec.denP)
    (LeafPolyBridge.band (checkRhcMatch acc4 pspec.rhcs)
    (LeafPolyBridge.band (checkHingeList (expandLorenzHinges (rpToQ bp.r0) lorenz) pspec.hinges)
    (LeafPolyBridge.band pspec.ep3s.isEmpty
    (LeafPolyBridge.band (acc4.aTerms.all (uniKeyOk 5))
    (LeafPolyBridge.band (pspec.aTerms.all (specUniKeyOk 0 5))
    (LeafPolyBridge.band (cPair.1.all (uniKeyOk 12))
    (LeafPolyBridge.band (pspec.cTerms.all (specUniKeyOk 0 12))
    (LeafPolyBridge.band (qEqIntDiv (sumUniQ 10 cPair.1 QInt.zero) (sumUniSpec 10 pspec.cTerms 0) pspec.denP)
    (LeafPolyBridge.band (qEqIntDiv (sumUniQ 11 cPair.1 QInt.zero) (sumUniSpec 11 pspec.cTerms 0) pspec.denP)
          (qEqIntDiv (sumUniQ 12 cPair.1 QInt.zero) (sumUniSpec 12 pspec.cTerms 0) pspec.denP))))))))))))))))
  · rw [hpoly, LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hok; cases hok
  · rw [hpoly] at hok; rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hok ⊢
    obtain ⟨hdenP_b, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hpoly
    obtain ⟨hya_d, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
    obtain ⟨hyb_d, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
    obtain ⟨hya_nn, h4⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
    obtain ⟨hyab_b, h5⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
    obtain ⟨hBi, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
    obtain ⟨hB_match, h7⟩ := (YuQ9.Cert.band_eq_true _ _).mp h6
    obtain ⟨hRhc, h8⟩ := (YuQ9.Cert.band_eq_true _ _).mp h7
    obtain ⟨hHinge, h9⟩ := (YuQ9.Cert.band_eq_true _ _).mp h8
    obtain ⟨hEp3nil, h10⟩ := (YuQ9.Cert.band_eq_true _ _).mp h9
    obtain ⟨hA_acc_k, h11⟩ := (YuQ9.Cert.band_eq_true _ _).mp h10
    obtain ⟨hA_sp_k, h12⟩ := (YuQ9.Cert.band_eq_true _ _).mp h11
    obtain ⟨hC_acc_k, h13⟩ := (YuQ9.Cert.band_eq_true _ _).mp h12
    obtain ⟨hC_sp_k, h14⟩ := (YuQ9.Cert.band_eq_true _ _).mp h13
    obtain ⟨hC10, h15⟩ := (YuQ9.Cert.band_eq_true _ _).mp h14
    obtain ⟨hC11, hC12⟩ := (YuQ9.Cert.band_eq_true _ _).mp h15
    have hdenP : 0 < pspec.denP := Nat.blt_eq.mp hdenP_b
    have hdenP_ne : (pspec.denP : ℝ) ≠ 0 := by exact_mod_cast hdenP.ne'
    have hya0 : 0 ≤ evalRatQ ya :=
      div_nonneg (by exact_mod_cast (YuQ9.Cert.intBle_iff _ _).mp hya_nn)
        (by exact_mod_cast (Nat.blt_eq.mp hya_d).le)
    have hyab : evalRatQ ya ≤ evalRatQ yb := (ratQLe_sound hyab_b).2.2
    obtain ⟨hu_v, _, _, hv_v, c0, hc0B, hPbase_eq⟩ := hacc
    obtain ⟨c00Ep3R, hc00Ep3B, hEp3_le⟩ := addActiveEp3_sound ya ep3 acc4.cTerms acc4.c00B c0 hep3_v hc0B
    have hEp3_zero : ∀ y, evalEp3s pspec.ep3s y = 0 := by
      cases h : pspec.ep3s with
      | nil => intro _; simp [evalEp3s]
      | cons _ _ => rw [h] at hEp3nil; cases hEp3nil
    -- Bind all intermediate Ball96 values explicitly (zero unfolding / zero metavariables)
    set yaR := evalRatQ ya; set ybR := evalRatQ yb
    set ymR := (yaR + ybR) / 2; set hR := (ybR - yaR) / 2
    set specA : ℕ → B := fun k => B.ofRat (sumUniSpec k pspec.aTerms 0) pspec.denP
    set accA  : ℕ → B := fun k => qIntToB (sumUniQ k acc4.aTerms QInt.zero)
    set pa : Vec6 := ⟨specA 0, B.sub (specA 1) (accA 1), B.sub (specA 2) (accA 2),
      B.sub (specA 3) (accA 3), B.sub (specA 4) (accA 4), B.sub (specA 5) (accA 5)⟩
    set specC : ℕ → B := fun k => B.ofRat (sumUniSpec k pspec.cTerms 0) pspec.denP
    set accC  : ℕ → B := fun k => qIntToB (sumUniQ k cPair.1 QInt.zero)
    set pc : Vec10 := ⟨B.zero, B.sub (specC 1) (accC 1), B.sub (specC 2) (accC 2),
      B.sub (specC 3) (accC 3), B.sub (specC 4) (accC 4), B.sub (specC 5) (accC 5),
      B.sub (specC 6) (accC 6), B.sub (specC 7) (accC 7), B.sub (specC 8) (accC 8),
      B.sub (specC 9) (accC 9)⟩
    set yaB := B.ofRat ya.num ya.den
    set ybB := B.ofRat yb.num yb.den
    set ymB := B.scalePow2 (B.add yaB ybB) (-1)
    set hB  := B.scalePow2 (B.sub ybB yaB) (-1)
    set ivB := B.hull yaB ybB
    set alpha := shiftPoly6 pa ymB
    set gamma := shiftPoly10 pc ymB
    set h2 := B.sq hB
    set h3 := B.mul h2 hB
    set h4 := B.sq h2
    set h5 := B.mul h4 hB
    set h6 := B.mul h4 h2
    set h7 := B.mul h6 hB
    set h8 := B.sq h4
    set h9 := B.mul h8 hB
    set h10 := B.mul h8 h2
    set h6Fac  := B.mul h6  (B.ofRat 1 720)
    set h10Fac := B.mul h10 (B.ofRat 1 3628800)
    set tExp := foldExpYTaylor ymB ivB h10Fac expY (Vec10.zero, B.zero)
    set tErf := foldErfLinTaylor bp st ymB ivB h6Fac h10Fac erfLin (tExp.1, Vec6.zero, tExp.2, B.zero)
    have hyaB_mem : Bmem yaB yaR := Bmem_ofRat ya.num ya.den
    have hybB_mem : Bmem ybB ybR := Bmem_ofRat yb.num yb.den
    have hymB_mem : Bmem ymB ymR :=
      Bmem_rw' (Bmem_scalePow2 (Bmem_add hyaB_mem hybB_mem) (-1)) (by norm_num [ymR]; ring)
    have hhB_mem : Bmem hB hR :=
      Bmem_rw' (Bmem_scalePow2 (Bmem_sub hybB_mem hyaB_mem) (-1)) (by norm_num [hR]; ring)
    have hivB_mem : ∀ z, yaR ≤ z → z ≤ ybR → Bmem ivB z :=
      fun z hz1 hz2 => Bmem_hull hyaB_mem hybB_mem ⟨by rw [min_eq_left hyab]; exact hz1, by rw [max_eq_right hyab]; exact hz2⟩
    have hh2M : Bmem h2 (hR ^ 2) := Bmem_sq hhB_mem
    have hh3M : Bmem h3 (hR ^ 3) := Bmem_rw' (Bmem_mul hh2M hhB_mem) (by ring)
    have hh4M : Bmem h4 (hR ^ 4) := Bmem_rw' (Bmem_sq hh2M) (by ring)
    have hh5M : Bmem h5 (hR ^ 5) := Bmem_rw' (Bmem_mul hh4M hhB_mem) (by ring)
    have hh6M : Bmem h6 (hR ^ 6) := Bmem_rw' (Bmem_mul hh4M hh2M) (by ring)
    have hh7M : Bmem h7 (hR ^ 7) := Bmem_rw' (Bmem_mul hh6M hhB_mem) (by ring)
    have hh8M : Bmem h8 (hR ^ 8) := Bmem_rw' (Bmem_sq hh4M) (by ring)
    have hh9M : Bmem h9 (hR ^ 9) := Bmem_rw' (Bmem_mul hh8M hhB_mem) (by ring)
    have hh10M : Bmem h10 (hR ^ 10) := Bmem_rw' (Bmem_mul hh8M hh2M) (by ring)
    have hh6FacM : Bmem h6Fac (hR ^ 6 / (Nat.factorial 6 : ℝ)) :=
      Bmem_rw' (Bmem_mul hh6M (Bmem_invFact 720)) (by norm_num [Nat.factorial]; ring)
    have hh10FacM : Bmem h10Fac (hR ^ 10 / (Nat.factorial 10 : ℝ)) :=
      Bmem_rw' (Bmem_mul hh10M (Bmem_invFact 3628800)) (by norm_num [Nat.factorial]; ring)
    -- Construct real Vec6R / Vec10R for pa and pc
    let sA : ℕ → ℝ := fun k => ((sumUniSpec k pspec.aTerms 0 : ℤ) : ℝ) / (pspec.denP : ℝ)
    let aA : ℕ → ℝ := fun k => (sumUniQ k acc4.aTerms QInt.zero).toReal
    let paR : Vec6R := ⟨sA 0, sA 1 - aA 1, sA 2 - aA 2, sA 3 - aA 3, sA 4 - aA 4, sA 5 - aA 5⟩
    have hpaM : Vec6Mem pa paR :=
      ⟨Bmem_ofRat _ _, Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _),
       Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _), Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _),
       Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _), Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _)⟩
    let sC : ℕ → ℝ := fun k => ((sumUniSpec k pspec.cTerms 0 : ℤ) : ℝ) / (pspec.denP : ℝ)
    let aC : ℕ → ℝ := fun k => (sumUniQ k cPair.1 QInt.zero).toReal
    let pcR : Vec10R := ⟨0, sC 1 - aC 1, sC 2 - aC 2, sC 3 - aC 3, sC 4 - aC 4,
      sC 5 - aC 5, sC 6 - aC 6, sC 7 - aC 7, sC 8 - aC 8, sC 9 - aC 9⟩
    have hpcM : Vec10Mem pc pcR :=
      ⟨Bmem_zero, Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _),
       Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _), Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _),
       Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _), Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _),
       Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _), Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _),
       Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _), Bmem_sub (Bmem_ofRat _ _) (Bmem_qIntToB _)⟩
    obtain ⟨alphaR, halphaM, halpha_eq⟩ := shiftPoly6_sound hpaM hymB_mem
    obtain ⟨gammaR, hgammaM, hgamma_eq⟩ := shiftPoly10_sound hpcM hymB_mem
    -- Unpack .ok flags from diffPanel.ok = true
    have hok_left := ((sub_ok_iff_s _ _).mp hok).1
    have hok_errTot := ((Base97Sound.add_ok_iff _ _).mp hok_left).2
    have hok_Crem := ((Base97Sound.add_ok_iff _ _).mp hok_errTot).1
    have hok_Arem := ((Base97Sound.add_ok_iff _ _).mp hok_errTot).2
    have hok_errC := ((Base97Sound.add_ok_iff _ _).mp hok_Crem).1
    have hok_rem1d : tErf.2.2.1.ok = true := ((Base97Sound.add_ok_iff _ _).mp hok_Crem).2
    have hok_errA := ((Base97Sound.add_ok_iff _ _).mp hok_Arem).1
    have hok_rema : tErf.2.2.2.ok = true := ((Base97Sound.add_ok_iff _ _).mp hok_Arem).2
    have hok_rem1d1 : tExp.2.ok = true :=
      (foldErfLinTaylor_ok_mono bp st ymB ivB h6Fac h10Fac erfLin tExp.1 Vec6.zero tExp.2 B.zero hok_rem1d hok_rema).1
    obtain ⟨c1d1R, rem1d1R, hc1d1M, hrem1d1M, hbd1⟩ :=
      foldExpYTaylor_sound hyab hymB_mem hivB_mem hh10FacM expY Vec10.zero Vec10R.zero B.zero 0 (fun _ => 0)
        Vec10Mem_zero Bmem_zero (fun _ _ _ => by simp [Vec10R.eval, Vec10R.zero]) hok_rem1d1
    obtain ⟨c1dR, caR, rem1dR, remaR, hc1dM, hcaM, hrem1dM, hremaM, hSmoothGe⟩ :=
      foldErfLinTaylor_sound hbp st hyab hymB_mem hivB_mem hh6FacM hh10FacM erfLin
        tExp.1 c1d1R Vec6.zero Vec6R.zero tExp.2 rem1d1R B.zero 0 (fun y => evalExpYListReal expY y) (fun _ => 0)
        hc1d1M Vec6Mem_zero hrem1d1M Bmem_zero (fun y h1 h2 => by simpa using hbd1 y h1 h2)
        (fun _ _ _ => by simp [Vec6R.eval, Vec6R.zero]) hok_rem1d hok_rema
    -- Extract all 9 errC and 6 errA .ok flags cleanly
    have hc_ok_1 : (B.sub tErf.1.v1 gamma.v1).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hok_errC).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrC2 := ((Base97Sound.add_ok_iff _ _).mp hok_errC).2
    have hc_ok_2 : (B.sub tErf.1.v2 gamma.v2).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC2).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrC3 := ((Base97Sound.add_ok_iff _ _).mp hrC2).2
    have hc_ok_3 : (B.sub tErf.1.v3 gamma.v3).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC3).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrC4 := ((Base97Sound.add_ok_iff _ _).mp hrC3).2
    have hc_ok_4 : (B.sub tErf.1.v4 gamma.v4).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC4).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrC5 := ((Base97Sound.add_ok_iff _ _).mp hrC4).2
    have hc_ok_5 : (B.sub tErf.1.v5 gamma.v5).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC5).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrC6 := ((Base97Sound.add_ok_iff _ _).mp hrC5).2
    have hc_ok_6 : (B.sub tErf.1.v6 gamma.v6).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC6).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrC7 := ((Base97Sound.add_ok_iff _ _).mp hrC6).2
    have hc_ok_7 : (B.sub tErf.1.v7 gamma.v7).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC7).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrC8 := ((Base97Sound.add_ok_iff _ _).mp hrC7).2
    have hc_ok_8 : (B.sub tErf.1.v8 gamma.v8).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC8).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hc_ok_9 : (B.sub tErf.1.v9 gamma.v9).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrC8).2).1
      rwa [Base97Sound.absMax_ok] at h
    have ha_ok_0 : (B.sub tErf.2.1.v0 alpha.v0).ok = true := by
      have h := ((Base97Sound.add_ok_iff _ _).mp hok_errA).1
      rwa [Base97Sound.absMax_ok] at h
    have hrA1 := ((Base97Sound.add_ok_iff _ _).mp hok_errA).2
    have ha_ok_1 : (B.sub tErf.2.1.v1 alpha.v1).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrA1).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrA2 := ((Base97Sound.add_ok_iff _ _).mp hrA1).2
    have ha_ok_2 : (B.sub tErf.2.1.v2 alpha.v2).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrA2).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrA3 := ((Base97Sound.add_ok_iff _ _).mp hrA2).2
    have ha_ok_3 : (B.sub tErf.2.1.v3 alpha.v3).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrA3).1).1
      rwa [Base97Sound.absMax_ok] at h
    have hrA4 := ((Base97Sound.add_ok_iff _ _).mp hrA3).2
    have ha_ok_4 : (B.sub tErf.2.1.v4 alpha.v4).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrA4).1).1
      rwa [Base97Sound.absMax_ok] at h
    have ha_ok_5 : (B.sub tErf.2.1.v5 alpha.v5).ok = true := by
      have h := ((Base97Sound.mul_ok_iff _ _).mp ((Base97Sound.add_ok_iff _ _).mp hrA4).2).1
      rwa [Base97Sound.absMax_ok] at h
    -- Construct exact real enclosure of errC, errA, c0Diff, diffPanel
    set cNum : ℤ := Int.add (sumBiSpec 0 0 pspec.fTerms 0) (sumUniSpec 0 pspec.cTerms 0)
    have hspecC_mem : Bmem (specConstB pspec) ((cNum : ℝ) / (pspec.denP : ℝ)) := by
      unfold specConstB; rw [hdenP_b, hbsel_true_s]; exact Bmem_ofRat cNum pspec.denP
    have hc0DiffM := Bmem_sub hspecC_mem hc00Ep3B
    have herrCM :=
      Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v1 gamma.v1)) hhB_mem)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v2 gamma.v2)) hh2M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v3 gamma.v3)) hh3M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v4 gamma.v4)) hh4M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v5 gamma.v5)) hh5M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v6 gamma.v6)) hh6M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v7 gamma.v7)) hh7M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v8 gamma.v8)) hh8M)
                (Bmem_mul (Bmem_absMax_self (B.sub tErf.1.v9 gamma.v9)) hh9M))))))))
    have herrAM :=
      Bmem_add (Bmem_absMax_self (B.sub tErf.2.1.v0 alpha.v0))
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.2.1.v1 alpha.v1)) hhB_mem)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.2.1.v2 alpha.v2)) hh2M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.2.1.v3 alpha.v3)) hh3M)
      (Bmem_add (Bmem_mul (Bmem_absMax_self (B.sub tErf.2.1.v4 alpha.v4)) hh4M)
                (Bmem_mul (Bmem_absMax_self (B.sub tErf.2.1.v5 alpha.v5)) hh5M)))))
    have hdiffM := Bmem_sub (Bmem_add hc0DiffM (Bmem_add (Bmem_add herrCM hrem1dM) (Bmem_add herrAM hremaM)))
      (Bmem_sub hc1dM.1 hgammaM.1)
    refine ⟨_, hdiffM, fun a b y ha1 hy1 hy2 => ?_⟩
    have hy0 : 0 ≤ y := hya0.trans hy1
    have hu_le : |y - ymR| ≤ hR := by rw [abs_le]; constructor <;> dsimp [ymR, hR] <;> linarith
    have habs_term : ∀ (x u M B : ℝ), |x| ≤ M → |u| ≤ B → -(M * B) ≤ x * u := fun x u M B h1 h2 =>
      (abs_le.mp (by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1))).1
    have hpow_u : ∀ k : ℕ, |(y - ymR) ^ k| ≤ hR ^ k := fun k => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le k
    -- Bound (c1dR.eval u - gammaR.eval u) and a * (caR.eval u - alphaR.eval u)
    have hC1 := habs_term (c1dR.v1 - gammaR.v1) (y - ymR) _ hR
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.1 hgammaM.2.1) hc_ok_1) hu_le
    have hC2 := habs_term (c1dR.v2 - gammaR.v2) ((y - ymR) ^ 2) _ (hR ^ 2)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.1 hgammaM.2.2.1) hc_ok_2) (hpow_u 2)
    have hC3 := habs_term (c1dR.v3 - gammaR.v3) ((y - ymR) ^ 3) _ (hR ^ 3)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.2.1 hgammaM.2.2.2.1) hc_ok_3) (hpow_u 3)
    have hC4 := habs_term (c1dR.v4 - gammaR.v4) ((y - ymR) ^ 4) _ (hR ^ 4)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.2.2.1 hgammaM.2.2.2.2.1) hc_ok_4) (hpow_u 4)
    have hC5 := habs_term (c1dR.v5 - gammaR.v5) ((y - ymR) ^ 5) _ (hR ^ 5)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.2.2.2.1 hgammaM.2.2.2.2.2.1) hc_ok_5) (hpow_u 5)
    have hC6 := habs_term (c1dR.v6 - gammaR.v6) ((y - ymR) ^ 6) _ (hR ^ 6)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.2.2.2.2.1 hgammaM.2.2.2.2.2.2.1) hc_ok_6) (hpow_u 6)
    have hC7 := habs_term (c1dR.v7 - gammaR.v7) ((y - ymR) ^ 7) _ (hR ^ 7)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.2.2.2.2.2.1 hgammaM.2.2.2.2.2.2.2.1) hc_ok_7) (hpow_u 7)
    have hC8 := habs_term (c1dR.v8 - gammaR.v8) ((y - ymR) ^ 8) _ (hR ^ 8)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.2.2.2.2.2.2.1 hgammaM.2.2.2.2.2.2.2.2.1) hc_ok_8) (hpow_u 8)
    have hC9 := habs_term (c1dR.v9 - gammaR.v9) ((y - ymR) ^ 9) _ (hR ^ 9)
      (abs_le_absMax_mid (Bmem_sub hc1dM.2.2.2.2.2.2.2.2.2 hgammaM.2.2.2.2.2.2.2.2.2) hc_ok_9) (hpow_u 9)
    have ha_mul_bd : ∀ (x u M B : ℝ), |x| ≤ M → |u| ≤ B → -(M * B) ≤ a * (x * u) := fun x u M B h1 h2 => by
      have hmul : |a * (x * u)| ≤ M * B := by
        rw [abs_mul, abs_mul]
        calc |a| * (|x| * |u|) ≤ 1 * (M * B) :=
              mul_le_mul ha1 (mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
          _ = M * B := one_mul _
      exact (abs_le.mp hmul).1
    have hA0 : -((B.sub tErf.2.1.v0 alpha.v0).absMax.mid) ≤ a * (caR.v0 - alphaR.v0) := by
      have h := ha_mul_bd (caR.v0 - alphaR.v0) 1 _ 1 (abs_le_absMax_mid (Bmem_sub hcaM.1 halphaM.1) ha_ok_0) (by norm_num)
      simpa using h
    have hA1 := ha_mul_bd (caR.v1 - alphaR.v1) (y - ymR) _ hR
      (abs_le_absMax_mid (Bmem_sub hcaM.2.1 halphaM.2.1) ha_ok_1) hu_le
    have hA2 := ha_mul_bd (caR.v2 - alphaR.v2) ((y - ymR) ^ 2) _ (hR ^ 2)
      (abs_le_absMax_mid (Bmem_sub hcaM.2.2.1 halphaM.2.2.1) ha_ok_2) (hpow_u 2)
    have hA3 := ha_mul_bd (caR.v3 - alphaR.v3) ((y - ymR) ^ 3) _ (hR ^ 3)
      (abs_le_absMax_mid (Bmem_sub hcaM.2.2.2.1 halphaM.2.2.2.1) ha_ok_3) (hpow_u 3)
    have hA4 := ha_mul_bd (caR.v4 - alphaR.v4) ((y - ymR) ^ 4) _ (hR ^ 4)
      (abs_le_absMax_mid (Bmem_sub hcaM.2.2.2.2.1 halphaM.2.2.2.2.1) ha_ok_4) (hpow_u 4)
    have hA5 := ha_mul_bd (caR.v5 - alphaR.v5) ((y - ymR) ^ 5) _ (hR ^ 5)
      (abs_le_absMax_mid (Bmem_sub hcaM.2.2.2.2.2 halphaM.2.2.2.2.2) ha_ok_5) (hpow_u 5)
    -- Express evalFull pspec in terms of acc4, cPair, paR, pcR
    have hBi_eq := (checkBiMatch_sound hBi a b).2
    have hB_eq : evalUniQ acc4.bTerms y = evalYTerms pspec.bTerms y / (pspec.denP : ℝ) := by
      have h := (checkUniMatch_sound hB_match y).2
      simpa using h
    have hRhc_eq := checkRhcMatch_sound hu_v hv_v hRhc a b
    have hr0v := (boxParams_qValid hbp).2.2.1
    have hHinge_eq := expandLorenzHinges_sound hr0v hlor_v hHinge a b
    rw [rpToQ_toReal] at hHinge_eq
    have hA_diff : evalYTerms pspec.aTerms y / (pspec.denP : ℝ) - evalUniQ acc4.aTerms y = paR.eval y := by
      rw [evalYTerms_eq_sum_range 5 pspec.aTerms hA_sp_k y, evalUniQ_eq_sum_range 5 acc4.aTerms hA_acc_k y]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Vec6R.eval, paR, sA, aA]
      field_simp [hdenP_ne]; ring
    have hC_diff : (evalYTerms pspec.cTerms y - ((sumUniSpec 0 pspec.cTerms 0 : ℤ) : ℝ)) / (pspec.denP : ℝ) -
        evalUniQ cPair.1 y = pcR.eval y := by
      rw [evalYTerms_eq_sum_range 12 pspec.cTerms hC_sp_k y, evalUniQ_eq_sum_range 12 cPair.1 hC_acc_k y]
      have h10e := qEqIntDiv_sound_sm hC10
      have h11e := qEqIntDiv_sound_sm hC11
      have h12e := qEqIntDiv_sound_sm hC12
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Vec10R.eval, pcR, sC, aC] at h10e h11e h12e ⊢
      rw [h10e, h11e, h12e]
      field_simp [hdenP_ne]; ring
    have hcNum_eq : (cNum : ℝ) = ((sumBiSpec 0 0 pspec.fTerms 0 : ℤ) : ℝ) +
        ((sumUniSpec 0 pspec.cTerms 0 : ℤ) : ℝ) := by
      dsimp only [cNum]; change ((_ + _ : ℤ) : ℝ) = _; push_cast; ring
    have hpoly_eq : (evalFTerms pspec.fTerms a b + a * evalYTerms pspec.aTerms y +
        b * evalYTerms pspec.bTerms y + evalYTerms pspec.cTerms y) / (pspec.denP : ℝ) =
        evalBiQ acc4.fTerms a b + a * (evalUniQ acc4.aTerms y + paR.eval y) +
        b * evalUniQ acc4.bTerms y + (evalUniQ cPair.1 y + pcR.eval y) +
        (cNum : ℝ) / (pspec.denP : ℝ) := by
      rw [← hA_diff, ← hC_diff, hBi_eq, hB_eq, hcNum_eq]
      field_simp [hdenP_ne]; ring
    have hbase := hPbase_eq a b y
    unfold evalNonConst at hbase
    have hsm := hSmoothGe a y ha1 hy1 hy2
    rw [show (yaR + ybR) / 2 = ymR from rfl] at hsm
    have hep := hEp3_le y hy0 hy1
    have hpa_sh := halpha_eq y
    have hpc_sh := hgamma_eq y
    have hdiff_c := vec10R_sub_eval c1dR gammaR (y - ymR)
    have hdiff_a := vec6R_mul_sub_eval a caR alphaR (y - ymR)
    have hdist_a : a * (evalUniQ acc4.aTerms y + alphaR.eval (y - ymR)) =
        a * evalUniQ acc4.aTerms y + a * alphaR.eval (y - ymR) := by ring
    have hdist_a2 : a * (caR.eval (y - ymR) - alphaR.eval (y - ymR)) =
        a * caR.eval (y - ymR) - a * alphaR.eval (y - ymR) := by ring
    unfold evalFull
    rw [hpoly_eq, hEp3_zero y, ← hHinge_eq, ← hRhc_eq, ← hpa_sh, ← hpc_sh, hdist_a]
    linarith

/-! ## 6. Smooth Tail Bridge Soundness (`checkSmoothTail_sound`) -/

private lemma foldExpYTailErr_sound {K : ℝ} (hK0 : 0 ≤ K) {kSqB : B} (hkSq : Bmem kSqB (K ^ 2)) :
    ∀ (es : List ExpYUse) (accB : B) (accR : ℝ),
      (∀ u ∈ es, 0 < ratReal u.g ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg) →
      Bmem accB accR →
      ∃ errR : ℝ,
        Bmem (foldExpYTailErr kSqB es accB) (accR + errR) ∧
        ∀ y : ℝ, K ≤ y → -errR ≤ evalExpYListReal es y
  | [], accB, accR, _, hacc =>
    ⟨0, by unfold foldExpYTailErr; rw [add_zero]; exact hacc, fun _ _ => by simp [evalExpYListReal]⟩
  | u :: rest, accB, accR, hval, hacc => by
    obtain ⟨hg, hwp, hwn⟩ := hval u (List.mem_cons_self ..)
    unfold foldExpYTailErr
    have hterm : ∃ tR : ℝ,
        Bmem (LeafPolyBridge.bsel (YuQ9.Cert.intBeq u.wNeg.1 0) B.zero
          (B.mul (Base97Eval.qToB u.wNeg) (B.exp (B.neg (B.mul (Base97Eval.qToB u.g) kSqB))))) tR ∧
        ∀ y : ℝ, K ≤ y → -tR ≤ (ratReal u.wPos - ratReal u.wNeg) * Real.exp (-(ratReal u.g * y ^ 2)) := by
      cases hz : YuQ9.Cert.intBeq u.wNeg.1 0
      · simp only [hbsel_false_s]
        refine ⟨ratReal u.wNeg * Real.exp (-(ratReal u.g * K ^ 2)),
          Bmem_mul (Bmem_qToB u.wNeg) (Bmem_exp (Bmem_neg (Bmem_mul (Bmem_qToB u.g) hkSq))),
          fun y hy => ?_⟩
        have hexp_le : Real.exp (-(ratReal u.g * y ^ 2)) ≤ Real.exp (-(ratReal u.g * K ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have hsq : K ^ 2 ≤ y ^ 2 := by nlinarith
          nlinarith
        have hpos_t : 0 ≤ ratReal u.wPos * Real.exp (-(ratReal u.g * y ^ 2)) :=
          mul_nonneg hwp (Real.exp_pos _).le
        have hneg_t : ratReal u.wNeg * Real.exp (-(ratReal u.g * y ^ 2)) ≤
            ratReal u.wNeg * Real.exp (-(ratReal u.g * K ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le hwn
        linarith
      · simp only [hbsel_true_s]
        have h0 : u.wNeg.1 = 0 := (YuQ9.Cert.intBeq_iff _ _).mp hz
        have hwn0 : ratReal u.wNeg = 0 := by unfold ratReal; rw [h0]; simp
        refine ⟨0, Bmem_zero, fun y _ => ?_⟩
        rw [hwn0, sub_zero]
        have : 0 ≤ ratReal u.wPos * Real.exp (-(ratReal u.g * y ^ 2)) :=
          mul_nonneg hwp (Real.exp_pos _).le
        linarith
    obtain ⟨tR, htB, htGe⟩ := hterm
    obtain ⟨eRest, hBRest, hGeRest⟩ :=
      foldExpYTailErr_sound hK0 hkSq rest _ _ (fun x hx => hval x (List.mem_cons_of_mem _ hx)) (Bmem_add hacc htB)
    exact ⟨tR + eRest, Bmem_rw' hBRest (by ring), fun y hy => by
      simp only [evalExpYListReal]; linarith [htGe y hy, hGeRest y hy]⟩

private lemma foldErfLinTailErr_cons_zero (bp : BoxParams) (kB : B)
    (u : ErfLinUse) (rest : List ErfLinUse) (accB : B) :
    foldErfLinTailErr bp .zero kB (u :: rest) accB =
      foldErfLinTailErr bp .zero kB rest
        (B.add accB (B.mul (B.add (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg))
          (B.erfc (B.mul (Base97Eval.qToB u.beta0) kB)))) := by
  conv_lhs => unfold foldErfLinTailErr; dsimp only

private lemma foldErfLinTailErr_cons_neg1 (bp : BoxParams) (kB : B)
    (u : ErfLinUse) (rest : List ErfLinUse) (accB : B) :
    foldErfLinTailErr bp .neg1 kB (u :: rest) accB =
      foldErfLinTailErr bp .neg1 kB rest
        (B.add accB (B.mul (B.add (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg))
          (B.add (B.erfc (B.mul (Base97Eval.qToB u.beta0) kB))
            (B.erfc (B.mul (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) kB))))) := by
  conv_lhs => unfold foldErfLinTailErr; dsimp only

private lemma foldErfLinTailErr_cons_pos1 (bp : BoxParams) (kB : B)
    (u : ErfLinUse) (rest : List ErfLinUse) (accB : B) :
    foldErfLinTailErr bp .pos1 kB (u :: rest) accB =
      foldErfLinTailErr bp .pos1 kB rest
        (B.add accB (B.mul (B.add (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg))
          (B.add (B.erfc (B.mul (Base97Eval.qToB u.beta0) kB))
            (B.erfc (B.mul (Base97Eval.betaStarBall (Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB) kB))))) := by
  conv_lhs => unfold foldErfLinTailErr; dsimp only

private lemma foldErfLinTailErr_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (st : SrcState) {K : ℝ} (_hK0 : 0 ≤ K) {kB : B} (hkB : Bmem kB K) :
    ∀ (es : List ErfLinUse) (accB : B) (accR : ℝ),
      (∀ u ∈ es, 0 < ratReal u.beta0 ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg) →
      Bmem accB accR →
      ∃ errR : ℝ,
        Bmem (foldErfLinTailErr bp st kB es accB) (accR + errR) ∧
        ∀ a y : ℝ, |a| ≤ 1 → K ≤ y →
          (a - st.cReal) * (es.map fun u => ratReal u.wPos - ratReal u.wNeg).sum - errR ≤
            evalErfLinListReal bp es st.cReal a y := by
  intro es; induction es with
  | nil =>
    intro accB accR _ hacc
    exact ⟨0, by unfold foldErfLinTailErr; rw [add_zero]; exact hacc,
      fun _ _ _ _ => by simp [evalErfLinListReal]⟩
  | cons u rest ih =>
    intro accB accR hval hacc
    obtain ⟨hb0, hwp, hwn⟩ := hval u (List.mem_cons_self ..)
    set wAbs := ratReal u.wPos + ratReal u.wNeg
    set wNet := ratReal u.wPos - ratReal u.wNeg
    set βst := betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi) (ratReal bp.vLo) (ratReal bp.vHi)
    have hβst_nn : 0 ≤ βst := by unfold βst betaStar; exact Real.sqrt_nonneg _
    have hwabs_le : |wNet| ≤ wAbs := by rw [abs_le]; constructor <;> dsimp [wNet, wAbs] <;> linarith
    have he1M : Bmem (B.erfc (B.mul (Base97Eval.qToB u.beta0) kB)) (erfc (ratReal u.beta0 * K)) :=
      Bmem_erfc (Bmem_mul (Bmem_qToB u.beta0) hkB)
    have ha_err : ∀ a y : ℝ, |a| ≤ 1 → K ≤ y →
        |wNet * a * (erf (ratReal u.beta0 * y) - 1)| ≤ wAbs * erfc (ratReal u.beta0 * K) := by
      intro a y ha1 hy
      have herf1 : erf (ratReal u.beta0 * y) - 1 = -erfc (ratReal u.beta0 * y) := by
        change erfReal _ - 1 = -erfcReal _; rw [erfReal_eq_one_sub_erfcReal]; ring
      have hnn : 0 ≤ erfc (ratReal u.beta0 * y) := erfcReal_nonneg _
      rw [herf1, abs_mul, abs_mul, abs_neg, abs_of_nonneg hnn]
      have hant : erfc (ratReal u.beta0 * y) ≤ erfc (ratReal u.beta0 * K) :=
        antitone_erfcReal (mul_le_mul_of_nonneg_left hy hb0.le)
      calc |wNet| * |a| * erfc (ratReal u.beta0 * y)
          ≤ (wAbs * 1) * erfc (ratReal u.beta0 * K) :=
            mul_le_mul (mul_le_mul hwabs_le ha1 (abs_nonneg _) (by dsimp [wAbs]; linarith))
              hant hnn (by dsimp [wAbs]; linarith)
        _ = wAbs * erfc (ratReal u.beta0 * K) := by ring
    have hc_err : ∀ y : ℝ, K ≤ y →
        |wNet * (erf (βst * y) - 1)| ≤ wAbs * erfc (βst * K) := by
      intro y hy
      have herf1 : erf (βst * y) - 1 = -erfc (βst * y) := by
        change erfReal _ - 1 = -erfcReal _; rw [erfReal_eq_one_sub_erfcReal]; ring
      have hnn : 0 ≤ erfc (βst * y) := erfcReal_nonneg _
      rw [herf1, abs_mul, abs_neg, abs_of_nonneg hnn]
      exact mul_le_mul hwabs_le (antitone_erfcReal (mul_le_mul_of_nonneg_left hy hβst_nn))
        hnn (by dsimp [wAbs]; linarith)
    have hbStM := Base97Sound.Bmem_betaStarBall (Bmem_qToB u.beta0) hbp.rLoB_ok hbp.rHiB_ok hbp.vLoB_ok hbp.vHiB_ok
    have hwAbsM := Bmem_add (Bmem_qToB u.wPos) (Bmem_qToB u.wNeg)
    cases st with
    | zero =>
      rw [foldErfLinTailErr_cons_zero]
      have hB1 := Bmem_add hacc (Bmem_mul hwAbsM he1M)
      obtain ⟨eRest, hBRest, hGeRest⟩ :=
        ih _ _ (fun x hx => hval x (List.mem_cons_of_mem _ hx)) hB1
      refine ⟨wAbs * erfc (ratReal u.beta0 * K) + eRest,
        Bmem_rw' hBRest (by dsimp only [wAbs]; ring), fun a y ha1 hy => ?_⟩
      simp only [List.map_cons, List.sum_cons, evalErfLinListReal, SrcState.cReal, sub_zero, zero_mul]
      have h := (abs_le.mp (ha_err a y ha1 hy)).1
      have h2 := hGeRest a y ha1 hy
      simp only [SrcState.cReal, sub_zero] at h2
      dsimp only [wNet] at h
      linarith [show (ratReal u.wPos - ratReal u.wNeg) * (a * erf (ratReal u.beta0 * y)) -
          a * (ratReal u.wPos - ratReal u.wNeg) =
          (ratReal u.wPos - ratReal u.wNeg) * a * (erf (ratReal u.beta0 * y) - 1) by ring]
    | neg1 =>
      rw [foldErfLinTailErr_cons_neg1]
      have hB1 := Bmem_add hacc (Bmem_mul hwAbsM (Bmem_add he1M (Bmem_erfc (Bmem_mul hbStM hkB))))
      obtain ⟨eRest, hBRest, hGeRest⟩ :=
        ih _ _ (fun x hx => hval x (List.mem_cons_of_mem _ hx)) hB1
      refine ⟨wAbs * (erfc (ratReal u.beta0 * K) + erfc (βst * K)) + eRest,
        Bmem_rw' hBRest (by change accR + (ratReal u.wPos + ratReal u.wNeg) * (erfc (ratReal u.beta0 * K) + erfc (βst * K)) + eRest = _; dsimp only [wAbs]; ring),
        fun a y ha1 hy => ?_⟩
      simp only [List.map_cons, List.sum_cons, evalErfLinListReal, SrcState.cReal]
      have h1 := (abs_le.mp (ha_err a y ha1 hy)).1
      have h2 := (abs_le.mp (hc_err y hy)).1
      have h3 := hGeRest a y ha1 hy
      simp only [SrcState.cReal] at h3
      dsimp only [wNet, βst] at h1 h2
      linarith [show (ratReal u.wPos - ratReal u.wNeg) * (a * erf (ratReal u.beta0 * y) - (-1) * erf (βst * y)) -
          (a - (-1)) * (ratReal u.wPos - ratReal u.wNeg) =
          (ratReal u.wPos - ratReal u.wNeg) * a * (erf (ratReal u.beta0 * y) - 1) +
          (ratReal u.wPos - ratReal u.wNeg) * (erf (βst * y) - 1) by ring]
    | pos1 =>
      rw [foldErfLinTailErr_cons_pos1]
      have hB1 := Bmem_add hacc (Bmem_mul hwAbsM (Bmem_add he1M (Bmem_erfc (Bmem_mul hbStM hkB))))
      obtain ⟨eRest, hBRest, hGeRest⟩ :=
        ih _ _ (fun x hx => hval x (List.mem_cons_of_mem _ hx)) hB1
      refine ⟨wAbs * (erfc (ratReal u.beta0 * K) + erfc (βst * K)) + eRest,
        Bmem_rw' hBRest (by change accR + (ratReal u.wPos + ratReal u.wNeg) * (erfc (ratReal u.beta0 * K) + erfc (βst * K)) + eRest = _; dsimp only [wAbs]; ring),
        fun a y ha1 hy => ?_⟩
      simp only [List.map_cons, List.sum_cons, evalErfLinListReal, SrcState.cReal]
      have h1 := (abs_le.mp (ha_err a y ha1 hy)).1
      have h2 := (abs_le.mp (hc_err y hy)).2
      have h3 := hGeRest a y ha1 hy
      simp only [SrcState.cReal] at h3
      dsimp only [wNet, βst] at h1 h2
      linarith [show (ratReal u.wPos - ratReal u.wNeg) * (a * erf (ratReal u.beta0 * y) - 1 * erf (βst * y)) -
          (a - 1) * (ratReal u.wPos - ratReal u.wNeg) =
          (ratReal u.wPos - ratReal u.wNeg) * a * (erf (ratReal u.beta0 * y) - 1) -
          (ratReal u.wPos - ratReal u.wNeg) * (erf (βst * y) - 1) by ring]

private lemma cReal_mul_qIntToB_Bmem (st : SrcState) (q : QInt) :
    Bmem (match st with | .neg1 => B.neg (qIntToB q) | .zero => B.zero | .pos1 => qIntToB q)
      (st.cReal * q.toReal) := by
  cases st with
  | neg1 => simpa [SrcState.cReal] using Bmem_neg (Bmem_qIntToB q)
  | zero => simpa [SrcState.cReal] using Bmem_zero
  | pos1 => simpa [SrcState.cReal] using Bmem_qIntToB q

/-- **Soundness of `checkSmoothTail`** on `T₀ × [K, ∞)`! -/
lemma checkSmoothTail_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {acc4 : DualPolyAcc} {Pbase : ℝ → ℝ → ℝ → ℝ} (hacc : acc4.Sound Pbase)
    {ep3 : List (RatPair × RatPair)}
    (hep3_v : ∀ p ∈ ep3, Base97Eval.qValid p.1 = true ∧ Base97Eval.qValid p.2 = true ∧ 0 ≤ ratReal p.2)
    {expY : List ExpYUse}
    (hexp_v : ∀ u ∈ expY, 0 < ratReal u.g ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg)
    {erfLin : List ErfLinUse}
    (herf_v : ∀ u ∈ erfLin, 0 < ratReal u.beta0 ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg ∧
      Base97Eval.qValid u.wPos = true ∧ Base97Eval.qValid u.wNeg = true)
    {lorenz : List LorenzCutUse}
    (hlor_v : ∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true)
    (st : SrcState) {K : RatQ} {tspec : Poly3DSpec}
    (hok : (checkSmoothTail bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz) st K tspec).1 = true) :
    0 ≤ evalRatQ K ∧
    ∃ Δt : ℝ,
      Bmem (checkSmoothTail bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz) st K tspec).2 Δt ∧
      ∀ a b y : ℝ, |a| ≤ 1 → evalRatQ K ≤ y →
        evalFull tspec a b y ≤
          Pbase a b y +
          (ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
          (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum +
          evalExpYListReal expY y +
          evalErfLinListReal bp erfLin st.cReal a y + Δt := by
  unfold checkSmoothTail at hok ⊢
  set sumNetQ := sumErfNetQ erfLin QInt.zero
  set fTermsTail := (1, 0, sumNetQ) :: acc4.fTerms
  set cPair := addActiveEp3 K ep3 acc4.cTerms acc4.c00B
  dsimp only at hok ⊢
  cases hpoly : LeafPolyBridge.band (Nat.blt 0 K.den)
    (LeafPolyBridge.band (YuQ9.Cert.intBle 0 K.num)
    (LeafPolyBridge.band (checkBiMatch fTermsTail tspec.fTerms tspec.denP)
    (LeafPolyBridge.band (checkUniMatch 1 5 acc4.aTerms tspec.aTerms tspec.denP)
    (LeafPolyBridge.band (checkUniMatch 1 4 acc4.bTerms tspec.bTerms tspec.denP)
    (LeafPolyBridge.band (checkUniMatch 0 12 cPair.1 tspec.cTerms tspec.denP)
    (LeafPolyBridge.band (checkRhcMatch acc4 tspec.rhcs)
    (LeafPolyBridge.band (checkHingeList (expandLorenzHinges (rpToQ bp.r0) lorenz) tspec.hinges)
          tspec.ep3s.isEmpty)))))))
  · rw [hpoly, LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hok; cases hok
  · rw [hpoly] at hok; rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hok ⊢
    obtain ⟨hKd, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hpoly
    obtain ⟨hKnn, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
    obtain ⟨hBi, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
    obtain ⟨hA, h4⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
    obtain ⟨hB, h5⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
    obtain ⟨hC, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
    obtain ⟨hRhc, h7⟩ := (YuQ9.Cert.band_eq_true _ _).mp h6
    obtain ⟨hHinge, hEp3nil⟩ := (YuQ9.Cert.band_eq_true _ _).mp h7
    have hK0 : 0 ≤ evalRatQ K :=
      div_nonneg (by exact_mod_cast (YuQ9.Cert.intBle_iff _ _).mp hKnn)
        (by exact_mod_cast (Nat.blt_eq.mp hKd).le)
    obtain ⟨hu_v, _, _, hv_v, c0, hc0B, hPbase_eq⟩ := hacc
    obtain ⟨c00TailR, hc00TailB, hEp3_le⟩ := addActiveEp3_sound K ep3 acc4.cTerms acc4.c00B c0 hep3_v hc0B
    obtain ⟨_, hsumNet_eq⟩ := sumErfNetQ_sound erfLin QInt.zero QInt.zero_valid
      (fun u hu => ⟨(herf_v u hu).2.2.2.1, (herf_v u hu).2.2.2.2⟩)
    rw [QInt.zero_toReal, zero_add] at hsumNet_eq
    have hkB : Bmem (B.ofRat K.num K.den) (evalRatQ K) := Bmem_ofRat K.num K.den
    obtain ⟨err1R, herr1B, hexpGe⟩ := foldExpYTailErr_sound hK0 (Bmem_sq hkB) expY B.zero 0 hexp_v Bmem_zero
    rw [zero_add] at herr1B
    obtain ⟨err2R, herr2B, herfGe⟩ := foldErfLinTailErr_sound hbp st hK0 hkB erfLin _ err1R
      (fun u hu => ⟨(herf_v u hu).1, (herf_v u hu).2.1, (herf_v u hu).2.2.1⟩) herr1B
    have hdenP : 0 < tspec.denP := (checkBiMatch_sound hBi 0 0).1
    have hdenP_b : Nat.blt 0 tspec.denP = true := Nat.blt_eq.mpr hdenP
    set cNum : ℤ := Int.add (sumBiSpec 0 0 tspec.fTerms 0) (sumUniSpec 0 tspec.cTerms 0)
    have hspecC_mem : Bmem (specConstB tspec) ((cNum : ℝ) / (tspec.denP : ℝ)) := by
      unfold specConstB; rw [hdenP_b, hbsel_true_s]; exact Bmem_ofRat cNum tspec.denP
    have hcSumM := cReal_mul_qIntToB_Bmem st sumNetQ
    have hdiffM := Bmem_sub hspecC_mem (Bmem_sub (Bmem_sub hc00TailB hcSumM) herr2B)
    refine ⟨hK0, _, hdiffM, fun a b y ha1 hyK => ?_⟩
    have hy0 : 0 ≤ y := hK0.trans hyK
    have hBi_eq := (checkBiMatch_sound hBi a b).2
    have hA_eq := (checkUniMatch_sound hA y).2
    have hB_eq := (checkUniMatch_sound hB y).2
    have hC_eq := (checkUniMatch_sound hC y).2
    simp only [if_neg (by decide : ¬(1 = 0)), ↓reduceIte, sub_zero] at hA_eq hB_eq hC_eq
    have hRhc_eq := checkRhcMatch_sound hu_v hv_v hRhc a b
    have hr0v := (boxParams_qValid hbp).2.2.1
    have hHinge_eq := expandLorenzHinges_sound hr0v hlor_v hHinge a b
    rw [rpToQ_toReal] at hHinge_eq
    have hEp3_zero : evalEp3s tspec.ep3s y = 0 := by
      cases h : tspec.ep3s with
      | nil => simp [evalEp3s]
      | cons _ _ => rw [h] at hEp3nil; cases hEp3nil
    have hBi_split : evalBiQ fTermsTail a b = sumNetQ.toReal * a + evalBiQ acc4.fTerms a b := by
      simp only [fTermsTail, evalBiQ, List.map_cons, List.sum_cons, pow_one, pow_zero, mul_one]
    have hcNum_eq : (cNum : ℝ) = ((sumBiSpec 0 0 tspec.fTerms 0 : ℤ) : ℝ) +
        ((sumUniSpec 0 tspec.cTerms 0 : ℤ) : ℝ) := by
      dsimp only [cNum]; change ((_ + _ : ℤ) : ℝ) = _; push_cast; ring
    have hden_ne : (tspec.denP : ℝ) ≠ 0 := by exact_mod_cast hdenP.ne'
    have hpoly_sum : (evalFTerms tspec.fTerms a b + a * evalYTerms tspec.aTerms y +
        b * evalYTerms tspec.bTerms y + evalYTerms tspec.cTerms y) / (tspec.denP : ℝ) =
        sumNetQ.toReal * a + evalBiQ acc4.fTerms a b + a * evalUniQ acc4.aTerms y +
        b * evalUniQ acc4.bTerms y + evalUniQ cPair.1 y + (cNum : ℝ) / (tspec.denP : ℝ) := by
      rw [← hBi_split, hBi_eq, hA_eq, hB_eq, hC_eq, hcNum_eq]
      field_simp [hden_ne]; ring
    have hbase := hPbase_eq a b y
    unfold evalNonConst at hbase
    have hep := hEp3_le y hy0 hyK
    have hexp := hexpGe y hyK
    have herf := herfGe a y ha1 hyK
    rw [← hsumNet_eq] at herf
    unfold evalFull
    rw [hpoly_sum, hEp3_zero, ← hHinge_eq, ← hRhc_eq]
    linarith

/-! ## 7. Contiguous State-Panel Soundness, Smooth Leaf & Unified Interior Slab Theorem -/

/-- Full real dual expression for a smooth leaf. -/
noncomputable def smoothLeafDualExprReal (bp : BoxParams) (fTable : List FourierCutEntry)
    (lf : SmoothLeafData) (c d a b y : ℝ) : ℝ :=
  evalEqListReal lf.base.eqs (ratReal bp.r0) c d a b y +
  evalRowListReal bp lf.base.lam (ratReal bp.r0) c d a b y +
  evalFourierListReal_sm bp fTable lf.base.fourier c d a b y +
  (lf.base.ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
  (lf.base.lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum +
  evalExpYListReal lf.expY y +
  evalErfLinListReal bp lf.erfLin c a y -
  sectionObjF9 a b (ratReal bp.r0)

private lemma checkStatePanels_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {acc4 : DualPolyAcc} {Pbase : ℝ → ℝ → ℝ → ℝ} (hacc : acc4.Sound Pbase)
    {ep3 : List (RatPair × RatPair)}
    (hep3_v : ∀ p ∈ ep3, Base97Eval.qValid p.1 = true ∧ Base97Eval.qValid p.2 = true ∧ 0 ≤ ratReal p.2)
    {expY : List ExpYUse} {erfLin : List ErfLinUse}
    {lorenz : List LorenzCutUse}
    (hlor_v : ∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true)
    (st : SrcState) (lid : ℕ) (cInt : ℤ) (K : RatQ) :
    ∀ (panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)) (curY : RatQ) (maxDiffB : B) (maxDiffR : ℝ),
      Bmem maxDiffB maxDiffR →
      (∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ K ≤ y →
        0 ≤ Pbase a b y +
          (ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
          (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum +
          evalExpYListReal expY y +
          evalErfLinListReal bp erfLin st.cReal a y + maxDiffR) →
      panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true →
      (checkStatePanels bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz) st lid cInt K curY maxDiffB panels).1 = true →
      ∃ finalR : ℝ,
        maxDiffR ≤ finalR ∧
        Bmem (checkStatePanels bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz) st lid cInt K curY maxDiffB panels).2.1 finalR ∧
        (checkStatePanels bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz) st lid cInt K curY maxDiffB panels).2.2.all
          (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true ∧
        ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ curY ≤ y →
          0 ≤ Pbase a b y +
            (ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
            (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum +
            evalExpYListReal expY y +
            evalErfLinListReal bp erfLin st.cReal a y + finalR
  | [], curY, maxDiffB, maxDiffR, hmaxB, htail, _, hok => by
    unfold checkStatePanels at hok ⊢; dsimp only at hok ⊢
    obtain ⟨heqK, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
    have hKeq := (ratQEq_sound heqK).2.2
    exact ⟨maxDiffR, le_rfl, hmaxB, rfl, fun a b y hab hb hy => htail a b y hab hb (hKeq ▸ hy)⟩
  | (pid, pc, pspec, pcert) :: rest, curY, maxDiffB, maxDiffR, hmaxB, htail, hpanAll, hok => by
    unfold checkStatePanels at hok ⊢
    cases hmatch : LeafPolyBridge.band (Nat.beq pid lid) (YuQ9.Cert.intBeq pc cInt)
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨heqK, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
      have hKeq := (ratQEq_sound heqK).2.2
      exact ⟨maxDiffR, le_rfl, hmaxB, hpanAll, fun a b y hab hb hy => htail a b y hab hb (hKeq ▸ hy)⟩
    · simp only [hmatch, ↓reduceIte] at hok ⊢
      cases hcont : LeafPolyBridge.band (ratQEq curY pcert.ya) (ratQLe pcert.ya pcert.yb)
      · rw [hcont, LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hok; cases hok
      · rw [hcont] at hok; rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hok ⊢
        obtain ⟨hcurEq, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcont
        have hyaEq := (ratQEq_sound hcurEq).2.2
        cases hp : checkSmoothPanel bp acc4 ep3 expY erfLin (expandLorenzHinges (rpToQ bp.r0) lorenz)
            st pcert.ya pcert.yb pspec with
        | mk okP diffP =>
          rw [hp] at hok; dsimp only at hok ⊢
          cases okP
          · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hok; cases hok
          · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hok ⊢
            simp only [List.all_cons, Bool.and_eq_true] at hpanAll
            obtain ⟨hpCertOk, hrestAll⟩ := hpanAll
            obtain ⟨Δp, hΔpB, hΔpLe⟩ := checkSmoothPanel_sound hbp hacc hep3_v hlor_v st (by rw [hp])
            rw [hp] at hΔpB
            have hmax1B : Bmem (B.max maxDiffB diffP) (max maxDiffR Δp) := Bmem_max hmaxB hΔpB
            have htail1 : ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ K ≤ y →
                0 ≤ Pbase a b y +
                  (ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
                  (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum +
                  evalExpYListReal expY y +
                  evalErfLinListReal bp erfLin st.cReal a y + max maxDiffR Δp := fun a b y hab hb hyK => by
              linarith [htail a b y hab hb hyK, le_max_left maxDiffR Δp]
            obtain ⟨finalR, hleF, hfinalB, hremAll, hgeRest⟩ :=
              checkStatePanels_sound hbp hacc hep3_v hlor_v st lid cInt K rest pcert.yb
                (B.max maxDiffB diffP) (max maxDiffR Δp) hmax1B htail1 hrestAll hok
            refine ⟨finalR, (le_max_left maxDiffR Δp).trans hleF, hfinalB, hremAll, fun a b y hab hb hy => ?_⟩
            rcases le_total y (evalRatQ pcert.yb) with hyb | hyb
            · have ha1 : |a| ≤ 1 := by linarith
              have hpos := checkPanel3D_sound hpCertOk a b y hab hb (hyaEq ▸ hy) hyb
              have hle := hΔpLe a b y ha1 (hyaEq ▸ hy) hyb
              have hd : Δp ≤ finalR := (le_max_right maxDiffR Δp).trans hleF
              linarith
            · exact hgeRest a b y hab hb hyb

private lemma checkSmoothState_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {fTable : List FourierCutEntry} {lf : SmoothLeafData}
    (hep3_v : ∀ p ∈ lf.base.ep3, Base97Eval.qValid p.1 = true ∧ Base97Eval.qValid p.2 = true ∧ 0 ≤ ratReal p.2)
    (hexp_v : ∀ u ∈ lf.expY, 0 < ratReal u.g ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg)
    (herf_v : ∀ u ∈ lf.erfLin, 0 < ratReal u.beta0 ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg ∧
      Base97Eval.qValid u.wPos = true ∧ Base97Eval.qValid u.wNeg = true)
    (hlor_v : ∀ u ∈ lf.base.lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true)
    (st : SrcState) (cInt : ℤ) {tspec : Poly3DSpec} {tcert : PanelCert3D}
    {panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)}
    (htailOk : checkTail3D tspec = true)
    (htcertOk : checkPanel3D tspec tcert = true)
    (hpanAll : panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true)
    (hok : (checkSmoothState bp fTable lf (expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz)
      st cInt tspec tcert panels).1 = true) :
    ∃ Δ : ℝ,
      Bmem (checkSmoothState bp fTable lf (expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz)
        st cInt tspec tcert panels).2.1 Δ ∧
      (checkSmoothState bp fTable lf (expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz)
        st cInt tspec tcert panels).2.2.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true ∧
      ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y →
        0 ≤ smoothLeafDualExprReal bp fTable lf st.cReal st.dReal a b y + Δ := by
  unfold checkSmoothState at hok ⊢
  cases hKmatch : LeafPolyBridge.band (ratQEq tcert.ya tspec.K) (ratQEq tcert.yb tspec.K)
  · rw [hKmatch, LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hok; cases hok
  · rw [hKmatch] at hok; rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hok ⊢
    obtain ⟨hyaK, hybK⟩ := (YuQ9.Cert.band_eq_true _ _).mp hKmatch
    have hyaEq := (ratQEq_sound hyaK).2.2
    have hybEq := (ratQEq_sound hybK).2.2
    cases hbase : buildBaseDualAcc bp fTable lf.base st with
    | mk okB acc4 =>
      rw [hbase] at hok
      cases okB
      · cases hok
      · dsimp only at hok ⊢
        have hacc4 := buildBaseDualAcc_sound hbp st (by rw [hbase])
        rw [hbase] at hacc4
        cases ht : checkSmoothTail bp acc4 lf.base.ep3 lf.expY lf.erfLin
            (expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz) st tspec.K tspec with
        | mk okT diffT =>
          rw [ht] at hok; dsimp only at hok ⊢
          cases okT
          · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hok; cases hok
          · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hok ⊢
            obtain ⟨_, Δt, hΔtB, hΔtLe⟩ :=
              checkSmoothTail_sound hbp hacc4 hep3_v hexp_v herf_v hlor_v st (by rw [ht])
            rw [ht] at hΔtB
            have htailPos : ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ tspec.K ≤ y →
                0 ≤ (evalEqListReal lf.base.eqs (ratReal bp.r0) st.cReal st.dReal a b y +
                     evalRowListReal bp lf.base.lam (ratReal bp.r0) st.cReal st.dReal a b y +
                     evalFourierListReal_sm bp fTable lf.base.fourier st.cReal st.dReal a b y -
                     sectionObjF9 a b (ratReal bp.r0)) +
                  (lf.base.ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
                  (lf.base.lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum +
                  evalExpYListReal lf.expY y +
                  evalErfLinListReal bp lf.erfLin st.cReal a y + Δt := by
              intro a b y hab hb hyK
              have ha1 : |a| ≤ 1 := by linarith
              have hKpos := checkPanel3D_sound htcertOk a b (evalRatQ tspec.K) hab hb
                (hyaEq ▸ le_rfl) (hybEq ▸ le_rfl)
              have hmono := checkTail3D_sound htailOk a b y hab hb hyK
              have hle := hΔtLe a b y ha1 hyK
              linarith
            obtain ⟨finalR, _, hfinalB, hremAll, hge⟩ :=
              checkStatePanels_sound hbp hacc4 hep3_v hlor_v st lf.base.lid cInt tspec.K
                panels ⟨0, 1⟩ diffT Δt hΔtB htailPos hpanAll hok
            refine ⟨finalR, hfinalB, hremAll, fun a b y hab hb hy0 => ?_⟩
            have h := hge a b y hab hb (by simpa [evalRatQ] using hy0)
            unfold smoothLeafDualExprReal; linarith

private lemma checkStatePanels_preserves_all (bp : BoxParams) (acc : DualPolyAcc)
    (ep3 : List (RatPair × RatPair)) (expY : List ExpYUse) (erfLin : List ErfLinUse)
    (lH : List (QInt × QInt × QInt × QInt)) (st : SrcState) (lid : ℕ) (cI : ℤ) (K : RatQ) :
    ∀ (qs : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)) (curY : RatQ) (mB : B),
      qs.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true →
      (checkStatePanels bp acc ep3 expY erfLin lH st lid cI K curY mB qs).2.2.all
        (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true
  | [], _, _, _ => rfl
  | (pid, pc, pspec, pcert) :: qrs, curY, mB, hq => by
    simp only [List.all_cons, Bool.and_eq_true] at hq
    unfold checkStatePanels
    cases LeafPolyBridge.band (Nat.beq pid lid) (YuQ9.Cert.intBeq pc cI)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true]; exact hq
    · simp only [↓reduceIte]
      cases hcont : LeafPolyBridge.band (ratQEq curY pcert.ya) (ratQLe pcert.ya pcert.yb)
      · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl]; rfl
      · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)]
        cases checkSmoothPanel bp acc ep3 expY erfLin lH st pcert.ya pcert.yb pspec with
        | mk okP diffP =>
          cases okP
          · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl]; rfl
          · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)]
            exact checkStatePanels_preserves_all bp acc ep3 expY erfLin lH st lid cI K qrs pcert.yb (B.max mB diffP) hq.2

private lemma checkSmoothState_preserves_all (bp : BoxParams) (fTable : List FourierCutEntry)
    (lf : SmoothLeafData) (lH : List (QInt × QInt × QInt × QInt))
    (st : SrcState) (cI : ℤ) (ts : Poly3DSpec) (tc : PanelCert3D)
    (ps : List (ℕ × ℤ × Poly3DSpec × PanelCert3D))
    (hps : ps.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true) :
    (checkSmoothState bp fTable lf lH st cI ts tc ps).2.2.all
      (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by
  unfold checkSmoothState
  cases LeafPolyBridge.band (ratQEq tc.ya ts.K) (ratQEq tc.yb ts.K)
  · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl]; rfl
  · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)]
    cases buildBaseDualAcc bp fTable lf.base st with
    | mk okb acc4 =>
      cases okb
      · rfl
      · dsimp only
        cases checkSmoothTail bp acc4 lf.base.ep3 lf.expY lf.erfLin lH st ts.K ts with
        | mk okT diffT =>
          cases okT
          · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl]; rfl
          · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)]
            exact checkStatePanels_preserves_all bp acc4 lf.base.ep3 lf.expY lf.erfLin lH st lf.base.lid cI ts.K ps ⟨0, 1⟩ diffT hps

/-- Leaf-sum Lorenz validity predicate: expectation of the weighted sum of Lorenz hinges is
bounded by the weighted sum of RHS entries (generalizes pointwise `∀ u, LorenzCutValid ... u`
so tighter SOS channels on a leaf offset looser ones without rebuilding `LowBeta`!). -/
def LorenzListValid (r0 bLo bHi : ℝ) (ls : List LorenzCutUse) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι) (r : ℝ),
    0 ≤ r → r ≤ r0 → bLo ≤ S.β → S.β ≤ bHi →
    E (fun z => (ls.map fun u => lorenzCutPolyReal r0 u (S.a r z) (S.b r z)).sum) ≤
      (ls.map fun u => ratReal u.w * ratReal u.rhs).sum

lemma lorenzListValid_of_pointwise {r0 bLo bHi : ℝ} :
    ∀ {ls : List LorenzCutUse},
      (∀ u ∈ ls, LorenzCutValid r0 bLo bHi u) → LorenzListValid r0 bLo bHi ls
  | [], _ => fun _ _ _ _ _ _ => by simp [E_const]
  | u :: rest, h => fun S r hr0 hrr0 hbLo hbHi => by
    have hu := h u (List.mem_cons_self ..) S r hr0 hrr0 hbLo hbHi
    have hr := lorenzListValid_of_pointwise (fun x hx => h x (List.mem_cons_of_mem _ hx)) S r hr0 hrr0 hbLo hbHi
    have hrew : (fun z => ((u :: rest).map fun u => lorenzCutPolyReal r0 u (S.a r z) (S.b r z)).sum) =
        fun z => lorenzCutPolyReal r0 u (S.a r z) (S.b r z) +
          (rest.map fun u => lorenzCutPolyReal r0 u (S.a r z) (S.b r z)).sum :=
      funext fun _ => by simp only [List.map_cons, List.sum_cons]
    rw [hrew, E_add]; simp only [List.map_cons, List.sum_cons]
    exact add_le_add hu hr

private lemma foldLorenzRhs_bmem_sm :
    ∀ (lorenz : List LorenzCutUse) (accB : B) (accR : ℝ),
      Bmem accB accR → (foldLorenzRhs lorenz accB).1 = true →
      (∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true) ∧
      Bmem (foldLorenzRhs lorenz accB).2 (accR + (lorenz.map fun u => ratReal u.w * ratReal u.rhs).sum)
  | [], accB, accR, hacc, _ =>
    ⟨(fun _ h => nomatch h), by simpa [foldLorenzRhs] using hacc⟩
  | u :: rest, accB, accR, hacc, hok => by
    have hcond : LeafPolyBridge.band (Base97Eval.qLt (0, 1) u.tau)
        (LeafPolyBridge.band (Base97Eval.qLt u.tau (1, 1))
          (LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs))) = true := by
      cases h : LeafPolyBridge.band (Base97Eval.qLt (0, 1) u.tau)
          (LeafPolyBridge.band (Base97Eval.qLt u.tau (1, 1))
            (LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs)))
      · simp [foldLorenzRhs, h, LeafPolyBridge.bnot, hbsel_false_s] at hok
      · rfl
    have hstep : foldLorenzRhs (u :: rest) accB =
        foldLorenzRhs rest (B.add accB (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs))) := by
      conv_lhs => unfold foldLorenzRhs; dsimp only
      rw [hcond, LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)]
    rw [hstep] at hok ⊢
    obtain ⟨ht0, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcond
    obtain ⟨_, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
    obtain ⟨hwle, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
    have htau_v := (Base97Sound.qLt_sound ht0).2.1
    have hB1 : Bmem (B.add accB (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs)))
        (accR + ratReal u.w * ratReal u.rhs) :=
      Bmem_add hacc (Bmem_mul (Bmem_qToB u.w) (Bmem_qToB u.rhs))
    obtain ⟨hvalR, hBRest⟩ := foldLorenzRhs_bmem_sm rest _ _ hB1 hok
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨htau_v, hwle⟩
      · exact hvalR x hx'
    · simp only [List.map_cons, List.sum_cons]
      exact Bmem_rw' hBRest (by ring)

private lemma foldLorenzRhs_sound_sm_list {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v)
    (lorenz : List LorenzCutUse) (accB : B) (accR : ℝ)
    (hlor : LorenzListValid (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi) lorenz)
    (hacc : Bmem accB accR) (hok : (foldLorenzRhs lorenz accB).1 = true) :
    (∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true) ∧
    ∃ rhsR : ℝ,
      E (fun z => (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u (S.a r z) (S.b r z)).sum) ≤ rhsR ∧
      Bmem (foldLorenzRhs lorenz accB).2 (accR + rhsR) := by
  obtain ⟨hv, hB⟩ := foldLorenzRhs_bmem_sm lorenz accB accR hacc hok
  have hord := BoxParams.valid_order hbp.valid
  have hr0_le : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0_le : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  exact ⟨hv, _, hlor S r hr0_le hrr0_le hbp.hb_lo hbp.hb_hi, hB⟩

/-- Certified smooth leaf predicate: identical headline statement to `LeafCertified` on `lf.base.box`. -/
def SmoothLeafCertified (allow1 allow2 : Bool) (lf : SmoothLeafData) : Prop :=
  LeafCertified allow1 allow2 lf.base

/-- **Master Smooth Leaf Soundness Theorem (Leaf-Sum Lorenz Version `checkSmoothLeaf_sound_list`)**! -/
theorem checkSmoothLeaf_sound_list {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    {lf : SmoothLeafData} {tM1 t0 tP1 : Poly3DSpec × PanelCert3D}
    {panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)} {nPanels : ℕ}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    (hlor : LorenzListValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal lf.base.lorenz)
    (htM1 : checkTail3D tM1.1 = true ∧ checkPanel3D tM1.1 tM1.2 = true)
    (ht0  : checkTail3D t0.1 = true ∧ checkPanel3D t0.1 t0.2 = true)
    (htP1 : checkTail3D tP1.1 = true ∧ checkPanel3D tP1.1 tP1.2 = true)
    (hpanAll : panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true)
    (hleaf : (checkSmoothLeaf fTable allow1 allow2 lf tM1 t0 tP1 panels nPanels).1 = true) :
    SmoothLeafCertified allow1 allow2 lf ∧
    (checkSmoothLeaf fTable allow1 allow2 lf tM1 t0 tP1 panels nPanels).2.all
      (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by
  unfold checkSmoothLeaf at hleaf ⊢
  set bp := boxToParams lf.base.box allow1 allow2
  dsimp only at hleaf ⊢
  have hbp_valid : bp.valid = true := by
    cases hv : bp.valid
    · rw [hv, LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hleaf; cases hleaf
    · rfl
  rw [hbp_valid, LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hleaf ⊢
  cases hwev : lf.base.weven with
  | some _ => rw [hwev] at hleaf; cases hleaf
  | none =>
    rw [hwev] at hleaf
    cases hF : foldFourierRhs bp fTable lf.base.fourier B.zero with
    | mk okF rhs1 =>
      rw [hF] at hleaf; cases okF
      · cases hleaf
      · dsimp only at hleaf ⊢
        cases hEp : foldEp3Rhs bp lf.base.ep3 rhs1 with
        | mk okEp rhs2 =>
          rw [hEp] at hleaf; cases okEp
          · cases hleaf
          · dsimp only at hleaf ⊢
            cases hLo : foldLorenzRhs lf.base.lorenz rhs2 with
            | mk okLo rhs3 =>
              rw [hLo] at hleaf; cases okLo
              · cases hleaf
              · dsimp only at hleaf ⊢
                cases hEx : foldExpYRhs bp lf.expY rhs3 with
                | mk okEx rhs4 =>
                  rw [hEx] at hleaf; cases okEx
                  · cases hleaf
                  · dsimp only at hleaf ⊢
                    cases hEf : foldErfLinRhs bp nPanels lf.erfLin rhs4 with
                    | mk okEf auxRhsB =>
                      rw [hEf] at hleaf; cases okEf
                      · cases hleaf
                      · dsimp only at hleaf ⊢
                        set lH := expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz
                        cases hM1 : checkSmoothState bp fTable lf lH .neg1 (-1) tM1.1 tM1.2 panels with
                        | mk okM1 rest1 =>
                          rcases rest1 with ⟨diffM1, p1⟩
                          rw [hM1] at hleaf; cases okM1
                          · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hleaf; cases hleaf
                          · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hleaf ⊢
                            cases h0 : checkSmoothState bp fTable lf lH .zero 0 t0.1 t0.2 p1 with
                            | mk ok0 rest2 =>
                              rcases rest2 with ⟨diff0, p2⟩
                              rw [h0] at hleaf; cases ok0
                              · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hleaf; cases hleaf
                              · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hleaf ⊢
                                cases hP1 : checkSmoothState bp fTable lf lH .pos1 1 tP1.1 tP1.2 p2 with
                                | mk okP1 rest3 =>
                                  rcases rest3 with ⟨diffP1, p3⟩
                                  rw [hP1] at hleaf; cases okP1
                                  · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hleaf; cases hleaf
                                  · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hleaf ⊢
                                    dsimp only at hleaf ⊢
                                    have hp1All : p1.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by
                                      have := checkSmoothState_preserves_all bp fTable lf lH .neg1 (-1) tM1.1 tM1.2 panels hpanAll
                                      rwa [hM1] at this
                                    have hp2All : p2.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by
                                      have := checkSmoothState_preserves_all bp fTable lf lH .zero 0 t0.1 t0.2 p1 hp1All
                                      rwa [h0] at this
                                    have hp3All : p3.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by
                                      have := checkSmoothState_preserves_all bp fTable lf lH .pos1 1 tP1.1 tP1.2 p2 hp2All
                                      rwa [hP1] at this
                                    refine ⟨?_, hp3All⟩
                                    intro N g i₀ r hbal hbool hmono hmax hmem hW1 hW2
                                    have hW_eq : fc g {i₀} ^ 2 + (W1 g - fc g {i₀} ^ 2) = W1 g := by ring
                                    have hbp : bp.Sound r (fc g {i₀}) (W1 g - fc g {i₀} ^ 2) :=
                                      BoxParams.mkExact_sound hbp_valid hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2.1
                                        hmem.2.2.2.2.1 hmem.2.2.2.2.2 (fun h => by rw [hW_eq]; exact hW1 h)
                                        (fun h => by rw [hW_eq]; exact hW2 h)
                                    set S := sectionLawOfFin hbal hbool hmono hmax
                                    set FS := fourierSectionOfFin hbal hbool hmono hmax
                                    have hSβ : S.β = fc g {i₀} := sectionLawOfFin_β hbal hbool hmono hmax
                                    have hSv : S.v = W1 g - fc g {i₀} ^ 2 := by
                                      have := sectionLawOfFin_W1 hbal hbool hmono hmax; rw [hSβ] at this; linarith
                                    have hbpS : bp.Sound r S.β S.v := by rw [hSβ, hSv]; exact hbp
                                    have hbpFS : bp.Sound r FS.β FS.v := hbpS
                                    obtain ⟨rhsF, hEF, hBF⟩ := foldFourierRhs_sound_sm FS hbpFS hfTable lf.base.fourier B.zero 0 Bmem_zero (by rw [hF])
                                    rw [hF, zero_add] at hBF
                                    obtain ⟨hep3_v, rhsEp, hEEp, hBEp⟩ := foldEp3Rhs_sound_sm S hbpS lf.base.ep3 rhs1 rhsF hBF (by rw [hEp])
                                    rw [hEp] at hBEp
                                    obtain ⟨hlor_v, rhsLo, hELo, hBLo⟩ := foldLorenzRhs_sound_sm_list S hbpS lf.base.lorenz rhs2 _ hlor hBEp (by rw [hLo])
                                    rw [hLo] at hBLo
                                    obtain ⟨hexp_v, rhsEx, hEEx, hBEx⟩ := foldExpYRhs_sound S hbpS lf.expY rhs3 _ hBLo (by rw [hEx])
                                    rw [hEx] at hBEx
                                    obtain ⟨herf_v, rhsEf, hEEf, hBEf⟩ := foldErfLinRhs_sound S hbpS nPanels lf.erfLin rhs4 _ hBEx (by rw [hEf])
                                    rw [hEf] at hBEf
                                    have hexp_v3 : ∀ u ∈ lf.expY, 0 < ratReal u.g ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg :=
                                      fun u hu => ⟨(hexp_v u hu).1, (hexp_v u hu).2.1, (hexp_v u hu).2.2.1⟩
                                    have herf_v5 : ∀ u ∈ lf.erfLin, 0 < ratReal u.beta0 ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg ∧
                                        Base97Eval.qValid u.wPos = true ∧ Base97Eval.qValid u.wNeg = true :=
                                      fun u hu => ⟨(herf_v u hu).1, (herf_v u hu).2.1, (herf_v u hu).2.2.1,
                                        (herf_v u hu).2.2.2.2.1, (herf_v u hu).2.2.2.2.2⟩
                                    obtain ⟨ΔM1, hBΔM1, hp1All, hPosM1⟩ := checkSmoothState_sound hbpS hep3_v hexp_v3 herf_v5 hlor_v
                                      .neg1 (-1) htM1.1 htM1.2 hpanAll (by rw [hM1])
                                    rw [hM1] at hBΔM1 hp1All
                                    obtain ⟨Δ0, hBΔ0, hp2All, hPos0⟩ := checkSmoothState_sound hbpS hep3_v hexp_v3 herf_v5 hlor_v
                                      .zero 0 ht0.1 ht0.2 hp1All (by rw [h0])
                                    rw [h0] at hBΔ0 hp2All
                                    obtain ⟨ΔP1, hBΔP1, _, hPosP1⟩ := checkSmoothState_sound hbpS hep3_v hexp_v3 herf_v5 hlor_v
                                      .pos1 1 htP1.1 htP1.2 hp2All (by rw [hP1])
                                    rw [hP1] at hBΔP1
                                    set dC : ℝ := max 0 (max ΔM1 ΔP1)
                                    set dD : ℝ := Δ0 - dC
                                    set rhsBridge : ℝ := dC + max (dD * ratReal bp.bLo) (dD * ratReal bp.bHi)
                                    have hdCB : Bmem (B.max B.zero (B.max diffM1 diffP1)) dC :=
                                      Bmem_max Bmem_zero (Bmem_max hBΔM1 hBΔP1)
                                    have hdDB : Bmem (B.sub diff0 (B.max B.zero (B.max diffM1 diffP1))) dD :=
                                      Bmem_sub hBΔ0 hdCB
                                    have hBBridge : Bmem (B.add (B.max B.zero (B.max diffM1 diffP1))
                                        (B.max (B.mul (B.sub diff0 (B.max B.zero (B.max diffM1 diffP1))) bp.bLoB)
                                               (B.mul (B.sub diff0 (B.max B.zero (B.max diffM1 diffP1))) bp.bHiB))) rhsBridge :=
                                      Bmem_add hdCB (Bmem_max (Bmem_mul hdDB hbp.bLoB_ok) (Bmem_mul hdDB hbp.bHiB_ok))
                                    set totalExtraB := B.add auxRhsB
                                      (B.add (B.max B.zero (B.max diffM1 diffP1))
                                        (B.max (B.mul (B.sub diff0 (B.max B.zero (B.max diffM1 diffP1))) bp.bLoB)
                                               (B.mul (B.sub diff0 (B.max B.zero (B.max diffM1 diffP1))) bp.bHiB)))
                                    have hBTotal : Bmem totalExtraB (((((rhsF + rhsEp) + rhsLo) + rhsEx) + rhsEf) + rhsBridge) :=
                                      Bmem_add hBEf hBBridge
                                    have hTotalOk : totalExtraB.ok = true :=
                                      (Base97Sound.evalDualExpectGap_sound S hbpS hleaf).1
                                    have hTotalLe : (((((rhsF + rhsEp) + rhsLo) + rhsEx) + rhsEf) + rhsBridge) ≤ totalExtraB.ubOf :=
                                      ((Bin_iff_Icc _ _).mp (hBTotal hTotalOk)).2
                                    let auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ) :=
                                      [ (fun c d a b y => evalFourierListReal_sm bp fTable lf.base.fourier c d a b y, rhsF),
                                        (fun _ _ _ _ y => (lf.base.ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum, rhsEp),
                                        (fun _ _ a b _ => (lf.base.lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum, rhsLo),
                                        (fun _ _ _ _ y => evalExpYListReal lf.expY y, rhsEx),
                                        (fun c _ a _ y => evalErfLinListReal bp lf.erfLin c a y, rhsEf),
                                        (fun _ d _ _ _ => dC + dD * d, rhsBridge) ]
                                    refine Base97Sound.leafDual_strict_neg hbal hbool hmono hmax auxCuts hbp ?_ ?_ ?_ ?_ hleaf
                                    · intro cut hcut c d a b y
                                      simp only [auxCuts, List.mem_cons, List.not_mem_nil, or_false] at hcut
                                      rcases hcut with rfl | rfl | rfl | rfl | rfl | rfl
                                      · exact evalFourierListReal_sm_reflect bp fTable lf.base.fourier c d a b y
                                      · simp only [abs_neg]
                                      · dsimp only; congr 1; apply List.map_congr_left; intro u _; exact lorenzCutPolyReal_reflect _ u a b
                                      · exact evalExpYListReal_reflect lf.expY y
                                      · exact evalErfLinListReal_reflect bp lf.erfLin c a y
                                      · rfl
                                    · intro cut hcut
                                      simp only [auxCuts, List.mem_cons, List.not_mem_nil, or_false] at hcut
                                      rcases hcut with rfl | rfl | rfl | rfl | rfl | rfl
                                      · exact hEF
                                      · exact hEEp
                                      · exact hELo
                                      · exact hEEx
                                      · exact hEEf
                                      · dsimp only
                                        rw [E_add, E_const, E_smul]
                                        change dC + dD * S.β ≤ dC + max (dD * ratReal bp.bLo) (dD * ratReal bp.bHi)
                                        rcases le_total 0 dD with hd0 | hd0
                                        · exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hbpS.hb_hi hd0).trans (le_max_right _ _))
                                        · exact add_le_add le_rfl ((mul_le_mul_of_nonpos_left hbpS.hb_lo hd0).trans (le_max_left _ _))
                                    · simp only [auxCuts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                                      linarith
                                    · intro c d a b y hcd hab hb hy
                                      simp only [auxCuts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                                      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                      · have hp := hPosM1 a b y hab hb hy
                                        unfold smoothLeafDualExprReal at hp; simp only [SrcState.cReal, SrcState.dReal] at hp
                                        have hdC : ΔM1 ≤ dC := (le_max_left _ _).trans (le_max_right _ _)
                                        linarith
                                      · have hp := hPos0 a b y hab hb hy
                                        unfold smoothLeafDualExprReal at hp; simp only [SrcState.cReal, SrcState.dReal] at hp
                                        have hdCD : dC + dD * 1 = Δ0 := by dsimp only [dD]; ring
                                        linarith
                                      · have hp := hPosP1 a b y hab hb hy
                                        unfold smoothLeafDualExprReal at hp; simp only [SrcState.cReal, SrcState.dReal] at hp
                                        have hdC : ΔP1 ≤ dC := (le_max_right _ _).trans (le_max_right _ _)
                                        linarith

/-- **Master Smooth Leaf Soundness Theorem (Pointwise Lorenz Corollary `checkSmoothLeaf_sound`)**! -/
theorem checkSmoothLeaf_sound {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    {lf : SmoothLeafData} {tM1 t0 tP1 : Poly3DSpec × PanelCert3D}
    {panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)} {nPanels : ℕ}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    (hlor : ∀ u ∈ lf.base.lorenz, LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u)
    (htM1 : checkTail3D tM1.1 = true ∧ checkPanel3D tM1.1 tM1.2 = true)
    (ht0  : checkTail3D t0.1 = true ∧ checkPanel3D t0.1 t0.2 = true)
    (htP1 : checkTail3D tP1.1 = true ∧ checkPanel3D tP1.1 tP1.2 = true)
    (hpanAll : panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true)
    (hleaf : (checkSmoothLeaf fTable allow1 allow2 lf tM1 t0 tP1 panels nPanels).1 = true) :
    SmoothLeafCertified allow1 allow2 lf ∧
    (checkSmoothLeaf fTable allow1 allow2 lf tM1 t0 tP1 panels nPanels).2.all
      (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true :=
  checkSmoothLeaf_sound_list hfTable (lorenzListValid_of_pointwise hlor) htM1 ht0 htP1 hpanAll hleaf

private lemma checkSmoothShardAgainstLowBeta_cons (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (nPanels : ℕ) (lf : SmoothLeafData) (lfs : List SmoothLeafData)
    (id1 id2 id3 : ℕ) (c1 c2 c3 : ℤ) (s1 s2 s3 : Poly3DSpec) (tc1 tc2 tc3 : PanelCert3D)
    (ts panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)) {okL : Bool}
    {restPanels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)}
    (hcl : checkSmoothLeaf fTable allow1 allow2 lf (s1, tc1) (s2, tc2) (s3, tc3) panels nPanels = (okL, restPanels)) :
    checkSmoothShardAgainstLowBeta fTable allow1 allow2 nPanels (lf :: lfs)
        ((id1, c1, s1, tc1) :: (id2, c2, s2, tc2) :: (id3, c3, s3, tc3) :: ts) panels =
      let hdr := LeafPolyBridge.band (Nat.beq lf.base.lid id1)
        (LeafPolyBridge.band (Nat.beq lf.base.lid id2)
        (LeafPolyBridge.band (Nat.beq lf.base.lid id3)
        (LeafPolyBridge.band (YuQ9.Cert.intBeq c1 (-1))
        (LeafPolyBridge.band (YuQ9.Cert.intBeq c2 0) (YuQ9.Cert.intBeq c3 1)))))
      if LeafPolyBridge.bnot hdr then false
      else if LeafPolyBridge.bnot okL then false
      else checkSmoothShardAgainstLowBeta fTable allow1 allow2 nPanels lfs ts restPanels := by
  conv_lhs => unfold checkSmoothShardAgainstLowBeta
  extract_lets hdr
  rw [hcl]

/-- Lockstep smooth shard soundness (leaf-sum Lorenz version) against `LowBeta.{tailEntries, panelEntries}`! -/
theorem checkSmoothShardAgainstLowBeta_sound_list {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    {nPanels : ℕ} (hfTable : ∀ e ∈ fTable, FourierCutValid e) :
    ∀ {lfs : List SmoothLeafData}
      {tails panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)},
      (∀ lf ∈ lfs,
        LorenzListValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal lf.base.lorenz) →
      checkSmoothShardAgainstLowBeta fTable allow1 allow2 nPanels lfs tails panels = true →
      tails.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true →
      panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true →
      ∀ lf ∈ lfs, SmoothLeafCertified allow1 allow2 lf := by
  intro lfs; induction lfs with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | cons lf lfs ih =>
    intro tails panels hlor hchk htails hpanels x hx
    cases tails with
    | nil => simp [checkSmoothShardAgainstLowBeta] at hchk
    | cons e1 t1 =>
      cases t1 with
      | nil => simp [checkSmoothShardAgainstLowBeta] at hchk
      | cons e2 t2 =>
        cases t2 with
        | nil => simp [checkSmoothShardAgainstLowBeta] at hchk
        | cons e3 ts =>
          rcases e1 with ⟨id1, c1, s1, tc1⟩
          rcases e2 with ⟨id2, c2, s2, tc2⟩
          rcases e3 with ⟨id3, c3, s3, tc3⟩
          have step : ∀ {okL : Bool} {restPanels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)},
              checkSmoothLeaf fTable allow1 allow2 lf (s1, tc1) (s2, tc2) (s3, tc3) panels nPanels = (okL, restPanels) →
              SmoothLeafCertified allow1 allow2 x := by
            intro okL restPanels hcl
            rw [checkSmoothShardAgainstLowBeta_cons fTable allow1 allow2 nPanels lf lfs
                id1 id2 id3 c1 c2 c3 s1 s2 s3 tc1 tc2 tc3 ts panels hcl] at hchk
            dsimp only at hchk
            cases hhdr : LeafPolyBridge.band (Nat.beq lf.base.lid id1)
                (LeafPolyBridge.band (Nat.beq lf.base.lid id2)
                (LeafPolyBridge.band (Nat.beq lf.base.lid id3)
                (LeafPolyBridge.band (YuQ9.Cert.intBeq c1 (-1))
                (LeafPolyBridge.band (YuQ9.Cert.intBeq c2 0) (YuQ9.Cert.intBeq c3 1)))))
            · rw [hhdr, LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hchk; cases hchk
            · rw [hhdr, LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hchk
              cases okL
              · rw [LeafPolyBridge.bnot, hbsel_false_s, if_pos rfl] at hchk; cases hchk
              · rw [LeafPolyBridge.bnot, hbsel_true_s, if_neg (by decide)] at hchk
                simp only [List.all_cons, Bool.and_eq_true] at htails
                obtain ⟨⟨ht1, hp1⟩, ⟨ht2, hp2⟩, ⟨ht3, hp3⟩, htsRest⟩ := htails
                have hcl1 : (checkSmoothLeaf fTable allow1 allow2 lf (s1, tc1) (s2, tc2) (s3, tc3) panels nPanels).1 = true := by
                  rw [hcl]
                obtain ⟨hcert, hrestP⟩ := checkSmoothLeaf_sound_list (tM1 := (s1, tc1)) (t0 := (s2, tc2)) (tP1 := (s3, tc3))
                  hfTable (hlor lf (List.mem_cons_self ..)) ⟨ht1, hp1⟩ ⟨ht2, hp2⟩ ⟨ht3, hp3⟩ hpanels hcl1
                have hrestP' : restPanels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by
                  rw [hcl] at hrestP; exact hrestP
                rcases List.mem_cons.mp hx with rfl | hx'
                · intro N g i₀ r; exact hcert
                · intro N g i₀ r; exact ih (fun y hy => hlor y (List.mem_cons_of_mem _ hy)) hchk htsRest hrestP' x hx'
          intro N g i₀ r; exact step Prod.mk.eta.symm

/-- Lockstep smooth shard soundness against `LowBeta.{tailEntries, panelEntries}`! -/
theorem checkSmoothShardAgainstLowBeta_sound {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    {nPanels : ℕ} (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {lfs : List SmoothLeafData}
    {tails panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)}
    (hlor : ∀ lf ∈ lfs, ∀ u ∈ lf.base.lorenz,
      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u)
    (hchk : checkSmoothShardAgainstLowBeta fTable allow1 allow2 nPanels lfs tails panels = true)
    (htails : tails.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true)
    (hpanels : panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true) :
    ∀ lf ∈ lfs, SmoothLeafCertified allow1 allow2 lf :=
  checkSmoothShardAgainstLowBeta_sound_list hfTable
    (fun lf hlf => lorenzListValid_of_pointwise (hlor lf hlf)) hchk htails hpanels

theorem smoothShard_step_lorenzList {fTable : List FourierCutEntry} {nPanels : ℕ}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List SmoothLeafData} {rest : List (List SmoothLeafData)}
    {tails panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)}
    (hbr : checkSmoothShardAgainstLowBeta fTable true true nPanels sh tails panels = true)
    (ht : tails.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true)
    (hp : panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true)
    (htail : (∀ s ∈ rest, ∀ lf ∈ s,
      LorenzListValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal lf.base.lorenz) →
      ∀ s ∈ rest, ∀ lf ∈ s, SmoothLeafCertified true true lf) :
    (∀ s ∈ sh :: rest, ∀ lf ∈ s,
      LorenzListValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal lf.base.lorenz) →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, SmoothLeafCertified true true lf := by
  intro hlor s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkSmoothShardAgainstLowBeta_sound_list hfTable (hlor s (List.mem_cons_self ..)) hbr ht hp
  · exact htail (fun s' hs'' => hlor s' (List.mem_cons_of_mem _ hs'')) s hs'

theorem smoothShardNoLorenz_sound {lfs : List SmoothLeafData} (h : smoothShardNoLorenz lfs = true) :
    ∀ lf ∈ lfs, lf.base.lorenz = [] := by
  intro lf hlf
  have h1 := List.all_eq_true.mp h lf hlf
  cases hl : lf.base.lorenz with
  | nil => rfl
  | cons _ _ => rw [hl] at h1; cases h1

theorem smoothShard_step_noLorenz {fTable : List FourierCutEntry} {nPanels : ℕ}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List SmoothLeafData} {rest : List (List SmoothLeafData)}
    {tails panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)}
    (hbr : checkSmoothShardAgainstLowBeta fTable true true nPanels sh tails panels = true)
    (ht : tails.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true)
    (hp : panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true)
    (htail : rest.all smoothShardNoLorenz = true → ∀ s ∈ rest, ∀ lf ∈ s, SmoothLeafCertified true true lf) :
    (sh :: rest).all smoothShardNoLorenz = true →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, SmoothLeafCertified true true lf := by
  intro hnl s hs
  simp only [List.all_cons, Bool.and_eq_true] at hnl
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkSmoothShardAgainstLowBeta_sound hfTable
      (fun lf hlf u hu => by rw [smoothShardNoLorenz_sound hnl.1 lf hlf] at hu; cases hu) hbr ht hp
  · exact htail hnl.2 s hs'

theorem smoothShard_step_lorenz {fTable : List FourierCutEntry} {nPanels : ℕ}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List SmoothLeafData} {rest : List (List SmoothLeafData)}
    {tails panels : List (ℕ × ℤ × Poly3DSpec × PanelCert3D)}
    (hbr : checkSmoothShardAgainstLowBeta fTable true true nPanels sh tails panels = true)
    (ht : tails.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true)
    (hp : panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true)
    (htail : (∀ s ∈ rest, ∀ lf ∈ s, ∀ u ∈ lf.base.lorenz,
      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u) →
      ∀ s ∈ rest, ∀ lf ∈ s, SmoothLeafCertified true true lf) :
    (∀ s ∈ sh :: rest, ∀ lf ∈ s, ∀ u ∈ lf.base.lorenz,
      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u) →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, SmoothLeafCertified true true lf := by
  intro hlor s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkSmoothShardAgainstLowBeta_sound hfTable (hlor s (List.mem_cons_self ..)) hbr ht hp
  · exact htail (fun s' hs'' => hlor s' (List.mem_cons_of_mem _ hs'')) s hs'

private lemma boxEq_sound_sm {b1 b2 : Box3D} (h : boxEq b1 b2 = true) {r β v : ℝ}
    (hm : MemBox3D b1 r β v) : MemBox3D b2 r β v := by
  unfold boxEq at h
  obtain ⟨h1, r1⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨h2, r2⟩ := (YuQ9.Cert.band_eq_true _ _).mp r1
  obtain ⟨h3, r3⟩ := (YuQ9.Cert.band_eq_true _ _).mp r2
  obtain ⟨h4, r4⟩ := (YuQ9.Cert.band_eq_true _ _).mp r3
  obtain ⟨h5, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp r4
  exact ⟨(YuQ9.Cert.qEq_sound h1).2.2 ▸ hm.1,
         (YuQ9.Cert.qEq_sound h2).2.2 ▸ hm.2.1,
         (YuQ9.Cert.qEq_sound h3).2.2 ▸ hm.2.2.1,
         (YuQ9.Cert.qEq_sound h4).2.2 ▸ hm.2.2.2.1,
         (YuQ9.Cert.qEq_sound h5).2.2 ▸ hm.2.2.2.2.1,
         (YuQ9.Cert.qEq_sound h6).2.2 ▸ hm.2.2.2.2.2⟩

/-- **Master Unified Interior Slab Theorem (`slabStrict_of_int_slabs`)**:
Turns a slab's contiguous `r`-subslab `RootGrid3D IntLeaf` certificates + certified standard shards +
certified smooth shards + `exclTable` into `SlabStrict domain.rLo.toReal domain.rHi.toReal`! -/
theorem slabStrict_of_int_slabs
    {domain : Box3D} {subSlabs : List Interval1Q}
    {exclTable : List FourierExclEntry}
    {stdShards : List (List CertLeafData)}
    {smoothShards : List (List SmoothLeafData)}
    (hbLo : domain.bLo.toReal = 0) (hbHi : domain.bHi.toReal = 15 / 16)
    (hvLo : domain.vLo.toReal = 0) (hvHi : domain.vHi.toReal = 29 / 32)
    (hCover : checkIntervals1D domain.rLo domain.rHi subSlabs = true)
    (hSubGrids : ∀ iv ∈ subSlabs, ∃ g : RootGrid3D IntLeaf,
      checkRootGrid3D (checkIntLeaf true true exclTable stdShards smoothShards)
        ⟨iv.lo, iv.hi, domain.bLo, domain.bHi, domain.vLo, domain.vHi⟩ g = true)
    (hExclTable : ∀ e ∈ exclTable, FourierExclValid e)
    (hStdCert : ∀ sh ∈ stdShards, ∀ lf ∈ sh, LeafCertified true true lf)
    (hSmoothCert : ∀ sh ∈ smoothShards, ∀ lf ∈ sh, SmoothLeafCertified true true lf) :
    SlabStrict domain.rLo.toReal domain.rHi.toReal := by
  intro N g i₀ ρ hbal hB hmono hmax ⟨hβ_lo, hβ_hi⟩ ⟨hv_lo, hv_hi⟩ ⟨hW_lo, hW_hi⟩ hρ_lo hρ_hi
  have hmem : MemBox3D domain ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) :=
    ⟨hρ_lo, hρ_hi, by rw [hbLo]; exact hβ_lo, by rw [hbHi]; exact hβ_hi,
     by rw [hvLo]; exact hv_lo, by rw [hvHi]; exact hv_hi⟩
  have hW_eq : QStab.fc g {i₀} ^ 2 + (QStab.W1 g - QStab.fc g {i₀} ^ 2) = QStab.W1 g := by ring
  set S := sectionLawOfFin hbal hB hmono hmax
  set FS := fourierSectionOfFin hbal hB hmono hmax
  have hSβ : S.β = QStab.fc g {i₀} := sectionLawOfFin_β hbal hB hmono hmax
  have hSv : S.v = QStab.W1 g - QStab.fc g {i₀} ^ 2 := by
    have := sectionLawOfFin_W1 hbal hB hmono hmax; rw [hSβ] at this; linarith
  have hleaf : ∀ (box : Box3D) (lf : IntLeaf),
      checkIntLeaf true true exclTable stdShards smoothShards box lf = true →
      ∀ r β v, MemBox3D box r β v →
        β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
        YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
    intro box lf hok r β v hbm hβ hv
    subst hβ; subst hv
    cases lf with
    | exclNonFourier =>
      unfold checkIntLeaf at hok; dsimp only at hok
      have hbp_valid : (boxToParams box true true).valid = true := by
        unfold Base97Eval.exclAnyOK at hok
        rcases Iff.mp YuHalf.Cert.bor_eq_true_iff hok with h1 | h1
        · exact (Iff.mp YuHalf.Cert.band_eq_true_iff h1).1
        · rcases Iff.mp YuHalf.Cert.bor_eq_true_iff h1 with h2 | h2
          · exact (Iff.mp YuHalf.Cert.band_eq_true_iff h2).1
          · rcases Iff.mp YuHalf.Cert.bor_eq_true_iff h2 with h3 | h3
            · exact (Iff.mp YuHalf.Cert.band_eq_true_iff h3).1
            · rcases Iff.mp YuHalf.Cert.bor_eq_true_iff h3 with h4 | h4
              · exact (Iff.mp YuHalf.Cert.band_eq_true_iff h4).1
              · exact (Iff.mp YuHalf.Cert.band_eq_true_iff h4).1
      have hbp : (boxToParams box true true).Sound r S.β S.v := by
        rw [hSβ, hSv]
        exact BoxParams.mkExact_sound hbp_valid hbm.1 hbm.2.1 hbm.2.2.1 hbm.2.2.2.1
          hbm.2.2.2.2.1 hbm.2.2.2.2.2 (fun _ => by rw [hW_eq]; exact hW_hi) (fun _ => by rw [hW_eq]; exact hW_lo)
      exact False.elim (Base97Sound.exclAnyOK_sound S hbp hok)
    | exclFourier idx =>
      unfold checkIntLeaf at hok; dsimp only at hok
      cases hget : LeafPolyBridge.listGet? exclTable idx with
      | none => rw [hget] at hok; cases hok
      | some e =>
        rw [hget] at hok; dsimp only at hok
        obtain ⟨_, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
        obtain ⟨hbLo', h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
        obtain ⟨hbHi', h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
        obtain ⟨hvLo', hvHi'⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
        have hqEqR : ∀ x y, Base97Eval.qEq x y = true → ratReal x = ratReal y := fun x y hq => by
          unfold Base97Eval.qEq at hq
          obtain ⟨hx, hq'⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hq
          obtain ⟨hy, _⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hq'
          exact (Base97Sound.qEq_iff hx hy).mp hq
        have hFSβ : FS.β = QStab.fc g {i₀} := hSβ
        have hFSv : FS.v = QStab.W1 g - QStab.fc g {i₀} ^ 2 := hSv
        exact False.elim (hExclTable e (LeafPolyBridge.listGet?_mem_sm hget) FS
          (by rw [hqEqR _ _ hbLo', hFSβ]; exact hbm.2.2.1)
          (by rw [hqEqR _ _ hbHi', hFSβ]; exact hbm.2.2.2.1)
          (by rw [hqEqR _ _ hvLo', hFSv]; exact hbm.2.2.2.2.1)
          (by rw [hqEqR _ _ hvHi', hFSv]; exact hbm.2.2.2.2.2))
    | cert shardIdx localIdx =>
      unfold checkIntLeaf at hok; dsimp only at hok
      cases hs : LeafPolyBridge.listGet? stdShards shardIdx with
      | none => rw [hs] at hok; cases hok
      | some sh =>
        rw [hs] at hok; dsimp only at hok
        cases hl : LeafPolyBridge.listGet? sh localIdx with
        | none => rw [hl] at hok; cases hok
        | some cLeaf =>
          rw [hl] at hok; dsimp only at hok
          exact hStdCert sh (LeafPolyBridge.listGet?_mem_sm hs) cLeaf (LeafPolyBridge.listGet?_mem_sm hl)
            hbal hB hmono hmax (boxEq_sound_sm hok hbm) (fun _ => hW_hi) (fun _ => hW_lo)
    | smooth shardIdx localIdx =>
      unfold checkIntLeaf at hok; dsimp only at hok
      cases hs : LeafPolyBridge.listGet? smoothShards shardIdx with
      | none => rw [hs] at hok; cases hok
      | some sh =>
        rw [hs] at hok; dsimp only at hok
        cases hl : LeafPolyBridge.listGet? sh localIdx with
        | none => rw [hl] at hok; cases hok
        | some sLeaf =>
          rw [hl] at hok; dsimp only at hok
          exact hSmoothCert sh (LeafPolyBridge.listGet?_mem_sm hs) sLeaf (LeafPolyBridge.listGet?_mem_sm hl)
            hbal hB hmono hmax (boxEq_sound_sm hok hbm) (fun _ => hW_hi) (fun _ => hW_lo)
  have hcov : ∀ r β v, MemBox3D domain r β v →
      β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
      YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
    refine slabCover3D_sharded hCover ?_
    intro iv hiv
    obtain ⟨grid, hok⟩ := hSubGrids iv hiv
    exact rootGrid3D_sound hleaf hok
  exact hcov ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) hmem rfl rfl

end YuQ9.Interior.SmoothBridge


