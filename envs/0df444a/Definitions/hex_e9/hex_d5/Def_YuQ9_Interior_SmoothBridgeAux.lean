-- Prove2me | Definitions.hex_e9.hex_d5.Def_YuQ9_Interior_SmoothBridgeAux
-- name    : YuQ9_Interior_SmoothBridgeAux
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T17:44:03.34897+00:00
-- url     : https://prove2.me/theorems/e9d53a1e-4043-5a79-8f4a-6fbf4db619b0
-- title:
--   Upstream lift: YuQ9.Interior.SmoothBridgeAux
-- statement:
--   Verbatim lift of the upstream file YuQ9.Interior.SmoothBridgeAux from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Real pointwise `exp_y` dual expression `∑ (wPos - wNeg) * exp(-g * y²)`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_89.hex_ea.Def_QStab_Cert_NatRatCore
import Definitions.hex_82.hex_26.Def_QStab_Cert_Pair_JetSound
import Definitions.hex_51.hex_f2.Def_QStab_Stage2_Cont_Cert_CheckerSound
import Definitions.hex_a3.hex_54.Def_YuQ9_Interior_SlabSoundCore
import Definitions.hex_b3.hex_b3.Def_YuQ9_Interior_SmoothBridgeEvalB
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
import Mathlib.Data.Finset.Defs


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Interior.SmoothBridgeAux`: Expectation & Base Dual Soundness Helpers for Smooth Leaves

Provides clean, zero-`sorry` soundness lemmas for:
1. `buildBaseDualAcc_sound` (`-YuQ9.Base97.BernsteinUr.sectionObjF9 + eqs + Base97 + fourier` base dual polynomial),
2. `foldFourierRhs_sound_sm`, `foldEp3Rhs_sound_sm`, `foldLorenzRhs_sound_sm`,
3. `foldExpYRhs_sound` (from `Base97Sound.{expYUpperBall_sound, expYLowerBall_sound}`),
4. `foldErfLinRhs_sound` (from `Base97Sound.erfLinErrBall_sound`).
-/

set_option autoImplicit false

namespace YuQ9.Interior.SmoothBridge

open Finset YuHalf.Cert QStab YuQ9.Cert YuQ9.Cert.Base97Eval YuQ9.Cert.Base97Sound
open YuQ9.Cert.Poly3D YuQ9.Cert.LeafPolyBridge YuQ9.Base97 YuQ9.Fourier YuQ9.Tails

/-! ## 1. Real Evaluators for Smooth Cuts (`exp_y`, `erf_lin`) & Reflection Invariance -/

/-- Real pointwise `exp_y` dual expression `∑ (wPos - wNeg) * exp(-g * y²)`. -/
noncomputable def evalExpYListReal : List ExpYUse → ℝ → ℝ
  | [], _ => 0
  | u :: rest, y =>
    (ratReal u.wPos - ratReal u.wNeg) * Real.exp (-(ratReal u.g * y ^ 2)) +
      evalExpYListReal rest y

lemma evalExpYListReal_reflect : ∀ (es : List ExpYUse) (y : ℝ),
    evalExpYListReal es (-y) = evalExpYListReal es y
  | [], _ => rfl
  | u :: rest, y => by
    unfold evalExpYListReal
    rw [neg_sq, evalExpYListReal_reflect rest y]

/-- Real pointwise `erf_lin` dual expression `∑ (wPos - wNeg) * (a * erf(β₀ y) - c * erf(β_* y))`. -/
noncomputable def evalErfLinListReal (bp : BoxParams) : List ErfLinUse → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | u :: rest, c, a, y =>
    let βst := betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi)
      (ratReal bp.vLo) (ratReal bp.vHi)
    (ratReal u.wPos - ratReal u.wNeg) * (a * erf (ratReal u.beta0 * y) - c * erf (βst * y)) +
      evalErfLinListReal bp rest c a y

lemma erf_neg_eq (x : ℝ) : erf (-x) = -erf x := by
  change erfReal (-x) = -erfReal x
  unfold erfReal
  rw [erfIntReal_neg]; ring

lemma evalErfLinListReal_reflect (bp : BoxParams) :
    ∀ (es : List ErfLinUse) (c a y : ℝ),
      evalErfLinListReal bp es (-c) (-a) (-y) = evalErfLinListReal bp es c a y
  | [], _, _, _ => rfl
  | u :: rest, c, a, y => by
    unfold evalErfLinListReal
    dsimp only
    rw [show ratReal u.beta0 * -y = -(ratReal u.beta0 * y) by ring,
        show betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi)
          (ratReal bp.vLo) (ratReal bp.vHi) * -y =
          -(betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi)
            (ratReal bp.vLo) (ratReal bp.vHi) * y) by ring,
        erf_neg_eq, erf_neg_eq, evalErfLinListReal_reflect bp rest c a y]
    ring

/-! ## 2. Expectation RHS Soundness for `exp_y` and `erf_lin` -/

private lemma hbsel_true' {α : Type} (t e : α) : LeafPolyBridge.bsel true t e = t := rfl
private lemma hbsel_false' {α : Type} (t e : α) : LeafPolyBridge.bsel false t e = e := rfl

lemma foldExpYRhs_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (es : List ExpYUse) (accB : B) (accR : ℝ),
      Bmem accB accR →
      (foldExpYRhs bp es accB).1 = true →
      (∀ u ∈ es, 0 < ratReal u.g ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg ∧
        Base97Eval.qValid u.g = true ∧ Base97Eval.qValid u.wPos = true ∧ Base97Eval.qValid u.wNeg = true) ∧
      ∃ rhsR : ℝ,
        E (fun z => evalExpYListReal es (S.Y z)) ≤ rhsR ∧
        Bmem (foldExpYRhs bp es accB).2 (accR + rhsR)
  | [], accB, accR, hacc, _ =>
    ⟨(fun _ h => nomatch h), 0, by simp [evalExpYListReal, E_const], by simpa [foldExpYRhs] using hacc⟩
  | u :: rest, accB, accR, hacc, hok => by
    unfold foldExpYRhs at hok ⊢
    dsimp only at hok ⊢
    cases hok1 : LeafPolyBridge.band (Base97Eval.qLt (0, 1) u.g)
        (LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.wPos) (Base97Eval.qLe (0, 1) u.wNeg))
    · rw [hok1, LeafPolyBridge.bnot, hbsel_false', if_pos rfl] at hok; cases hok
    · rw [hok1] at hok; rw [LeafPolyBridge.bnot, hbsel_true', if_neg (by decide)] at hok ⊢
      obtain ⟨hglt, hw12⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok1
      obtain ⟨hwp_le, hwn_le⟩ := (YuQ9.Cert.band_eq_true _ _).mp hw12
      have hg_pos : 0 < ratReal u.g := by
        have h := (Base97Sound.qLt_sound hglt).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hg_v : Base97Eval.qValid u.g = true := (Base97Sound.qLt_sound hglt).2.1
      have hwp_nn : 0 ≤ ratReal u.wPos := by
        have h := (Base97Sound.qLe_sound hwp_le).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hwp_v : Base97Eval.qValid u.wPos = true := (Base97Sound.qLe_sound hwp_le).2.1
      have hwn_nn : 0 ≤ ratReal u.wNeg := by
        have h := (Base97Sound.qLe_sound hwn_le).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hwn_v : Base97Eval.qValid u.wNeg = true := (Base97Sound.qLe_sound hwn_le).2.1
      set gB := Base97Eval.qToB u.g
      set tPos := LeafPolyBridge.bsel (YuQ9.Cert.intBeq u.wPos.1 0) B.zero
        (B.mul (Base97Eval.qToB u.wPos) (Base97Eval.expYUpperBall gB bp.bHiB bp.vLoB).upperBall)
      set tNeg := LeafPolyBridge.bsel (YuQ9.Cert.intBeq u.wNeg.1 0) B.zero
        (B.mul (Base97Eval.qToB u.wNeg) (Base97Eval.expYLowerBall gB bp.bHiB bp.vLoB bp.vHiB).lowerBall)
      cases hok2 : LeafPolyBridge.band tPos.ok tNeg.ok
      · rw [hok2, LeafPolyBridge.bnot, hbsel_false', if_pos rfl] at hok; cases hok
      · rw [hok2] at hok; rw [LeafPolyBridge.bnot, hbsel_true', if_neg (by decide)] at hok ⊢
        obtain ⟨htPos_ok, htNeg_ok⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok2
        have hα_le : ∀ j, |S.ai j| ≤ ratReal bp.bHi := fun j => (S.hc_fc_le j).trans hbp.hb_hi
        have hPos : ∃ rP : ℝ,
            ratReal u.wPos * E (fun z => Real.exp (-(ratReal u.g * S.Y z ^ 2))) ≤ rP ∧ Bmem tPos rP := by
          dsimp only [tPos] at htPos_ok ⊢
          cases hz : YuQ9.Cert.intBeq u.wPos.1 0
          · simp only [hz, hbsel_false'] at htPos_ok
            simp only [hbsel_false']
            have hub_ok : (Base97Eval.expYUpperBall gB bp.bHiB bp.vLoB).ok = true := by
              have h1 := ((Base97Sound.mul_ok_iff _ _).mp htPos_ok).2
              rwa [(B.upperBall_spec _).1] at h1
            have hE := Base97Sound.expYUpperBall_sound S.ai (Bmem_qToB u.g) hbp.bHiB_ok hbp.vLoB_ok
              hbp.hv_lo hα_le hub_ok
            refine ⟨ratReal u.wPos * (Base97Eval.expYUpperBall gB bp.bHiB bp.vLoB).ubOf,
              mul_le_mul_of_nonneg_left hE hwp_nn,
              Bmem_mul (Bmem_qToB u.wPos) (Bmem_upperBall_ubOf _)⟩
          · simp only [hbsel_true']
            have h0 : u.wPos.1 = 0 := (YuQ9.Cert.intBeq_iff _ _).mp hz
            have hwr : ratReal u.wPos = 0 := by unfold ratReal; rw [h0]; simp
            exact ⟨0, by rw [hwr, zero_mul], Bmem_zero⟩
        have hNeg : ∃ rN : ℝ,
            rN ≤ ratReal u.wNeg * E (fun z => Real.exp (-(ratReal u.g * S.Y z ^ 2))) ∧ Bmem tNeg rN := by
          dsimp only [tNeg] at htNeg_ok ⊢
          cases hz : YuQ9.Cert.intBeq u.wNeg.1 0
          · simp only [hz, hbsel_false'] at htNeg_ok
            simp only [hbsel_false']
            have hlb_ok : (Base97Eval.expYLowerBall gB bp.bHiB bp.vLoB bp.vHiB).ok = true := by
              have h1 := ((Base97Sound.mul_ok_iff _ _).mp htNeg_ok).2
              rwa [(B.lowerBall_spec _).1] at h1
            have hE := Base97Sound.expYLowerBall_sound S.ai (Bmem_qToB u.g) hbp.bHiB_ok hbp.vLoB_ok hbp.vHiB_ok
              hbp.hv_lo hbp.hv_hi hα_le hlb_ok
            refine ⟨ratReal u.wNeg * (Base97Eval.expYLowerBall gB bp.bHiB bp.vLoB bp.vHiB).lbOf,
              mul_le_mul_of_nonneg_left hE hwn_nn,
              Bmem_mul (Bmem_qToB u.wNeg) (Bmem_lowerBall_lbOf _)⟩
          · simp only [hbsel_true']
            have h0 : u.wNeg.1 = 0 := (YuQ9.Cert.intBeq_iff _ _).mp hz
            have hwr : ratReal u.wNeg = 0 := by unfold ratReal; rw [h0]; simp
            exact ⟨0, by rw [hwr, zero_mul], Bmem_zero⟩
        obtain ⟨rP, hrP_le, hBrP⟩ := hPos
        obtain ⟨rN, hrN_le, hBrN⟩ := hNeg
        have hB1 : Bmem (B.add accB (B.sub tPos tNeg)) (accR + (rP - rN)) :=
          Bmem_add hacc (Bmem_sub hBrP hBrN)
        obtain ⟨hvalR, rhsRest, hERest, hBRest⟩ := foldExpYRhs_sound S hbp rest _ _ hB1 hok
        refine ⟨fun x hx => ?_, (rP - rN) + rhsRest, ?_, Bmem_rw' hBRest (by ring)⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hg_pos, hwp_nn, hwn_nn, hg_v, hwp_v, hwn_v⟩
          · exact hvalR x hx'
        · have hrew : (fun z => evalExpYListReal (u :: rest) (S.Y z)) =
              fun z => (ratReal u.wPos - ratReal u.wNeg) * Real.exp (-(ratReal u.g * S.Y z ^ 2)) +
                evalExpYListReal rest (S.Y z) := rfl
          rw [hrew, E_add, E_smul]
          have h1 : (ratReal u.wPos - ratReal u.wNeg) * E (fun z => Real.exp (-(ratReal u.g * S.Y z ^ 2))) ≤ rP - rN := by
            linarith
          exact add_le_add h1 hERest

lemma foldErfLinRhs_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) (nPanels : ℕ) :
    ∀ (es : List ErfLinUse) (accB : B) (accR : ℝ),
      Bmem accB accR →
      (foldErfLinRhs bp nPanels es accB).1 = true →
      (∀ u ∈ es, 0 < ratReal u.beta0 ∧ 0 ≤ ratReal u.wPos ∧ 0 ≤ ratReal u.wNeg ∧
        Base97Eval.qValid u.beta0 = true ∧ Base97Eval.qValid u.wPos = true ∧ Base97Eval.qValid u.wNeg = true) ∧
      ∃ rhsR : ℝ,
        E (fun z => evalErfLinListReal bp es (S.c z) (S.a r z) (S.Y z)) ≤ rhsR ∧
        Bmem (foldErfLinRhs bp nPanels es accB).2 (accR + rhsR)
  | [], accB, accR, hacc, _ =>
    ⟨(fun _ h => nomatch h), 0, by simp [evalErfLinListReal, E_const], by simpa [foldErfLinRhs] using hacc⟩
  | u :: rest, accB, accR, hacc, hok => by
    unfold foldErfLinRhs at hok ⊢
    dsimp only at hok ⊢
    cases hok1 : LeafPolyBridge.band (Base97Eval.qLt (0, 1) u.beta0)
        (LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.wPos) (Base97Eval.qLe (0, 1) u.wNeg))
    · rw [hok1, LeafPolyBridge.bnot, hbsel_false', if_pos rfl] at hok; cases hok
    · rw [hok1] at hok; rw [LeafPolyBridge.bnot, hbsel_true', if_neg (by decide)] at hok ⊢
      obtain ⟨hb_lt, hw12⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok1
      obtain ⟨hwp_le, hwn_le⟩ := (YuQ9.Cert.band_eq_true _ _).mp hw12
      have hb_pos : 0 < ratReal u.beta0 := by
        have h := (Base97Sound.qLt_sound hb_lt).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hb_v : Base97Eval.qValid u.beta0 = true := (Base97Sound.qLt_sound hb_lt).2.1
      have hwp_nn : 0 ≤ ratReal u.wPos := by
        have h := (Base97Sound.qLe_sound hwp_le).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hwp_v : Base97Eval.qValid u.wPos = true := (Base97Sound.qLe_sound hwp_le).2.1
      have hwn_nn : 0 ≤ ratReal u.wNeg := by
        have h := (Base97Sound.qLe_sound hwn_le).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hwn_v : Base97Eval.qValid u.wNeg = true := (Base97Sound.qLe_sound hwn_le).2.1
      set rawErr := Base97Eval.erfLinErrBall (Base97Eval.qToB u.beta0)
        bp.rLoB bp.rHiB bp.bLoB bp.bHiB bp.vLoB bp.vHiB (B.ofRat 11 10) nPanels
      set errB := rawErr.upperBall
      cases hok2 : errB.ok
      · rw [hok2, LeafPolyBridge.bnot, hbsel_false', if_pos rfl] at hok; cases hok
      · rw [hok2] at hok; rw [LeafPolyBridge.bnot, hbsel_true', if_neg (by decide)] at hok ⊢
        have hraw_ok : rawErr.ok = true := by rwa [← (B.upperBall_spec rawErr).1]
        have hc2 : E (fun x => S.c x ^ 2) ≤ 1 - ratReal bp.bLo := by
          have h1 : E (fun x => S.c x ^ 2 + S.d x) = 1 := by
            have hfun : (fun x => S.c x ^ 2 + S.d x) = fun _ => (1 : ℝ) := funext S.hcd
            rw [hfun, E_const]
          rw [E_add] at h1
          have hEd : E S.d = S.β := rfl
          linarith [hbp.hb_lo]
        have hu1 : Bmem (B.ofRat 11 10) (11 / 10 : ℝ) := by simpa using Bmem_ofRat 11 10
        have hα_le : ∀ j, |S.ai j| ≤ ratReal bp.bHi := fun j => (S.hc_fc_le j).trans hbp.hb_hi
        have hEabs := Base97Sound.erfLinErrBall_sound S.c S.ai (Bmem_qToB u.beta0)
          hbp.rLoB_ok hbp.rHiB_ok hbp.bLoB_ok hbp.bHiB_ok hbp.vLoB_ok hbp.vHiB_ok hu1
          hbp.hr_lo hbp.hr_hi hc2 hbp.hv_lo hbp.hv_hi hα_le hraw_ok
        have hEabs' : |E (fun x => S.a r x * erf (ratReal u.beta0 * S.Y x) -
            S.c x * erf (betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi)
              (ratReal bp.vLo) (ratReal bp.vHi) * S.Y x))| ≤ rawErr.ubOf := hEabs
        have hB1 : Bmem (B.add accB (B.mul (B.add (Base97Eval.qToB u.wPos) (Base97Eval.qToB u.wNeg)) errB))
            (accR + (ratReal u.wPos + ratReal u.wNeg) * rawErr.ubOf) :=
          Bmem_add hacc (Bmem_mul (Bmem_add (Bmem_qToB u.wPos) (Bmem_qToB u.wNeg)) (Bmem_upperBall_ubOf rawErr))
        obtain ⟨hvalR, rhsRest, hERest, hBRest⟩ := foldErfLinRhs_sound S hbp nPanels rest _ _ hB1 hok
        refine ⟨fun x hx => ?_, (ratReal u.wPos + ratReal u.wNeg) * rawErr.ubOf + rhsRest, ?_, Bmem_rw' hBRest (by ring)⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hb_pos, hwp_nn, hwn_nn, hb_v, hwp_v, hwn_v⟩
          · exact hvalR x hx'
        · have hrew : (fun z => evalErfLinListReal bp (u :: rest) (S.c z) (S.a r z) (S.Y z)) =
              fun z => (ratReal u.wPos - ratReal u.wNeg) *
                (S.a r z * erf (ratReal u.beta0 * S.Y z) -
                 S.c z * erf (betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi)
                   (ratReal bp.vLo) (ratReal bp.vHi) * S.Y z)) +
                evalErfLinListReal bp rest (S.c z) (S.a r z) (S.Y z) := rfl
          rw [hrew, E_add, E_smul]
          have hwabs : |ratReal u.wPos - ratReal u.wNeg| ≤ ratReal u.wPos + ratReal u.wNeg := by
            rw [abs_le]; constructor <;> linarith
          have h1 : (ratReal u.wPos - ratReal u.wNeg) *
              E (fun z => S.a r z * erf (ratReal u.beta0 * S.Y z) -
                S.c z * erf (betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi)
                  (ratReal bp.vLo) (ratReal bp.vHi) * S.Y z)) ≤
              (ratReal u.wPos + ratReal u.wNeg) * rawErr.ubOf := by
            calc _ ≤ |ratReal u.wPos - ratReal u.wNeg| *
                    |E (fun z => S.a r z * erf (ratReal u.beta0 * S.Y z) -
                      S.c z * erf (betaStar (ratReal u.beta0) (ratReal bp.rLo) (ratReal bp.rHi)
                        (ratReal bp.vLo) (ratReal bp.vHi) * S.Y z))| := by
                  rw [← abs_mul]; exact le_abs_self _
              _ ≤ (ratReal u.wPos + ratReal u.wNeg) * rawErr.ubOf :=
                  mul_le_mul hwabs hEabs' (abs_nonneg _) (by linarith)
          exact add_le_add h1 hERest

/-! ## 3. Base Dual Polynomial & Auxiliary Fold Soundness (Zero Modification to `LeafPolyBridge`) -/

private lemma ey4SlopeRP_spec_sm (k : ℕ) :
    (rpToQ (ey4SlopeRP k)).valid = true ∧ (rpToQ (ey4SlopeRP k)).n ≠ 0 ∧ 0 < ratReal (ey4SlopeRP k) := by
  match k with
  | 0 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | 1 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | 2 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | 3 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | _ + 4 =>
    change (⟨7, 2⟩ : QInt).valid = true ∧ (⟨7, 2⟩ : QInt).n ≠ 0 ∧ 0 < ratReal (7, 2)
    exact ⟨rfl, by decide, by unfold ratReal; norm_num⟩

lemma LeafPolyBridge.listGet?_mem_sm {α : Type} : ∀ {l : List α} {i : ℕ} {x : α},
    LeafPolyBridge.listGet? l i = some x → x ∈ l
  | [], _, _, h => by simp [LeafPolyBridge.listGet?] at h
  | _ :: _, 0, _, h => by simp [LeafPolyBridge.listGet?] at h; subst h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (LeafPolyBridge.listGet?_mem_sm h)

private lemma lookupFourierCut_spec_sm {bp : BoxParams} {fTable : List FourierCutEntry}
    {u : FourierRowUse} {e : FourierCutEntry}
    (h : lookupFourierCut bp fTable u = some e) :
    e ∈ fTable ∧ Base97Eval.qLe (0, 1) u.w = true ∧
    ratReal e.bLo = ratReal bp.bLo ∧ ratReal e.bHi = ratReal bp.bHi ∧
    ratReal e.vLo = ratReal bp.vLo ∧ ratReal e.vHi = ratReal bp.vHi ∧
    Base97Eval.qValid e.uGlob = true ∧ Base97Eval.qValid e.gB = true ∧ Base97Eval.qValid e.gV = true ∧
    (u.rowIdx = 98 ∨ u.rowIdx = 115 ∨ u.rowIdx = 116 ∨ u.rowIdx = 117 ∨ (118 ≤ u.rowIdx ∧ u.rowIdx ≤ 132)) ∧
    match fourierRowExpectedObj u.rowIdx with
    | some .w1d => e.obj = .w1d
    | some (.coupled m) => ∃ m', e.obj = .coupled m' ∧ ratReal m' = ratReal m
    | none => False := by
  unfold lookupFourierCut at h
  cases hexp : fourierRowExpectedObj u.rowIdx with
  | none => rw [hexp] at h; cases h
  | some expObj =>
    rw [hexp] at h
    cases hget : LeafPolyBridge.listGet? fTable u.cutIdx with
    | none => rw [hget] at h; cases h
    | some e0 =>
      rw [hget] at h; dsimp only at h
      cases hok : LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.w)
          (LeafPolyBridge.band (Base97Eval.qEq e0.bLo bp.bLo)
          (LeafPolyBridge.band (Base97Eval.qEq e0.bHi bp.bHi)
          (LeafPolyBridge.band (Base97Eval.qEq e0.vLo bp.vLo)
          (LeafPolyBridge.band (Base97Eval.qEq e0.vHi bp.vHi)
          (LeafPolyBridge.band (fourierObjEq e0.obj expObj)
          (LeafPolyBridge.band (Base97Eval.qValid e0.uGlob)
          (LeafPolyBridge.band (Base97Eval.qValid e0.gB) (Base97Eval.qValid e0.gV))))))))
      · rw [hok, hbsel_false'] at h; cases h
      · rw [hok, hbsel_true'] at h
        injection h with heq; subst heq
        obtain ⟨hw, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
        obtain ⟨hbLo, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
        obtain ⟨hbHi, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
        obtain ⟨hvLo, h4⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
        obtain ⟨hvHi, h5⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
        obtain ⟨hobj, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
        obtain ⟨huG, h7⟩ := (YuQ9.Cert.band_eq_true _ _).mp h6
        obtain ⟨hgB, hgV⟩ := (YuQ9.Cert.band_eq_true _ _).mp h7
        have hqEqR : ∀ x y, Base97Eval.qEq x y = true → ratReal x = ratReal y := fun x y hq => by
          unfold Base97Eval.qEq at hq
          obtain ⟨hx, hq'⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hq
          obtain ⟨hy, _⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hq'
          exact (Base97Sound.qEq_iff hx hy).mp hq
        have hidx : u.rowIdx = 98 ∨ u.rowIdx = 115 ∨ u.rowIdx = 116 ∨ u.rowIdx = 117 ∨
            (118 ≤ u.rowIdx ∧ u.rowIdx ≤ 132) := by
          unfold fourierRowExpectedObj at hexp
          split_ifs at hexp with h1' h2' h3'
          · rcases (YuQ9.Cert.bor_eq_true _ _).mp h1' with h98 | h156
            · exact Or.inl (Nat.eq_of_beq_eq_true h98)
            · rcases (YuQ9.Cert.bor_eq_true _ _).mp h156 with h115 | h116
              · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h115))
              · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h116)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h2'))))
          · obtain ⟨ha, hb⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3'
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.ble_eq.mp ha, Nat.ble_eq.mp hb⟩)))
        refine ⟨LeafPolyBridge.listGet?_mem_sm hget, hw,
          hqEqR _ _ hbLo, hqEqR _ _ hbHi, hqEqR _ _ hvLo, hqEqR _ _ hvHi,
          huG, hgB, hgV, hidx, ?_⟩
        cases expObj with
        | w1d =>
          cases he : e0.obj with
          | w1d => rfl
          | coupled _ => rw [he] at hobj; cases hobj
        | coupled m =>
          cases he : e0.obj with
          | w1d => rw [he] at hobj; cases hobj
          | coupled m' =>
            rw [he] at hobj
            exact ⟨m', rfl, hqEqR _ _ hobj⟩

private lemma E_fourierRowPolyReal_le_sm {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v)
    {fTable : List FourierCutEntry} {u : FourierRowUse} {e : FourierCutEntry}
    (hlook : lookupFourierCut bp fTable u = some e) (hvalid : FourierCutValid e) :
    E (fun z => fourierRowPolyReal bp u.rowIdx e (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z)) ≤
      fourierRowRhsReal bp u.rowIdx e := by
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0 : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  have hr01 : ratReal bp.r0 ≤ 1 := hord.1.2.2.2
  obtain ⟨_, _, hbLo, hbHi, hvLo, hvHi, _, _, _, hidx, hobj⟩ := lookupFourierCut_spec_sm hlook
  have hcut := hvalid S (by rw [hbLo]; exact hbp.hb_lo) (by rw [hbHi]; exact hbp.hb_hi)
                        (by rw [hvLo]; exact hbp.hv_lo) (by rw [hvHi]; exact hbp.hv_hi)
  rw [hbLo, hvLo] at hcut
  rcases hidx with h98 | h115 | h116 | h117 | ⟨h118, h132⟩
  · rw [h98] at hobj ⊢
    have heobj : e.obj = .w1d := by
      rw [show fourierRowExpectedObj 98 = some .w1d from rfl] at hobj; exact hobj
    rw [heobj] at hcut
    unfold fourierRowPolyReal fourierRowRhsReal; simp only [↓reduceIte]
    exact (S.row98_tilted hr0 hrr0 hr01 hbp.hb_lo hbp.hb_hi hcut).trans_eq (by ring)
  · rw [h115] at hobj ⊢
    have heobj : e.obj = .w1d := by
      rw [show fourierRowExpectedObj 115 = some .w1d from rfl] at hobj; exact hobj
    rw [heobj] at hcut
    unfold fourierRowPolyReal fourierRowRhsReal; simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hr0_nn : 0 ≤ ratReal bp.r0 := hr0.trans hrr0
    have h1r2 : 0 ≤ 1 - ratReal bp.r0 ^ 2 := by nlinarith
    have hfac : 0 ≤ ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) := by nlinarith [sq_nonneg (ratReal bp.r0)]
    have hβ2 : S.β ^ 2 ≤ (ratReal bp.bLo + ratReal bp.bHi) * S.β - ratReal bp.bLo * ratReal bp.bHi := by
      nlinarith [hbp.hb_lo, hbp.hb_hi]
    have hY2 : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
    have hrew : (fun z => T r S.d z ^ 2 - ratReal bp.r0 ^ 2 * (S.d z * T r S.d z) -
          (1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) * S.d z +
          ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) * (ratReal e.gB * S.d z + ratReal e.gV * S.Y z ^ 2)) =
        fun z => (T r S.d z ^ 2 - ratReal bp.r0 ^ 2 * (S.d z * T r S.d z)) +
          (-(1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) +
            ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) * ratReal e.gB) * S.d z +
          (ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) * ratReal e.gV) * S.Y z ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, hY2]
    change E (fun z => T r S.d z ^ 2 - ratReal bp.r0 ^ 2 * (S.d z * T r S.d z)) +
        (-(1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) +
          ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) * ratReal e.gB) * S.β +
        (ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) * ratReal e.gV) * S.v ≤ _
    have h115 := S.row115_b_sq_sub_r02_db hr0 hrr0 hr01
    nlinarith
  · rw [h116] at hobj ⊢
    have heobj : e.obj = .w1d := by
      rw [show fourierRowExpectedObj 116 = some .w1d from rfl] at hobj; exact hobj
    rw [heobj] at hcut
    unfold fourierRowPolyReal fourierRowRhsReal; simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hr0_nn : 0 ≤ ratReal bp.r0 := hr0.trans hrr0
    have h1r2 : 0 ≤ 1 - ratReal bp.r0 ^ 2 := by nlinarith
    have hfac : 0 ≤ ratReal bp.r0 - ratReal bp.r0 ^ 2 := by nlinarith
    have hβ2 : S.β ^ 2 ≤ (ratReal bp.bLo + ratReal bp.bHi) * S.β - ratReal bp.bLo * ratReal bp.bHi := by
      nlinarith [hbp.hb_lo, hbp.hb_hi]
    have hY2 : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
    have hrew : (fun z => S.d z * T r S.d z - ((1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) +
          ratReal bp.r0 ^ 2) * S.d z +
          (ratReal bp.r0 - ratReal bp.r0 ^ 2) * (ratReal e.gB * S.d z + ratReal e.gV * S.Y z ^ 2)) =
        fun z => S.d z * T r S.d z +
          (-((1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) + ratReal bp.r0 ^ 2) +
            (ratReal bp.r0 - ratReal bp.r0 ^ 2) * ratReal e.gB) * S.d z +
          ((ratReal bp.r0 - ratReal bp.r0 ^ 2) * ratReal e.gV) * S.Y z ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, hY2]
    change E (fun z => S.d z * T r S.d z) +
        (-((1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) + ratReal bp.r0 ^ 2) +
          (ratReal bp.r0 - ratReal bp.r0 ^ 2) * ratReal e.gB) * S.β +
        ((ratReal bp.r0 - ratReal bp.r0 ^ 2) * ratReal e.gV) * S.v ≤ _
    have h116 := S.row116_db hr0 hrr0 hr01
    nlinarith
  · rw [h117] at hobj ⊢
    rw [show fourierRowExpectedObj 117 = some (.coupled (0, 1)) from rfl] at hobj
    obtain ⟨m', hm', hm'r⟩ := hobj
    rw [hm'] at hcut; dsimp only at hcut
    rw [hm'r, show ratReal (0, 1) = 0 by unfold ratReal; norm_num, zero_mul, zero_sub] at hcut
    unfold fourierRowPolyReal fourierRowRhsReal; simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h := S.row117_EY4 (B_lo := ratReal bp.bLo) (V_lo := ratReal bp.vLo) (V_hi := ratReal bp.vHi)
      (g_Bd := ratReal e.gB) (g_Vd := ratReal e.gV) (d0_min := -ratReal e.uGlob)
      hbp.hv_lo hbp.hv_hi (by linarith)
    linarith
  · have hne : u.rowIdx ≠ 98 ∧ u.rowIdx ≠ 115 ∧ u.rowIdx ≠ 116 ∧ u.rowIdx ≠ 117 := by omega
    have hexp : fourierRowExpectedObj u.rowIdx = some (.coupled (ey4SlopeRP ((u.rowIdx - 118) / 3))) := by
      unfold fourierRowExpectedObj
      have hb1 : LeafPolyBridge.bor (Nat.beq u.rowIdx 98)
          (LeafPolyBridge.bor (Nat.beq u.rowIdx 115) (Nat.beq u.rowIdx 116)) = false := by
        simp [LeafPolyBridge.bor, YuQ9.Cert.bor, nat_beq_false' hne.1, nat_beq_false' hne.2.1, nat_beq_false' hne.2.2.1]
      have hb2 : Nat.beq u.rowIdx 117 = false := nat_beq_false' hne.2.2.2
      have hb3 : LeafPolyBridge.band (Nat.ble 118 u.rowIdx) (Nat.ble u.rowIdx 132) = true := by
        rw [LeafPolyBridge.band, YuQ9.Cert.band_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨h118, h132⟩
      simp [hb1, hb2, hb3]
    rw [hexp] at hobj
    obtain ⟨m', hm', hm'r⟩ := hobj
    rw [hm'] at hcut; dsimp only at hcut; rw [hm'r] at hcut
    have hm_pos : 0 < ratReal (ey4SlopeRP ((u.rowIdx - 118) / 3)) := (ey4SlopeRP_spec_sm _).2.2
    unfold fourierRowPolyReal fourierRowRhsReal
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
    split_ifs with h0 h1
    · exact (S.rows118_132_coupled_115 hr0 hrr0 hr01 hm_pos hbp.hb_lo hbp.hb_hi hbp.hv_lo hbp.hv_hi hcut).trans_eq (by ring)
    · exact (S.rows118_132_coupled_98 hr0 hrr0 hr01 hm_pos hbp.hb_lo hbp.hb_hi hbp.hv_lo hbp.hv_hi hcut).trans_eq (by ring)
    · exact (S.rows118_132_coupled_116 hr0 hrr0 hr01 hm_pos hbp.hb_lo hbp.hb_hi hbp.hv_lo hbp.hv_hi hcut).trans_eq (by ring)

private lemma fourierRowExactPoly_sound_sm {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {fTable : List FourierCutEntry} {u : FourierRowUse} {e : FourierCutEntry}
    (hlook : lookupFourierCut bp fTable u = some e) (st : SrcState) :
    (fourierRowExactPoly bp u.rowIdx e st).Sound
      (fun a b y => fourierRowPolyReal bp u.rowIdx e st.cReal st.dReal a b y) := by
  obtain ⟨_, _, hr0v, hbLov, hbHiv, hvLov, hvHiv, _⟩ := boxParams_qValid hbp
  obtain ⟨_, _, _, _, _, _, _, hgBv, hgVv, hidx, _⟩ := lookupFourierCut_spec_sm hlook
  have hgB_qv : (rpToQ e.gB).valid = true := hgBv
  have hgV_qv : (rpToQ e.gV).valid = true := hgVv
  have hdv := srcDQ_valid st; have hdr := srcDQ_toReal st; have hdB := st.Bmem_dB
  have hr02v := qPow_valid hr0v 2; have hr04v := qPow_valid hr02v 2
  have hbSumv := qAddN_valid hbLov hbHiv; have hvSumv := qAddN_valid hvLov hvHiv
  have hmWv := qAddN_valid (qMulN_valid (qSubN_valid QInt.one_valid hr04v) hbSumv) hr04v
  have hmTiltv := qMulN_valid (qSubN_valid QInt.one_valid hr02v) hbSumv
  have hmDbv := qAddN_valid (qMulN_valid (qSubN_valid QInt.one_valid hr02v) hbSumv) hr02v
  have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
  have hr04r : (qPow (qPow (rpToQ bp.r0) 2) 2).toReal = ratReal bp.r0 ^ 4 := by
    rw [qPow_toReal hr02v 2, hr02r]; ring
  have hbSumr : (qAddN (rpToQ bp.bLo) (rpToQ bp.bHi)).toReal = ratReal bp.bLo + ratReal bp.bHi :=
    qAddN_toReal hbLov hbHiv
  have hvSumr : (qAddN (rpToQ bp.vLo) (rpToQ bp.vHi)).toReal = ratReal bp.vLo + ratReal bp.vHi :=
    qAddN_toReal hvLov hvHiv
  have hmWr : (qAddN (qMulN (qSubN QInt.one (qPow (qPow (rpToQ bp.r0) 2) 2))
      (qAddN (rpToQ bp.bLo) (rpToQ bp.bHi))) (qPow (qPow (rpToQ bp.r0) 2) 2)).toReal =
      (1 - ratReal bp.r0 ^ 4) * (ratReal bp.bLo + ratReal bp.bHi) + ratReal bp.r0 ^ 4 := by
    rw [qAddN_toReal (qMulN_valid (qSubN_valid QInt.one_valid hr04v) hbSumv) hr04v,
        qMulN_toReal (qSubN_valid QInt.one_valid hr04v) hbSumv,
        qSubN_toReal QInt.one_valid hr04v, QInt.one_toReal, hr04r, hbSumr]
  have hmTiltr : (qMulN (qSubN QInt.one (qPow (rpToQ bp.r0) 2))
      (qAddN (rpToQ bp.bLo) (rpToQ bp.bHi))).toReal =
      (1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) := by
    rw [qMulN_toReal (qSubN_valid QInt.one_valid hr02v) hbSumv,
        qSubN_toReal QInt.one_valid hr02v, QInt.one_toReal, hr02r, hbSumr]
  have hmDbr : (qAddN (qMulN (qSubN QInt.one (qPow (rpToQ bp.r0) 2))
      (qAddN (rpToQ bp.bLo) (rpToQ bp.bHi))) (qPow (rpToQ bp.r0) 2)).toReal =
      (1 - ratReal bp.r0 ^ 2) * (ratReal bp.bLo + ratReal bp.bHi) + ratReal bp.r0 ^ 2 := by
    rw [qAddN_toReal (qMulN_valid (qSubN_valid QInt.one_valid hr02v) hbSumv) hr02v,
        qMulN_toReal (qSubN_valid QInt.one_valid hr02v) hbSumv,
        qSubN_toReal QInt.one_valid hr02v, QInt.one_toReal, hr02r, hbSumr]
  unfold fourierRowExactPoly fourierRowPolyReal
  rcases hidx with h98 | h115 | h116 | h117 | ⟨h118, _⟩
  · rw [h98]; simp only [Nat.beq_refl, ↓reduceIte]
    have hcv := qSubN_valid hr02v hr04v
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
      Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qAddN_toReal (qNeg_valid hmWv) (qMulN_valid hcv hgB_qv), qNeg_toReal,
      qMulN_toReal hcv hgB_qv, qMulN_toReal hcv hgV_qv, qSubN_toReal hr02v hr04v,
      hmWr, hr02r, hr04r, rpToQ_toReal]; ring
  · rw [h115]; simp only [Nat.beq_refl, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 115 98 = false by rfl]
    have hcv := qMulN_valid hr02v (qSubN_valid QInt.one_valid hr0v)
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
      Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qAddN_toReal (qNeg_valid hmTiltv) (qMulN_valid hcv hgB_qv), qNeg_toReal,
      qMulN_toReal hr02v hdv, qMulN_toReal hcv hgB_qv, qMulN_toReal hcv hgV_qv,
      qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr0v), qSubN_toReal QInt.one_valid hr0v,
      hmTiltr, hr02r, rpToQ_toReal, hdr]; ring
  · rw [h116]; simp only [Nat.beq_refl, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 116 98 = false by rfl, show Nat.beq 116 115 = false by rfl]
    have hcv := qSubN_valid hr0v hr02v
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
      Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qAddN_toReal (qNeg_valid hmDbv) (qMulN_valid hcv hgB_qv), qNeg_toReal,
      qMulN_toReal hcv hgB_qv, qMulN_toReal hcv hgV_qv, qSubN_toReal hr0v hr02v,
      hmDbr, hr02r, rpToQ_toReal, hdr]; ring
  · rw [h117]; simp only [Nat.beq_refl, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 117 98 = false by rfl, show Nat.beq 117 115 = false by rfl, show Nat.beq 117 116 = false by rfl]
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
      Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qAddN_toReal (qMulN_valid (QInt.ofInt_valid _) hvSumv) hgV_qv,
      qMulN_toReal (QInt.ofInt_valid _) hvSumv, QInt.ofInt_toReal, hvSumr, rpToQ_toReal]
    push_cast; ring
  · have hne : u.rowIdx ≠ 98 ∧ u.rowIdx ≠ 115 ∧ u.rowIdx ≠ 116 ∧ u.rowIdx ≠ 117 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, nat_beq_false' hne.1, nat_beq_false' hne.2.1,
      nat_beq_false' hne.2.2.1, nat_beq_false' hne.2.2.2, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hmv, hmne, _⟩ := ey4SlopeRP_spec_sm ((u.rowIdx - 118) / 3)
    have hy2v := qAddN_valid (qMulN_valid (QInt.ofInt_valid (-3)) hvSumv) hgV_qv
    have hy2r : (qAddN (qMulN (QInt.ofInt (-3)) (qAddN (rpToQ bp.vLo) (rpToQ bp.vHi))) (rpToQ e.gV)).toReal =
        -3 * (ratReal bp.vLo + ratReal bp.vHi) + ratReal e.gV := by
      rw [qAddN_toReal (qMulN_valid (QInt.ofInt_valid _) hvSumv) hgV_qv,
          qMulN_toReal (QInt.ofInt_valid _) hvSumv, QInt.ofInt_toReal, hvSumr, rpToQ_toReal]
      push_cast; ring
    have hdiv : Nat.div (Nat.sub u.rowIdx 118) 3 = (u.rowIdx - 118) / 3 := rfl
    have hmod : Nat.mod (Nat.sub u.rowIdx 118) 3 = (u.rowIdx - 118) % 3 := rfl
    by_cases hs0 : (u.rowIdx - 118) % 3 = 0
    · have hs0B : Nat.beq (Nat.mod (Nat.sub u.rowIdx 118) 3) 0 = true := by rw [hmod, hs0]; rfl
      simp only [hs0, hs0B, ↓reduceIte, hdiv]
      have hαv := qDivN_valid (qMulN_valid hr02v (qSubN_valid QInt.one_valid hr0v)) hmne
      have hαr : (qDivN (qMulN (qPow (rpToQ bp.r0) 2) (qSubN QInt.one (rpToQ bp.r0)))
          (rpToQ (ey4SlopeRP ((u.rowIdx - 118) / 3)))).toReal =
          ratReal bp.r0 ^ 2 * (1 - ratReal bp.r0) / ratReal (ey4SlopeRP ((u.rowIdx - 118) / 3)) := by
        rw [qDivN_toReal (qMulN_valid hr02v (qSubN_valid QInt.one_valid hr0v)) hmv hmne,
            qMulN_toReal hr02v (qSubN_valid QInt.one_valid hr0v), qSubN_toReal QInt.one_valid hr0v,
            QInt.one_toReal, hr02r, rpToQ_toReal, rpToQ_toReal]
      refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
        Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
      unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
        qAddN_toReal (qNeg_valid hmTiltv) (qMulN_valid hαv hgB_qv), qNeg_toReal,
        qMulN_toReal hr02v hdv, qMulN_toReal hαv hgB_qv, qMulN_toReal hαv hy2v,
        hmTiltr, hαr, hy2r, hr02r, rpToQ_toReal, hdr]; ring
    · have hs0B : Nat.beq (Nat.mod (Nat.sub u.rowIdx 118) 3) 0 = false := by rw [hmod]; exact nat_beq_false' hs0
      by_cases hs1 : (u.rowIdx - 118) % 3 = 1
      · have hs1B : Nat.beq (Nat.mod (Nat.sub u.rowIdx 118) 3) 1 = true := by rw [hmod, hs1]; rfl
        simp only [hs0B, hs1, hs1B, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, hdiv]
        have hαv := qDivN_valid (qSubN_valid hr02v hr04v) hmne
        have hαr : (qDivN (qSubN (qPow (rpToQ bp.r0) 2) (qPow (qPow (rpToQ bp.r0) 2) 2))
            (rpToQ (ey4SlopeRP ((u.rowIdx - 118) / 3)))).toReal =
            (ratReal bp.r0 ^ 2 - ratReal bp.r0 ^ 4) / ratReal (ey4SlopeRP ((u.rowIdx - 118) / 3)) := by
          rw [qDivN_toReal (qSubN_valid hr02v hr04v) hmv hmne, qSubN_toReal hr02v hr04v, hr02r, hr04r, rpToQ_toReal]
        refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
          Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
        unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
          qAddN_toReal (qNeg_valid hmWv) (qMulN_valid hαv hgB_qv), qNeg_toReal,
          qMulN_toReal hαv hgB_qv, qMulN_toReal hαv hy2v, hmWr, hαr, hy2r, rpToQ_toReal]; ring
      · have hs1B : Nat.beq (Nat.mod (Nat.sub u.rowIdx 118) 3) 1 = false := by rw [hmod]; exact nat_beq_false' hs1
        simp only [hs0, hs0B, hs1, hs1B, ↓reduceIte, Bool.false_eq_true, hdiv]
        have hαv := qDivN_valid (qSubN_valid hr0v hr02v) hmne
        have hαr : (qDivN (qSubN (rpToQ bp.r0) (qPow (rpToQ bp.r0) 2))
            (rpToQ (ey4SlopeRP ((u.rowIdx - 118) / 3)))).toReal =
            (ratReal bp.r0 - ratReal bp.r0 ^ 2) / ratReal (ey4SlopeRP ((u.rowIdx - 118) / 3)) := by
          rw [qDivN_toReal (qSubN_valid hr0v hr02v) hmv hmne, qSubN_toReal hr0v hr02v, hr02r, rpToQ_toReal, rpToQ_toReal]
        refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
          Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
        unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
          qAddN_toReal (qNeg_valid hmDbv) (qMulN_valid hαv hgB_qv), qNeg_toReal,
          qMulN_toReal hαv hgB_qv, qMulN_toReal hαv hy2v, hmDbr, hαr, hy2r, rpToQ_toReal, hdr]; ring

private lemma fourierRowRhsB_Bmem_sm {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {rowIdx : ℕ} {e : FourierCutEntry} :
    Bmem (fourierRowRhsB bp rowIdx e) (fourierRowRhsReal bp rowIdx e) := by
  have hr0 := hbp.r0B_ok; have hr02 := Bmem_sq hr0; have hr04 := Bmem_sq hr02
  have hbP := Bmem_mul hbp.bLoB_ok hbp.bHiB_ok; have hvP := Bmem_mul hbp.vLoB_ok hbp.vHiB_ok
  have hu := Bmem_qToB e.uGlob; have hgB := Bmem_qToB e.gB; have hgV := Bmem_qToB e.gV
  have hsh := Bmem_add (Bmem_mul hgB hbp.bLoB_ok) (Bmem_mul hgV hbp.vLoB_ok)
  have h3v : Bmem (B.mul (B.ofInt (-3)) (B.mul bp.vLoB bp.vHiB)) (-3 * (ratReal bp.vLo * ratReal bp.vHi)) := by
    have h := Bmem_mul (Bmem_ofInt (-3)) hvP
    rwa [show ((-3 : ℤ) : ℝ) * (ratReal bp.vLo * ratReal bp.vHi) = -3 * (ratReal bp.vLo * ratReal bp.vHi) by norm_num] at h
  unfold fourierRowRhsB fourierRowRhsReal
  by_cases h98 : rowIdx = 98
  · subst h98; simp only [Nat.beq_refl, ↓reduceIte]
    exact Bmem_rw' (Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr04) hbP))
      (Bmem_mul (Bmem_sub hr02 hr04) (Bmem_add hu hsh))) (by ring)
  have h98b := nat_beq_false' h98
  by_cases h115 : rowIdx = 115
  · subst h115; simp only [h98, h98b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    exact Bmem_rw' (Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr02) hbP))
      (Bmem_mul (Bmem_mul hr02 (Bmem_sub Bmem_one hr0)) (Bmem_add hu hsh))) (by ring)
  have h115b := nat_beq_false' h115
  by_cases h116 : rowIdx = 116
  · subst h116; simp only [h98, h98b, h115, h115b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    exact Bmem_rw' (Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr02) hbP))
      (Bmem_mul (Bmem_sub hr0 hr02) (Bmem_add hu hsh))) (by ring)
  have h116b := nat_beq_false' h116
  by_cases h117 : rowIdx = 117
  · subst h117; simp only [h98, h98b, h115, h115b, h116, h116b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    exact Bmem_rw' (Bmem_add (Bmem_add h3v hu) hsh) (by ring)
  have h117b := nat_beq_false' h117
  simp only [h98, h98b, h115, h115b, h116, h116b, h117, h117b, ↓reduceIte, Bool.false_eq_true]
  have hmS := Bmem_qToB (ey4SlopeRP ((rowIdx - 118) / 3))
  have hbase : Bmem (B.add (B.add (Base97Eval.qToB e.uGlob) (B.mul (B.ofInt (-3)) (B.mul bp.vLoB bp.vHiB)))
      (B.add (B.mul (Base97Eval.qToB e.gB) bp.bLoB) (B.mul (Base97Eval.qToB e.gV) bp.vLoB)))
      (ratReal e.uGlob - 3 * ratReal bp.vLo * ratReal bp.vHi + (ratReal e.gB * ratReal bp.bLo + ratReal e.gV * ratReal bp.vLo)) :=
    Bmem_rw' (Bmem_add (Bmem_add hu h3v) hsh) (by ring)
  have hdiv : Nat.div (Nat.sub rowIdx 118) 3 = (rowIdx - 118) / 3 := rfl
  have hmod : Nat.mod (Nat.sub rowIdx 118) 3 = (rowIdx - 118) % 3 := rfl
  by_cases hs0 : (rowIdx - 118) % 3 = 0
  · have hs0B : Nat.beq (Nat.mod (Nat.sub rowIdx 118) 3) 0 = true := by rw [hmod, hs0]; rfl
    simp only [hs0, hs0B, ↓reduceIte, hdiv]
    exact Bmem_rw' (Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr02) hbP))
      (Bmem_mul (Bmem_div (Bmem_mul hr02 (Bmem_sub Bmem_one hr0)) hmS) hbase)) (by ring)
  have hs0B : Nat.beq (Nat.mod (Nat.sub rowIdx 118) 3) 0 = false := by rw [hmod]; exact nat_beq_false' hs0
  by_cases hs1 : (rowIdx - 118) % 3 = 1
  · have hs1B : Nat.beq (Nat.mod (Nat.sub rowIdx 118) 3) 1 = true := by rw [hmod, hs1]; rfl
    simp only [hs0B, hs1, hs1B, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, hdiv]
    exact Bmem_rw' (Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr04) hbP))
      (Bmem_mul (Bmem_div (Bmem_sub hr02 hr04) hmS) hbase)) (by ring)
  have hs1B : Nat.beq (Nat.mod (Nat.sub rowIdx 118) 3) 1 = false := by rw [hmod]; exact nat_beq_false' hs1
  simp only [hs0, hs0B, hs1, hs1B, ↓reduceIte, Bool.false_eq_true, hdiv]
  exact Bmem_rw' (Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr02) hbP))
    (Bmem_mul (Bmem_div (Bmem_sub hr0 hr02) hmS) hbase)) (by ring)

noncomputable def evalFourierListReal_sm (bp : BoxParams) (fTable : List FourierCutEntry) :
    List FourierRowUse → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _, _ => 0
  | u :: rest, c, d, a, b, y =>
    match lookupFourierCut bp fTable u with
    | none => 0
    | some e => ratReal u.w * fourierRowPolyReal bp u.rowIdx e c d a b y +
                evalFourierListReal_sm bp fTable rest c d a b y

lemma evalFourierListReal_sm_reflect (bp : BoxParams) (fTable : List FourierCutEntry) :
    ∀ (fs : List FourierRowUse) (c d a b y : ℝ),
      evalFourierListReal_sm bp fTable fs (-c) d (-a) b (-y) =
        evalFourierListReal_sm bp fTable fs c d a b y
  | [], _, _, _, _, _ => rfl
  | u :: rest, c, d, a, b, y => by
    unfold evalFourierListReal_sm
    cases lookupFourierCut bp fTable u with
    | none => rfl
    | some e => dsimp only; rw [fourierRowPolyReal_reflect, evalFourierListReal_sm_reflect bp fTable rest]

private lemma foldEqsExact_sound_sm {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (st : SrcState) :
    ∀ (eqs : List (ℕ × RatPair)) (acc : DualPolyAcc) (P : ℝ → ℝ → ℝ → ℝ),
      acc.Sound P → (foldEqsExact bp st eqs acc).1 = true →
      (foldEqsExact bp st eqs acc).2.Sound
        (fun a b y => P a b y + evalEqListReal eqs (ratReal bp.r0) st.cReal st.dReal a b y)
  | [], acc, P, hacc, _ => by simpa [foldEqsExact, evalEqListReal] using hacc
  | (j, q) :: rest, acc, P, hacc, hok => by
    unfold foldEqsExact at hok ⊢; dsimp only at hok ⊢
    cases hokJ : LeafPolyBridge.band (Nat.ble j 4) (Base97Eval.qValid q)
    · rw [hokJ, LeafPolyBridge.bnot, hbsel_false', if_pos rfl] at hok; cases hok
    · rw [hokJ] at hok; rw [LeafPolyBridge.bnot, hbsel_true', if_neg (by decide)] at hok ⊢
      obtain ⟨hj_b, hqv⟩ := (YuQ9.Cert.band_eq_true _ _).mp hokJ
      have h1 := DualPolyAcc.addScaled_sound (show (rpToQ q).valid = true from hqv)
        (Bmem_qToB q) hacc (eqExactPoly_sound hbp (Nat.ble_eq.mp hj_b) st)
      have h2 := foldEqsExact_sound_sm hbp st rest _ _ h1 hok
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_⟩
      obtain ⟨c0, hc0, heq⟩ := h2.2.2.2.2
      exact ⟨c0, hc0, fun a b y => by rw [← heq a b y]; simp [evalEqListReal, rpToQ_toReal]; ring⟩

private lemma foldRowsExact_sound_sm {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (st : SrcState) :
    ∀ (lam : List (ℕ × RatPair)) (acc : DualPolyAcc) (P : ℝ → ℝ → ℝ → ℝ),
      acc.Sound P → (foldRowsExact bp st lam acc).1 = true →
      (foldRowsExact bp st lam acc).2.Sound
        (fun a b y => P a b y + evalRowListReal bp lam (ratReal bp.r0) st.cReal st.dReal a b y)
  | [], acc, P, hacc, _ => by simpa [foldRowsExact, evalRowListReal] using hacc
  | (idx, q) :: rest, acc, P, hacc, hok => by
    unfold foldRowsExact at hok ⊢; dsimp only at hok ⊢
    cases hokR : LeafPolyBridge.band (Base97Eval.isRowAllowed bp idx) (Base97Eval.qLe (0, 1) q)
    · rw [hokR, LeafPolyBridge.bnot, hbsel_false', if_pos rfl] at hok; cases hok
    · rw [hokR] at hok; rw [LeafPolyBridge.bnot, hbsel_true', if_neg (by decide)] at hok ⊢
      obtain ⟨hallow, hqle⟩ := (YuQ9.Cert.band_eq_true _ _).mp hokR
      have hqv : (rpToQ q).valid = true := (Base97Sound.qLe_sound hqle).2.1
      have h1 := DualPolyAcc.addScaled_sound hqv (Bmem_qToB q) hacc (rowExactPoly_sound st hbp hallow)
      have h2 := foldRowsExact_sound_sm hbp st rest _ _ h1 hok
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_⟩
      obtain ⟨c0, hc0, heq⟩ := h2.2.2.2.2
      exact ⟨c0, hc0, fun a b y => by rw [← heq a b y]; simp [evalRowListReal, rpToQ_toReal]; ring⟩

private lemma foldFourierExact_sound_sm {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (fTable : List FourierCutEntry) (st : SrcState) :
    ∀ (fs : List FourierRowUse) (acc : DualPolyAcc) (P : ℝ → ℝ → ℝ → ℝ),
      acc.Sound P → (foldFourierExact bp fTable st fs acc).1 = true →
      (foldFourierExact bp fTable st fs acc).2.Sound
        (fun a b y => P a b y + evalFourierListReal_sm bp fTable fs st.cReal st.dReal a b y)
  | [], acc, P, hacc, _ => by simpa [foldFourierExact, evalFourierListReal_sm] using hacc
  | u :: rest, acc, P, hacc, hok => by
    unfold foldFourierExact at hok ⊢
    cases hl : lookupFourierCut bp fTable u with
    | none => rw [hl] at hok; cases hok
    | some e =>
      rw [hl] at hok; dsimp only at hok ⊢
      have hwv : (rpToQ u.w).valid = true := (Base97Sound.qLe_sound (lookupFourierCut_spec_sm hl).2.1).2.1
      have h1 := DualPolyAcc.addScaled_sound hwv (Bmem_qToB u.w) hacc (fourierRowExactPoly_sound_sm hbp hl st)
      have h2 := foldFourierExact_sound_sm hbp fTable st rest _ _ h1 hok
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_⟩
      obtain ⟨c0, hc0, heq⟩ := h2.2.2.2.2
      refine ⟨c0, hc0, fun a b y => ?_⟩
      dsimp only at heq ⊢
      rw [← heq a b y]; simp only [evalFourierListReal_sm, hl, rpToQ_toReal]; ring

lemma buildBaseDualAcc_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {fTable : List FourierCutEntry} {lf : CertLeafData} (st : SrcState)
    (hok : (buildBaseDualAcc bp fTable lf st).1 = true) :
    (buildBaseDualAcc bp fTable lf st).2.Sound
      (fun a b y =>
        evalEqListReal lf.eqs (ratReal bp.r0) st.cReal st.dReal a b y +
        evalRowListReal bp lf.lam (ratReal bp.r0) st.cReal st.dReal a b y +
        evalFourierListReal_sm bp fTable lf.fourier st.cReal st.dReal a b y -
        YuQ9.Base97.BernsteinUr.sectionObjF9 a b (ratReal bp.r0)) := by
  unfold buildBaseDualAcc at hok ⊢
  cases hwev : lf.weven with
  | some _ => rw [hwev] at hok; cases hok
  | none =>
    rw [hwev] at hok; dsimp only at hok ⊢
    obtain ⟨_, _, hr0v, _⟩ := boxParams_qValid hbp
    have hinit := negSectionObjF9Poly_sound hr0v
    cases heqs : foldEqsExact bp st lf.eqs (negSectionObjF9Poly (rpToQ bp.r0)) with
    | mk ok1 acc1 =>
      rw [heqs] at hok; cases ok1
      · cases hok
      · dsimp only at hok ⊢
        have hacc1 := foldEqsExact_sound_sm hbp st lf.eqs _ _ hinit (by rw [heqs])
        rw [heqs] at hacc1
        cases hrows : foldRowsExact bp st lf.lam acc1 with
        | mk ok2 acc2 =>
          rw [hrows] at hok; cases ok2
          · cases hok
          · dsimp only at hok ⊢
            have hacc2 := foldRowsExact_sound_sm hbp st lf.lam _ _ hacc1 (by rw [hrows])
            rw [hrows] at hacc2
            cases hf : foldFourierExact bp fTable st lf.fourier acc2 with
            | mk ok3 acc3 =>
              rw [hf] at hok; cases ok3
              · cases hok
              · dsimp only at hok ⊢
                have hacc3 := foldFourierExact_sound_sm hbp fTable st lf.fourier _ _ hacc2 (by rw [hf])
                rw [hf] at hacc3
                refine ⟨hacc3.1, hacc3.2.1, hacc3.2.2.1, hacc3.2.2.2.1, ?_⟩
                obtain ⟨c0, hc0, heq⟩ := hacc3.2.2.2.2
                exact ⟨c0, hc0, fun a b y => by rw [← heq a b y, rpToQ_toReal]; ring⟩

lemma foldFourierRhs_sound_sm {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v)
    {fTable : List FourierCutEntry} (hfTable : ∀ e ∈ fTable, FourierCutValid e) :
    ∀ (fs : List FourierRowUse) (accB : B) (accR : ℝ),
      Bmem accB accR → (foldFourierRhs bp fTable fs accB).1 = true →
      ∃ rhsR : ℝ,
        E (fun z => evalFourierListReal_sm bp fTable fs (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z)) ≤ rhsR ∧
        Bmem (foldFourierRhs bp fTable fs accB).2 (accR + rhsR)
  | [], accB, accR, hacc, _ => ⟨0, by simp [evalFourierListReal_sm, E_const], by simpa [foldFourierRhs] using hacc⟩
  | u :: rest, accB, accR, hacc, hok => by
    unfold foldFourierRhs at hok ⊢
    cases hl : lookupFourierCut bp fTable u with
    | none => rw [hl] at hok; cases hok
    | some e =>
      rw [hl] at hok; dsimp only at hok ⊢
      obtain ⟨he_mem, hwle, _⟩ := lookupFourierCut_spec_sm hl
      have hw_nn : 0 ≤ ratReal u.w := by
        have h := (Base97Sound.qLe_sound hwle).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hB1 : Bmem (B.add accB (B.mul (Base97Eval.qToB u.w) (fourierRowRhsB bp u.rowIdx e)))
          (accR + ratReal u.w * fourierRowRhsReal bp u.rowIdx e) :=
        Bmem_add hacc (Bmem_mul (Bmem_qToB u.w) (fourierRowRhsB_Bmem_sm hbp))
      obtain ⟨rhsRest, hERest, hBRest⟩ := foldFourierRhs_sound_sm S hbp hfTable rest _ _ hB1 hok
      refine ⟨ratReal u.w * fourierRowRhsReal bp u.rowIdx e + rhsRest, ?_, Bmem_rw' hBRest (by ring)⟩
      have hrew : (fun z => evalFourierListReal_sm bp fTable (u :: rest) (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z)) =
          fun z => ratReal u.w * fourierRowPolyReal bp u.rowIdx e (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z) +
            evalFourierListReal_sm bp fTable rest (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z) := by
        funext z; simp only [evalFourierListReal_sm, hl]
      rw [hrew, E_add, E_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (E_fourierRowPolyReal_le_sm S hbp hl (hfTable e he_mem)) hw_nn) hERest

lemma foldEp3Rhs_sound_sm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (ep3 : List (RatPair × RatPair)) (accB : B) (accR : ℝ),
      Bmem accB accR → (foldEp3Rhs bp ep3 accB).1 = true →
      (∀ p ∈ ep3, Base97Eval.qValid p.1 = true ∧ Base97Eval.qValid p.2 = true ∧ 0 ≤ ratReal p.2) ∧
      ∃ rhsR : ℝ,
        E (fun z => (ep3.map fun (t, w) => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3).sum) ≤ rhsR ∧
        Bmem (foldEp3Rhs bp ep3 accB).2 (accR + rhsR)
  | [], accB, accR, hacc, _ =>
    ⟨(fun _ h => nomatch h), 0, by simp [E_const], by simpa [foldEp3Rhs] using hacc⟩
  | (t, w) :: rest, accB, accR, hacc, hok => by
    unfold foldEp3Rhs at hok ⊢; dsimp only at hok ⊢
    cases hok1 : LeafPolyBridge.band (Base97Eval.qLt (0, 1) t) (Base97Eval.qLe (0, 1) w)
    · rw [hok1, LeafPolyBridge.bnot, hbsel_false', if_pos rfl] at hok; cases hok
    · rw [hok1] at hok; rw [LeafPolyBridge.bnot, hbsel_true', if_neg (by decide)] at hok ⊢
      obtain ⟨htlt, hwle⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok1
      have ht_v := (Base97Sound.qLt_sound htlt).2.1
      have ht_nn : 0 ≤ ratReal t := le_of_lt (by
        have h := (Base97Sound.qLt_sound htlt).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h)
      have hw_v := (Base97Sound.qLe_sound hwle).2.1
      have hw_nn : 0 ≤ ratReal w := by
        have h := (Base97Sound.qLe_sound hwle).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hB1 : Bmem (B.add accB (B.mul (Base97Eval.qToB w) (Base97Eval.ep3RhsBall (Base97Eval.qToB t) bp.vHiB)))
          (accR + ratReal w * ep3Rhs (ratReal t) (ratReal bp.vHi)) :=
        Bmem_add hacc (Bmem_mul (Bmem_qToB w) (ep3RhsBall_Bmem (Bmem_qToB t) hbp.vHiB_ok))
      obtain ⟨hvalR, rhsRest, hERest, hBRest⟩ := foldEp3Rhs_sound_sm S hbp rest _ _ hB1 hok
      refine ⟨fun p hp => ?_, ratReal w * ep3Rhs (ratReal t) (ratReal bp.vHi) + rhsRest, ?_, Bmem_rw' hBRest (by ring)⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨ht_v, hw_v, hw_nn⟩
        · exact hvalR p hp'
      · have hrew : (fun z => (((t, w) :: rest).map fun (t, w) => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3).sum) =
            fun z => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3 +
              (rest.map fun (t, w) => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3).sum := by
          funext z; simp
        rw [hrew, E_add, E_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left (ep3_abs_box S.ai ht_nn hbp.hv_hi) hw_nn) hERest

private lemma foldLorenzRhs_cons_false_sm (u : LorenzCutUse) (rest : List LorenzCutUse) (accB : B)
    (h : LeafPolyBridge.band (Base97Eval.qLt (0, 1) u.tau)
      (LeafPolyBridge.band (Base97Eval.qLt u.tau (1, 1))
        (LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs))) = false) :
    foldLorenzRhs (u :: rest) accB = (false, accB) := by
  conv_lhs => unfold foldLorenzRhs
  dsimp only; rw [h]; rfl

private lemma foldLorenzRhs_cons_true_sm (u : LorenzCutUse) (rest : List LorenzCutUse) (accB : B)
    (h : LeafPolyBridge.band (Base97Eval.qLt (0, 1) u.tau)
      (LeafPolyBridge.band (Base97Eval.qLt u.tau (1, 1))
        (LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs))) = true) :
    foldLorenzRhs (u :: rest) accB =
      foldLorenzRhs rest (B.add accB (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs))) := by
  conv_lhs => unfold foldLorenzRhs
  dsimp only; rw [h]; rfl

lemma foldLorenzRhs_sound_sm {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (lorenz : List LorenzCutUse) (accB : B) (accR : ℝ),
      (∀ u ∈ lorenz, LorenzCutValid (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi) u) →
      Bmem accB accR → (foldLorenzRhs lorenz accB).1 = true →
      (∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true) ∧
      ∃ rhsR : ℝ,
        E (fun z => (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u (S.a r z) (S.b r z)).sum) ≤ rhsR ∧
        Bmem (foldLorenzRhs lorenz accB).2 (accR + rhsR)
  | [], accB, accR, _, hacc, _ =>
    ⟨(fun _ h => nomatch h), 0, by simp [E_const], by simpa [foldLorenzRhs] using hacc⟩
  | u :: rest, accB, accR, hlor, hacc, hok => by
    cases hok1 : LeafPolyBridge.band (Base97Eval.qLt (0, 1) u.tau)
        (LeafPolyBridge.band (Base97Eval.qLt u.tau (1, 1))
          (LeafPolyBridge.band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs)))
    · rw [foldLorenzRhs_cons_false_sm u rest accB hok1] at hok; cases hok
    · rw [foldLorenzRhs_cons_true_sm u rest accB hok1] at hok ⊢
      obtain ⟨ht0, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok1
      obtain ⟨_, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
      obtain ⟨hwle, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
      have htau_v := (Base97Sound.qLt_sound ht0).2.1
      have hB1 : Bmem (B.add accB (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs)))
          (accR + ratReal u.w * ratReal u.rhs) :=
        Bmem_add hacc (Bmem_mul (Bmem_qToB u.w) (Bmem_qToB u.rhs))
      obtain ⟨hvalR, rhsRest, hERest, hBRest⟩ :=
        foldLorenzRhs_sound_sm S hbp rest _ _ (fun x hx => hlor x (List.mem_cons_of_mem _ hx)) hB1 hok
      have hord := BoxParams.valid_order hbp.valid
      have hr0_le : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
      have hrr0_le : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
      have hEu := hlor u (List.mem_cons_self ..) S r hr0_le hrr0_le hbp.hb_lo hbp.hb_hi
      refine ⟨fun x hx => ?_, ratReal u.w * ratReal u.rhs + rhsRest, ?_, Bmem_rw' hBRest (by ring)⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨htau_v, hwle⟩
        · exact hvalR x hx'
      · have hrew : (fun z => ((u :: rest).map fun u => lorenzCutPolyReal (ratReal bp.r0) u (S.a r z) (S.b r z)).sum) =
            fun z => lorenzCutPolyReal (ratReal bp.r0) u (S.a r z) (S.b r z) +
              (rest.map fun u => lorenzCutPolyReal (ratReal bp.r0) u (S.a r z) (S.b r z)).sum := by
          funext z; simp only [List.map_cons, List.sum_cons]
        rw [hrew, E_add]
        exact add_le_add hEu hERest

end YuQ9.Interior.SmoothBridge


