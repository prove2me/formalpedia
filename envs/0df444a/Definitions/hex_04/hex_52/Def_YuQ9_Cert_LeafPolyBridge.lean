-- Prove2me | Definitions.hex_04.hex_52.Def_YuQ9_Cert_LeafPolyBridge
-- name    : YuQ9_Cert_LeafPolyBridge
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T16:21:02.38231+00:00
-- url     : https://prove2.me/theorems/045267bd-2583-5566-9978-25179e9c44a0
-- title:
--   YuQ9.Cert.LeafPolyBridge: verbatim lift of upstream YuQ9/Cert/LeafPolyBridge.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/LeafPolyBridge.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 30 public constants. The header carries only the provider cards the body actually needs, and the whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_14.hex_dd.Def_QStab_Stage1_FourierFacts
import Definitions.hex_a1.hex_bb.Def_YuQ9_Cert_LeafPolyBridgeRows
import Definitions.hex_a6.hex_46.Def_YuQ9_Cert_Poly3DSound
import Definitions.hex_98.hex_2e.Def_YuQ9_Fourier_Khintchine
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
# `YuQ9.Cert.LeafPolyBridge`: Master Soundness Bridge (`Base97` + `Fourier` + `Tails` ↔ `Poly3DSpec`)

Proves real-number soundness of every checker in `YuQ9.Cert.LeafPolyBridgeEval`:
1. Exact coefficient matching (`checkBiMatch_sound`, `checkUniMatch_sound`, `checkRhcMatch_sound`,
   `checkEp3Match_sound`, `checkHingeList_sound`).
2. Auxiliary cut soundness:
   - Fourier–Khintchine rows (`98, 115..132`) directly from `YuQ9.Fourier.Khintchine` given
     `FourierCutValid`,
   - Even-degree spectral rows (`weven`) unconditionally from `YuQ9.Tails.Weven` +
     `Base97Sound.wevenCapBall_sound`,
   - Eaton–Pinelis cubic tail cuts (`ep3`) unconditionally from `Base97Sound.ep3RhsBall_sound`,
   - Active Lorenz hinge cuts (`lorenz`) parameterized cleanly by `LorenzCutValid` (vacuous on
     exterior covers, plugs straight into `Ell/SOSChannel*` on interior covers).
3. Constant-term exact-cancellation bridge (`δ_const + δ_d · d`) and `checkCertLeaf_sound`,
   `checkShardAgainstPoly3D_sound`, and `checkExtLeaf_sound`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.LeafPolyBridge

open Finset YuHalf.Cert QStab YuQ9.Cert YuQ9.Cert.Base97Eval YuQ9.Cert.Base97Sound
open YuQ9.Cert.Poly3D YuQ9.Base97 YuQ9.Base97.BernsteinUr YuQ9.Fourier YuQ9.Tails

/-! ## 1. Exact Monomial, RHC, EP3 & Hinge Comparison Soundness -/

private lemma sumBiQ_valid_toReal (ia ib : ℕ) :
    ∀ (L : List (ℕ × ℕ × QInt)) (acc : QInt),
      acc.valid = true →
      L.all biKeyOk = true →
      (sumBiQ ia ib L acc).valid = true ∧
      (sumBiQ ia ib L acc).toReal =
        acc.toReal + (L.map fun (i, j, q) => if i = ia ∧ j = ib then q.toReal else 0).sum
  | [], acc, hacc, _ => ⟨hacc, by simp [sumBiQ]⟩
  | (i, j, q) :: rest, acc, hacc, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hq_v : q.valid = true := by
      unfold biKeyOk at hall
      have h1 := (YuQ9.Cert.band_eq_true _ _).mp hall.1
      exact ((YuQ9.Cert.band_eq_true _ _).mp h1.2).2
    have hstep_v : (bsel (band (Nat.beq i ia) (Nat.beq j ib))
        (DualPolyAcc.addQSkipZero acc q) acc).valid = true := by
      cases hc : band (Nat.beq i ia) (Nat.beq j ib)
      · rw [hbsel_false]; exact hacc
      · rw [hbsel_true]; exact addQSkipZero_valid hacc hq_v
    have hstep_r : (bsel (band (Nat.beq i ia) (Nat.beq j ib))
        (DualPolyAcc.addQSkipZero acc q) acc).toReal =
        acc.toReal + if i = ia ∧ j = ib then q.toReal else 0 := by
      cases hc : band (Nat.beq i ia) (Nat.beq j ib)
      · rw [hbsel_false]
        have hnot : ¬(i = ia ∧ j = ib) := by
          rintro ⟨rfl, rfl⟩
          have : band (Nat.beq i i) (Nat.beq j j) = true := by
            simp [band, YuQ9.Cert.band, Nat.beq_refl]
          rw [this] at hc; cases hc
        rw [if_neg hnot, add_zero]
      · rw [hbsel_true, addQSkipZero_toReal hacc hq_v]
        obtain ⟨hi, hj⟩ := (YuQ9.Cert.band_eq_true _ _).mp hc
        rw [if_pos ⟨Nat.eq_of_beq_eq_true hi, Nat.eq_of_beq_eq_true hj⟩]
    obtain ⟨hv, hr⟩ := sumBiQ_valid_toReal ia ib rest _ hstep_v hall.2
    refine ⟨hv, ?_⟩
    unfold sumBiQ
    rw [hr, hstep_r, List.map_cons, List.sum_cons]
    ring

private lemma sumBiSpec_toReal (ia ib : ℕ) :
    ∀ (L : List (ℕ × ℕ × ℤ)) (acc : ℤ),
      ((sumBiSpec ia ib L acc : ℤ) : ℝ) =
        (acc : ℝ) + (L.map fun (i, j, c) => if i = ia ∧ j = ib then (c : ℝ) else 0).sum
  | [], acc => by simp [sumBiSpec]
  | (i, j, c) :: rest, acc => by
    have ih := sumBiSpec_toReal ia ib rest
      (bsel (band (Nat.beq i ia) (Nat.beq j ib)) (Int.add acc c) acc)
    unfold sumBiSpec
    rw [ih, List.map_cons, List.sum_cons]
    dsimp only
    cases hc : band (Nat.beq i ia) (Nat.beq j ib)
    · rw [hbsel_false]
      have hnot : ¬(i = ia ∧ j = ib) := by
        rintro ⟨rfl, rfl⟩
        have : band (Nat.beq i i) (Nat.beq j j) = true := by
          simp [band, YuQ9.Cert.band, Nat.beq_refl]
        rw [this] at hc; cases hc
      rw [if_neg hnot]; ring
    · rw [hbsel_true]
      obtain ⟨hi, hj⟩ := (YuQ9.Cert.band_eq_true _ _).mp hc
      rw [if_pos ⟨Nat.eq_of_beq_eq_true hi, Nat.eq_of_beq_eq_true hj⟩]
      change ((acc + c : ℤ) : ℝ) + _ = _
      push_cast; ring

private lemma sumUniQ_valid_toReal (iy : ℕ) (maxDeg : ℕ) :
    ∀ (L : List (ℕ × QInt)) (acc : QInt),
      acc.valid = true →
      L.all (uniKeyOk maxDeg) = true →
      (sumUniQ iy L acc).valid = true ∧
      (sumUniQ iy L acc).toReal =
        acc.toReal + (L.map fun (k, q) => if k = iy then q.toReal else 0).sum
  | [], acc, hacc, _ => ⟨hacc, by simp [sumUniQ]⟩
  | (k, q) :: rest, acc, hacc, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hq_v : q.valid = true := by
      unfold uniKeyOk at hall
      have h1 := (YuQ9.Cert.band_eq_true _ _).mp hall.1
      exact ((YuQ9.Cert.band_eq_true _ _).mp h1.2).2
    have hstep_v : (bsel (Nat.beq k iy) (DualPolyAcc.addQSkipZero acc q) acc).valid = true := by
      cases hc : Nat.beq k iy
      · rw [hbsel_false]; exact hacc
      · rw [hbsel_true]; exact addQSkipZero_valid hacc hq_v
    have hstep_r : (bsel (Nat.beq k iy) (DualPolyAcc.addQSkipZero acc q) acc).toReal =
        acc.toReal + if k = iy then q.toReal else 0 := by
      cases hc : Nat.beq k iy
      · rw [hbsel_false]
        have hnot : k ≠ iy := fun h => by subst h; rw [Nat.beq_refl] at hc; cases hc
        rw [if_neg hnot, add_zero]
      · rw [hbsel_true, addQSkipZero_toReal hacc hq_v, if_pos (Nat.eq_of_beq_eq_true hc)]
    obtain ⟨hv, hr⟩ := sumUniQ_valid_toReal iy maxDeg rest _ hstep_v hall.2
    refine ⟨hv, ?_⟩
    unfold sumUniQ
    rw [hr, hstep_r, List.map_cons, List.sum_cons]
    ring

private lemma sumUniSpec_toReal (iy : ℕ) :
    ∀ (L : List (ℕ × ℤ)) (acc : ℤ),
      ((sumUniSpec iy L acc : ℤ) : ℝ) =
        (acc : ℝ) + (L.map fun (k, c) => if k = iy then (c : ℝ) else 0).sum
  | [], acc => by simp [sumUniSpec]
  | (k, c) :: rest, acc => by
    have ih := sumUniSpec_toReal iy rest (bsel (Nat.beq k iy) (Int.add acc c) acc)
    unfold sumUniSpec
    rw [ih, List.map_cons, List.sum_cons]
    dsimp only
    cases hc : Nat.beq k iy
    · rw [hbsel_false]
      have hnot : k ≠ iy := fun h => by subst h; rw [Nat.beq_refl] at hc; cases hc
      rw [if_neg hnot]; ring
    · rw [hbsel_true, if_pos (Nat.eq_of_beq_eq_true hc)]
      change ((acc + c : ℤ) : ℝ) + _ = _
      push_cast; ring

private lemma qEqIntDiv_sound {q : QInt} {specNum : ℤ} {denP : ℕ}
    (h : qEqIntDiv q specNum denP = true) :
    0 < denP ∧ q.toReal = (specNum : ℝ) / (denP : ℝ) := by
  unfold qEqIntDiv at h
  obtain ⟨hqv, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hdp, heq⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
  have hdp_pos : 0 < denP := Nat.blt_eq.mp hdp
  refine ⟨hdp_pos, ?_⟩
  have hZ : q.n * Int.ofNat denP = specNum * Int.ofNat q.d := (YuQ9.Cert.intBeq_iff _ _).mp heq
  have hR : (q.n : ℝ) * (denP : ℝ) = (specNum : ℝ) * (q.d : ℝ) := by exact_mod_cast hZ
  have hqd : (q.d : ℝ) ≠ 0 := (QInt.d_pos hqv).ne'
  have hdpr : (denP : ℝ) ≠ 0 := by exact_mod_cast hdp_pos.ne'
  unfold QInt.toReal
  exact (div_eq_div_iff hqd hdpr).mpr hR

private lemma checkBiSlotsAux_sound {accL : List (ℕ × ℕ × QInt)} {specL : List (ℕ × ℕ × ℤ)}
    {denP ia : ℕ} :
    ∀ {maxIb : ℕ},
      checkBiSlotsAux accL specL denP ia maxIb = true →
      ∀ ib ≤ maxIb, ¬(ia = 0 ∧ ib = 0) →
        (sumBiQ ia ib accL QInt.zero).toReal = ((sumBiSpec ia ib specL 0 : ℤ) : ℝ) / (denP : ℝ)
  | 0, h, ib, hib, hne => by
    have h0 : ib = 0 := by omega
    subst h0
    have hia0 : ia ≠ 0 := fun h' => hne ⟨h', rfl⟩
    unfold checkBiSlotsAux at h
    have hbeq : Nat.beq ia 0 = false := by
      cases ia with | zero => exact absurd rfl hia0 | succ _ => rfl
    rw [hbeq, hbsel_false] at h
    exact (qEqIntDiv_sound h).2
  | maxIb + 1, h, ib, hib, hne => by
    unfold checkBiSlotsAux at h
    obtain ⟨htop, hrest⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · exact (qEqIntDiv_sound htop).2
    · exact checkBiSlotsAux_sound hrest ib (by omega) hne

private lemma checkBiAllLoop_sound {accL : List (ℕ × ℕ × QInt)} {specL : List (ℕ × ℕ × ℤ)}
    {denP : ℕ} :
    ∀ {maxIa : ℕ},
      checkBiAllLoop accL specL denP maxIa = true →
      ∀ ia ≤ maxIa, ∀ ib, ia + ib ≤ 8 → ¬(ia = 0 ∧ ib = 0) →
        (sumBiQ ia ib accL QInt.zero).toReal = ((sumBiSpec ia ib specL 0 : ℤ) : ℝ) / (denP : ℝ)
  | 0, h, ia, hia, ib, hsum, hne => by
    have h0 : ia = 0 := by omega
    subst h0
    unfold checkBiAllLoop at h
    exact checkBiSlotsAux_sound h ib (by omega) hne
  | maxIa + 1, h, ia, hia, ib, hsum, hne => by
    unfold checkBiAllLoop at h
    obtain ⟨htop, hrest⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
    rcases Nat.eq_or_lt_of_le hia with rfl | hlt
    · have hsub : Nat.sub 8 (maxIa + 1) = 8 - (maxIa + 1) := rfl
      exact checkBiSlotsAux_sound htop ib (by omega) hne
    · exact checkBiAllLoop_sound hrest ia (by omega) ib hsum hne

private lemma evalBiQ_eq_finset_sum (accL : List (ℕ × ℕ × QInt))
    (hall : accL.all biKeyOk = true) (a b : ℝ) :
    evalBiQ accL a b =
      ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
        (if ia = 0 ∧ ib = 0 then (0 : ℝ) else (sumBiQ ia ib accL QInt.zero).toReal * a ^ ia * b ^ ib) := by
  have hsum : ∀ ia ib, (sumBiQ ia ib accL QInt.zero).toReal =
      (accL.map fun (i, j, q) => if i = ia ∧ j = ib then q.toReal else 0).sum := fun ia ib => by
    have h := (sumBiQ_valid_toReal ia ib accL QInt.zero QInt.zero_valid hall).2
    simpa using h
  simp_rw [hsum]; clear hsum
  induction accL with
  | nil => simp [evalBiQ]
  | cons p rest ih =>
    rcases p with ⟨i, j, q⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hkeys : 1 ≤ i + j ∧ i + j ≤ 8 := by
      unfold biKeyOk at hall
      obtain ⟨h1, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp hall.1
      obtain ⟨h2a, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
      exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2a⟩
    have ih' := ih hall.2
    unfold evalBiQ at ih' ⊢
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    have hterm : q.toReal * a ^ i * b ^ j =
        ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
          if ia = 0 ∧ ib = 0 then (0 : ℝ)
          else (if i = ia ∧ j = ib then q.toReal else 0) * a ^ ia * b ^ ib := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · have hne : ¬(i = 0 ∧ j = 0) := by omega
          rw [if_neg hne, if_pos ⟨rfl, rfl⟩]
        · intro ib _ hib
          split_ifs with h1 h2
          · rfl
          · exact absurd h2.2.symm hib
          · ring
        · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
      · intro ia _ hia
        refine Finset.sum_eq_zero fun ib _ => ?_
        split_ifs with h1 h2
        · rfl
        · exact absurd h2.1.symm hia
        · ring
      · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
    rw [hterm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ia _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ib _ => ?_
    split_ifs <;> ring

private lemma evalFTerms_eq_finset_sum (specL : List (ℕ × ℕ × ℤ))
    (hall : specL.all specBiKeyOk = true) (a b : ℝ) :
    evalFTerms specL a b =
      ((sumBiSpec 0 0 specL 0 : ℤ) : ℝ) +
      ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
        (if ia = 0 ∧ ib = 0 then (0 : ℝ) else ((sumBiSpec ia ib specL 0 : ℤ) : ℝ) * a ^ ia * b ^ ib) := by
  have hsum : ∀ ia ib, ((sumBiSpec ia ib specL 0 : ℤ) : ℝ) =
      (specL.map fun (i, j, c) => if i = ia ∧ j = ib then (c : ℝ) else 0).sum := fun ia ib => by
    have h := sumBiSpec_toReal ia ib specL 0
    simpa using h
  simp_rw [hsum]; clear hsum
  induction specL with
  | nil => simp [evalFTerms]
  | cons p rest ih =>
    rcases p with ⟨i, j, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hle : i + j ≤ 8 := Nat.ble_eq.mp hall.1
    have ih' := ih hall.2
    unfold evalFTerms at ih' ⊢
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    by_cases h00 : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h00
      have hzero : ∀ ia ∈ Finset.range 9, ∀ ib ∈ Finset.range (9 - ia),
          (if ia = 0 ∧ ib = 0 then (0 : ℝ)
           else (if 0 = ia ∧ 0 = ib then (c : ℝ) else 0) * a ^ ia * b ^ ib) = 0 := by
        intro ia _ ib _
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h1 ⟨h2.1.symm, h2.2.symm⟩
        · ring
      have heq : ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
          (if ia = 0 ∧ ib = 0 then (0 : ℝ)
           else ((if 0 = ia ∧ 0 = ib then (c : ℝ) else 0) +
             (rest.map fun (i, j, c) => if i = ia ∧ j = ib then (c : ℝ) else 0).sum) * a ^ ia * b ^ ib) =
          ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
          (if ia = 0 ∧ ib = 0 then (0 : ℝ)
           else (rest.map fun (i, j, c) => if i = ia ∧ j = ib then (c : ℝ) else 0).sum * a ^ ia * b ^ ib) := by
        refine Finset.sum_congr rfl fun ia hia => Finset.sum_congr rfl fun ib hib => ?_
        have hz := hzero ia hia ib hib
        split_ifs at hz ⊢ <;> linarith
      rw [heq, if_pos ⟨rfl, rfl⟩]; simp; ring
    · have hterm : (c : ℝ) * a ^ i * b ^ j =
          ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
            if ia = 0 ∧ ib = 0 then (0 : ℝ)
            else (if i = ia ∧ j = ib then (c : ℝ) else 0) * a ^ ia * b ^ ib := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · rw [if_neg h00, if_pos ⟨rfl, rfl⟩]
          · intro ib _ hib
            split_ifs with h1 h2
            · rfl
            · exact absurd h2.2.symm hib
            · ring
          · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
        · intro ia _ hia
          refine Finset.sum_eq_zero fun ib _ => ?_
          split_ifs with h1 h2
          · rfl
          · exact absurd h2.1.symm hia
          · ring
        · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
      rw [if_neg h00, zero_add]
      have hcomb : (c : ℝ) * a ^ i * b ^ j +
          ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
            (if ia = 0 ∧ ib = 0 then (0 : ℝ)
             else (rest.map fun (i, j, c) => if i = ia ∧ j = ib then (c : ℝ) else 0).sum * a ^ ia * b ^ ib) =
          ∑ ia ∈ Finset.range 9, ∑ ib ∈ Finset.range (9 - ia),
            (if ia = 0 ∧ ib = 0 then (0 : ℝ)
             else ((if i = ia ∧ j = ib then (c : ℝ) else 0) +
               (rest.map fun (i, j, c) => if i = ia ∧ j = ib then (c : ℝ) else 0).sum) * a ^ ia * b ^ ib) := by
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ia _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ib _ => ?_
        split_ifs <;> ring
      linarith

/-- Soundness of exact bivariate polynomial match `checkBiMatch`. -/
theorem checkBiMatch_sound {accL : List (ℕ × ℕ × QInt)} {specL : List (ℕ × ℕ × ℤ)} {denP : ℕ}
    (h : checkBiMatch accL specL denP = true) (a b : ℝ) :
    0 < denP ∧
    evalBiQ accL a b = (evalFTerms specL a b - ((sumBiSpec 0 0 specL 0 : ℤ) : ℝ)) / (denP : ℝ) := by
  unfold checkBiMatch at h
  obtain ⟨hdp, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hacc, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
  obtain ⟨hspec, hloop⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
  refine ⟨Nat.blt_eq.mp hdp, ?_⟩
  rw [evalBiQ_eq_finset_sum accL hacc a b, evalFTerms_eq_finset_sum specL hspec a b,
      add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun ia hia => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ib hib => ?_
  have hia8 : ia ≤ 8 := by have := Finset.mem_range.mp hia; omega
  have hsum8 : ia + ib ≤ 8 := by have := Finset.mem_range.mp hib; omega
  split_ifs with h00
  · simp
  · rw [checkBiAllLoop_sound hloop ia hia8 ib hsum8 h00]; ring

private lemma checkUniSlotsLoop_sound {accL : List (ℕ × QInt)} {specL : List (ℕ × ℤ)} {denP : ℕ} :
    ∀ {maxDeg : ℕ},
      checkUniSlotsLoop accL specL denP maxDeg = true →
      ∀ iy, 1 ≤ iy → iy ≤ maxDeg →
        (sumUniQ iy accL QInt.zero).toReal = ((sumUniSpec iy specL 0 : ℤ) : ℝ) / (denP : ℝ)
  | 0, _, iy, h1, h0 => by omega
  | maxDeg + 1, h, iy, h1, hle => by
    unfold checkUniSlotsLoop at h
    obtain ⟨htop, hrest⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact (qEqIntDiv_sound htop).2
    · exact checkUniSlotsLoop_sound hrest iy h1 (by omega)

private lemma evalUniQ_eq_finset_sum (maxDeg : ℕ) (accL : List (ℕ × QInt))
    (hall : accL.all (uniKeyOk maxDeg) = true) (y : ℝ) :
    evalUniQ accL y =
      ∑ iy ∈ Finset.Icc 1 maxDeg, (sumUniQ iy accL QInt.zero).toReal * y ^ iy := by
  have hsum : ∀ iy, (sumUniQ iy accL QInt.zero).toReal =
      (accL.map fun (k, q) => if k = iy then q.toReal else 0).sum := fun iy => by
    have h := (sumUniQ_valid_toReal iy maxDeg accL QInt.zero QInt.zero_valid hall).2
    simpa using h
  simp_rw [hsum]; clear hsum
  induction accL with
  | nil => simp [evalUniQ]
  | cons p rest ih =>
    rcases p with ⟨k, q⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hk : 1 ≤ k ∧ k ≤ maxDeg := by
      unfold uniKeyOk at hall
      obtain ⟨h1, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp hall.1
      obtain ⟨h2a, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
      exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2a⟩
    have ih' := ih hall.2
    unfold evalUniQ at ih' ⊢
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    have hterm : q.toReal * y ^ k =
        ∑ iy ∈ Finset.Icc 1 maxDeg, (if k = iy then q.toReal else 0) * y ^ iy := by
      rw [Finset.sum_eq_single k]
      · rw [if_pos rfl]
      · intro iy _ hiy; rw [if_neg hiy.symm, zero_mul]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr hk) hnot
    rw [hterm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun iy _ => by ring

private lemma evalYTerms_eq_finset_sum (minDeg maxDeg : ℕ) (specL : List (ℕ × ℤ))
    (hall : specL.all (specUniKeyOk minDeg maxDeg) = true) (y : ℝ) :
    evalYTerms specL y =
      (if minDeg = 0 then ((sumUniSpec 0 specL 0 : ℤ) : ℝ) else 0) +
      ∑ iy ∈ Finset.Icc 1 maxDeg, ((sumUniSpec iy specL 0 : ℤ) : ℝ) * y ^ iy := by
  have hsum : ∀ iy, ((sumUniSpec iy specL 0 : ℤ) : ℝ) =
      (specL.map fun (k, c) => if k = iy then (c : ℝ) else 0).sum := fun iy => by
    have h := sumUniSpec_toReal iy specL 0
    simpa using h
  simp_rw [hsum]; clear hsum
  induction specL with
  | nil => simp [evalYTerms]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hk : minDeg ≤ k ∧ k ≤ maxDeg := by
      unfold specUniKeyOk at hall
      obtain ⟨h1, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp hall.1
      exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
    have ih' := ih hall.2
    unfold evalYTerms at ih' ⊢
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    by_cases hk0 : k = 0
    · subst hk0
      have hmin0 : minDeg = 0 := by omega
      rw [if_pos hmin0, if_pos rfl]
      have hrest : ∑ iy ∈ Finset.Icc 1 maxDeg,
          ((if 0 = iy then (c : ℝ) else 0) +
            (rest.map fun (k, c) => if k = iy then (c : ℝ) else 0).sum) * y ^ iy =
          ∑ iy ∈ Finset.Icc 1 maxDeg,
            (rest.map fun (k, c) => if k = iy then (c : ℝ) else 0).sum * y ^ iy := by
        refine Finset.sum_congr rfl fun iy hiy => ?_
        have hiy1 : 1 ≤ iy := (Finset.mem_Icc.mp hiy).1
        rw [if_neg (by omega), zero_add]
      rw [hrest, if_pos hmin0]; simp only [pow_zero, mul_one]; ring
    · have hk1 : 1 ≤ k := by omega
      have hterm : (c : ℝ) * y ^ k =
          ∑ iy ∈ Finset.Icc 1 maxDeg, (if k = iy then (c : ℝ) else 0) * y ^ iy := by
        rw [Finset.sum_eq_single k]
        · rw [if_pos rfl]
        · intro iy _ hiy; rw [if_neg hiy.symm, zero_mul]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hk1, hk.2⟩) hnot
      have hcomb : (c : ℝ) * y ^ k +
          ∑ iy ∈ Finset.Icc 1 maxDeg,
            (rest.map fun (k, c) => if k = iy then (c : ℝ) else 0).sum * y ^ iy =
          ∑ iy ∈ Finset.Icc 1 maxDeg,
            ((if k = iy then (c : ℝ) else 0) +
              (rest.map fun (k, c) => if k = iy then (c : ℝ) else 0).sum) * y ^ iy := by
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun iy _ => by ring
      rw [if_neg hk0, zero_add]
      split_ifs <;> linarith

/-- Soundness of exact univariate polynomial match `checkUniMatch`. -/
theorem checkUniMatch_sound {minSpecDeg maxDeg : ℕ} {accL : List (ℕ × QInt)}
    {specL : List (ℕ × ℤ)} {denP : ℕ}
    (h : checkUniMatch minSpecDeg maxDeg accL specL denP = true) (y : ℝ) :
    0 < denP ∧
    evalUniQ accL y =
      (evalYTerms specL y - (if minSpecDeg = 0 then ((sumUniSpec 0 specL 0 : ℤ) : ℝ) else 0)) / (denP : ℝ) := by
  unfold checkUniMatch at h
  obtain ⟨hdp, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hacc, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
  obtain ⟨hspec, hloop⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
  refine ⟨Nat.blt_eq.mp hdp, ?_⟩
  rw [evalUniQ_eq_finset_sum maxDeg accL hacc y, evalYTerms_eq_finset_sum minSpecDeg maxDeg specL hspec y,
      add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun iy hiy => ?_
  obtain ⟨h1, hmax⟩ := Finset.mem_Icc.mp hiy
  rw [checkUniSlotsLoop_sound hloop iy h1 hmax]; ring

private lemma lineEq_sound {L : LineI} {c0 ca cb : ℤ} (h : lineEq L c0 ca cb = true) :
    L.c0 = c0 ∧ L.ca = ca ∧ L.cb = cb := by
  unfold lineEq at h
  obtain ⟨h0, h12⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨h1, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h12
  exact ⟨(YuQ9.Cert.intBeq_iff _ _).mp h0, (YuQ9.Cert.intBeq_iff _ _).mp h1,
         (YuQ9.Cert.intBeq_iff _ _).mp h2⟩

private noncomputable def evalRhcWeights6 (rw : RhcWeights6) (a b : ℝ) : ℝ :=
  rw.wU1.toReal * Real.sqrt ((1 + a - b) / 2) +
  rw.wU2.toReal * Real.sqrt ((1 - a - b) / 2) +
  rw.wB.toReal  * Real.sqrt b +
  rw.wOB.toReal * Real.sqrt (1 - b) +
  rw.wV1.toReal * Real.sqrt ((1 + a + b) / 2) +
  rw.wV2.toReal * Real.sqrt ((1 - a + b) / 2)

private lemma accumSpecRhcs_sound :
    ∀ (rhcs : List RhcSpec) (acc : RhcWeights6),
      acc.wU1.valid = true → acc.wU2.valid = true → acc.wB.valid = true →
      acc.wOB.valid = true → acc.wV1.valid = true → acc.wV2.valid = true →
      (accumSpecRhcs rhcs acc).1 = true →
      ∀ a b : ℝ,
        evalRhcWeights6 (accumSpecRhcs rhcs acc).2 a b =
          evalRhcWeights6 acc a b + evalRhcs rhcs a b
  | [], acc, _, _, _, _, _, _, _, a, b => by simp [accumSpecRhcs, evalRhcs]
  | r :: rs, acc, hu1, hu2, hb, hob, hv1, hv2, hok, a, b => by
    unfold accumSpecRhcs at hok ⊢
    dsimp only at hok ⊢
    set wQ : QInt := ⟨r.wNum, r.wDen⟩
    have hwQ : wQ.valid = true := by
      cases hw : wQ.valid
      · rw [hw, bnot, hbsel_false, if_pos rfl] at hok; cases hok
      · rfl
    rw [hwQ, bnot, hbsel_true, if_neg (by decide)] at hok ⊢
    have hsplit : evalRhcs (r :: rs) a b =
        wQ.toReal * Real.sqrt (evalLineI r.line a b / (r.rDen : ℝ)) + evalRhcs rs a b := by
      simp [evalRhcs, wQ, QInt.toReal]
    rw [hsplit]
    split_ifs at hok ⊢ with h1 h2 h3 h4 h5 h6
    · obtain ⟨hd, hl⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
      obtain ⟨h0, ha, hbc⟩ := lineEq_sound hl; have hdr := Nat.eq_of_beq_eq_true hd
      have hrec := accumSpecRhcs_sound rs { acc with wU1 := DualPolyAcc.addQSkipZero acc.wU1 wQ }
        (addQSkipZero_valid hu1 hwQ) hu2 hb hob hv1 hv2 hok a b
      rw [hrec]
      simp only [evalRhcWeights6, addQSkipZero_toReal hu1 hwQ, evalLineI, h0, ha, hbc, hdr]
      push_cast; ring
    · obtain ⟨hd, hl⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
      obtain ⟨h0, ha, hbc⟩ := lineEq_sound hl; have hdr := Nat.eq_of_beq_eq_true hd
      have hrec := accumSpecRhcs_sound rs { acc with wU2 := DualPolyAcc.addQSkipZero acc.wU2 wQ }
        hu1 (addQSkipZero_valid hu2 hwQ) hb hob hv1 hv2 hok a b
      rw [hrec]
      simp only [evalRhcWeights6, addQSkipZero_toReal hu2 hwQ, evalLineI, h0, ha, hbc, hdr]
      push_cast; ring
    · obtain ⟨hd, hl⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
      obtain ⟨h0, ha, hbc⟩ := lineEq_sound hl; have hdr := Nat.eq_of_beq_eq_true hd
      have hrec := accumSpecRhcs_sound rs { acc with wB := DualPolyAcc.addQSkipZero acc.wB wQ }
        hu1 hu2 (addQSkipZero_valid hb hwQ) hob hv1 hv2 hok a b
      rw [hrec]
      simp only [evalRhcWeights6, addQSkipZero_toReal hb hwQ, evalLineI, h0, ha, hbc, hdr]
      push_cast; simp; ring
    · obtain ⟨hd, hl⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
      obtain ⟨h0, ha, hbc⟩ := lineEq_sound hl; have hdr := Nat.eq_of_beq_eq_true hd
      have hrec := accumSpecRhcs_sound rs { acc with wOB := DualPolyAcc.addQSkipZero acc.wOB wQ }
        hu1 hu2 hb (addQSkipZero_valid hob hwQ) hv1 hv2 hok a b
      rw [hrec]
      simp only [evalRhcWeights6, addQSkipZero_toReal hob hwQ, evalLineI, h0, ha, hbc, hdr]
      push_cast; simp; ring
    · obtain ⟨hd, hl⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
      obtain ⟨h0, ha, hbc⟩ := lineEq_sound hl; have hdr := Nat.eq_of_beq_eq_true hd
      have hrec := accumSpecRhcs_sound rs { acc with wV1 := DualPolyAcc.addQSkipZero acc.wV1 wQ }
        hu1 hu2 hb hob (addQSkipZero_valid hv1 hwQ) hv2 hok a b
      rw [hrec]
      simp only [evalRhcWeights6, addQSkipZero_toReal hv1 hwQ, evalLineI, h0, ha, hbc, hdr]
      push_cast; ring
    · obtain ⟨hd, hl⟩ := (YuQ9.Cert.band_eq_true _ _).mp h6
      obtain ⟨h0, ha, hbc⟩ := lineEq_sound hl; have hdr := Nat.eq_of_beq_eq_true hd
      have hrec := accumSpecRhcs_sound rs { acc with wV2 := DualPolyAcc.addQSkipZero acc.wV2 wQ }
        hu1 hu2 hb hob hv1 (addQSkipZero_valid hv2 hwQ) hok a b
      rw [hrec]
      simp only [evalRhcWeights6, addQSkipZero_toReal hv2 hwQ, evalLineI, h0, ha, hbc, hdr]
      push_cast; ring

/-- Soundness of exact `√·`-RHC channel match `checkRhcMatch`. -/
theorem checkRhcMatch_sound {acc : DualPolyAcc} {rhcs : List RhcSpec}
    (hu : acc.wU.valid = true) (hv : acc.wV.valid = true)
    (h : checkRhcMatch acc rhcs = true) (a b : ℝ) :
    evalRhcAcc acc a b = evalRhcs rhcs a b := by
  unfold checkRhcMatch at h
  cases hres : accumSpecRhcs rhcs {} with
  | mk ok rw =>
    rw [hres] at h
    cases ok
    · cases h
    · dsimp only at h
      have hacc_eq : evalRhcWeights6 rw a b = evalRhcs rhcs a b := by
        have h0 := accumSpecRhcs_sound rhcs {} QInt.zero_valid QInt.zero_valid QInt.zero_valid
          QInt.zero_valid QInt.zero_valid QInt.zero_valid (by rw [hres]) a b
        rw [hres] at h0
        simpa [evalRhcWeights6] using h0
      obtain ⟨h1, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
      obtain ⟨h2a, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
      obtain ⟨h3a, h4⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
      obtain ⟨h4a, h5⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
      obtain ⟨h5a, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
      rw [← hacc_eq]
      unfold evalRhcWeights6 evalRhcAcc
      rw [(YuQ9.Cert.qEq_sound h1).2.2, (YuQ9.Cert.qEq_sound h2a).2.2,
          (YuQ9.Cert.qEq_sound h3a).2.2, (YuQ9.Cert.qEq_sound h4a).2.2,
          (YuQ9.Cert.qEq_sound h5a).2.2, (YuQ9.Cert.qEq_sound h6).2.2,
          qMulN_toReal QInt.half_valid hu, qMulN_toReal QInt.half_valid hv, QInt.half_toReal]
      ring

/-- Soundness of exact `ep3` list match `checkEp3Match` on `0 ≤ y`. -/
theorem checkEp3Match_sound :
    ∀ {ep3 : List (RatPair × RatPair)} {ep3s : List Ep3Spec},
      checkEp3Match ep3 ep3s = true →
      ∀ y : ℝ, 0 ≤ y →
        (ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum = evalEp3s ep3s y
  | [], [], _, _, _ => by simp [evalEp3s]
  | (t, w) :: es, sp :: sps, h, y, hy => by
    unfold checkEp3Match at h
    obtain ⟨ht, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
    obtain ⟨hw, hrest⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
    have htr : ratReal t = evalRatQ sp.t := (YuQ9.Cert.qEq_sound ht).2.2
    have hwr : ratReal w = (sp.wNum : ℝ) / (sp.wDen : ℝ) := (YuQ9.Cert.qEq_sound hw).2.2
    change ratReal w * (max (|y| - ratReal t) 0) ^ 3 +
        (es.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum =
      ((sp.wNum : ℝ) / (sp.wDen : ℝ)) * (max 0 (y - evalRatQ sp.t)) ^ 3 + evalEp3s sps y
    rw [checkEp3Match_sound hrest y hy, abs_of_nonneg hy, htr, hwr, max_comm]
  | [], _ :: _, h, _, _ => by simp [checkEp3Match] at h
  | _ :: _, [], h, _, _ => by simp [checkEp3Match] at h

/-- Exact real Lorenz hinge expression for one `LorenzCutUse` at correlation `r0`. -/
noncomputable def lorenzCutPolyReal (r0 : ℝ) (u : LorenzCutUse) (a b : ℝ) : ℝ :=
  let tau := ratReal u.tau; let w := ratReal u.w
  match u.ch with
  | .b       => w * max 0 (b - tau)
  | .oneSubB => w * max 0 (1 - b - tau)
  | .u       => (w / 2) * max 0 ((1 + a - b) / 2 - tau) + (w / 2) * max 0 ((1 - a - b) / 2 - tau)
  | .v       => (w / 2) * max 0 ((1 + a + b) / 2 - tau) + (w / 2) * max 0 ((1 - a + b) / 2 - tau)
  | .f       => (w / 4) * max 0 ((1 + a + r0 * b) / 2 - tau) +
                (w / 4) * max 0 ((1 - a - r0 * b) / 2 - tau) +
                (w / 4) * max 0 ((1 + a - r0 * b) / 2 - tau) +
                (w / 4) * max 0 ((1 - a + r0 * b) / 2 - tau)

lemma lorenzCutPolyReal_reflect (r0 : ℝ) (u : LorenzCutUse) (a b : ℝ) :
    lorenzCutPolyReal r0 u (-a) b = lorenzCutPolyReal r0 u a b := by
  unfold lorenzCutPolyReal
  cases u.ch with
  | b => ring
  | oneSubB => ring
  | u =>
    have h1 : (1 + -a - b) / 2 - ratReal u.tau = (1 - a - b) / 2 - ratReal u.tau := by ring
    have h2 : (1 - -a - b) / 2 - ratReal u.tau = (1 + a - b) / 2 - ratReal u.tau := by ring
    dsimp only; rw [h1, h2]; ring
  | v =>
    have h3 : (1 + -a + b) / 2 - ratReal u.tau = (1 - a + b) / 2 - ratReal u.tau := by ring
    have h4 : (1 - -a + b) / 2 - ratReal u.tau = (1 + a + b) / 2 - ratReal u.tau := by ring
    dsimp only; rw [h3, h4]; ring
  | f =>
    have h5 : (1 + -a + r0 * b) / 2 - ratReal u.tau = (1 - a + r0 * b) / 2 - ratReal u.tau := by ring
    have h6 : (1 - -a - r0 * b) / 2 - ratReal u.tau = (1 + a - r0 * b) / 2 - ratReal u.tau := by ring
    have h7 : (1 + -a - r0 * b) / 2 - ratReal u.tau = (1 - a - r0 * b) / 2 - ratReal u.tau := by ring
    have h8 : (1 - -a + r0 * b) / 2 - ratReal u.tau = (1 + a + r0 * b) / 2 - ratReal u.tau := by ring
    dsimp only; rw [h5, h6, h7, h8]; ring

private lemma qMulN_valid_inv {a b : QInt} (h : (qMulN a b).valid = true) :
    a.valid = true ∧ b.valid = true := by
  have hnot0 : ∀ x y : QInt, x.d = 0 ∨ y.d = 0 → (qMulN x y).valid = false := by
    intro x y hxy
    have hd0 : (qMulN x y).d = 0 := by
      unfold qMulN qNorm qMul
      have hmul0 : Nat.mul x.d y.d = 0 := by
        rcases hxy with hx | hy
        · simp [hx, Nat.mul_eq]
        · simp [hy, Nat.mul_eq]
      simp only [hmul0, Nat.gcd_zero_right]
      cases (x.n * y.n).natAbs.beq 0
      · simp [YuQ9.Cert.bsel]
      · simp [YuQ9.Cert.bsel]
    simp only [QInt.valid, hd0]; rfl
  constructor
  · cases ha : a.valid
    · have h0 : a.d = 0 := by have := (QInt.valid_iff a).not.mp (by rw [ha]; decide); omega
      rw [hnot0 a b (Or.inl h0)] at h; cases h
    · rfl
  · cases hb : b.valid
    · have h0 : b.d = 0 := by have := (QInt.valid_iff b).not.mp (by rw [hb]; decide); omega
      rw [hnot0 a b (Or.inr h0)] at h; cases h
    · rfl

private lemma checkOneHinge_sound {exp : QInt × QInt × QInt × QInt} {h : HingeSpec}
    (hok : checkOneHinge exp h = true) (hw_nn : 0 ≤ exp.2.2.2.toReal) (a b : ℝ) :
    exp.2.2.2.toReal * max 0 (exp.1.toReal + exp.2.1.toReal * a + exp.2.2.1.toReal * b) =
      ((h.wNum : ℝ) / (h.wDen : ℝ)) * max 0 (evalLineI h.line a b) := by
  rcases exp with ⟨c0, ca, cb, wEff⟩
  dsimp only at hw_nn ⊢
  unfold checkOneHinge at hok
  obtain ⟨hwle, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
  obtain ⟨hc0, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
  obtain ⟨hca, hcb⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
  set wSp : QInt := ⟨h.wNum, h.wDen⟩
  have hwSp_v : wSp.valid = true := (YuQ9.Cert.qLe_sound hwle).2.1
  have hwSp_nn : 0 ≤ wSp.toReal := by simpa using (YuQ9.Cert.qLe_sound hwle).2.2
  have heq0 := (YuQ9.Cert.qEq_sound hc0).2.2
  have heqa := (YuQ9.Cert.qEq_sound hca).2.2
  have heqb := (YuQ9.Cert.qEq_sound hcb).2.2
  have ⟨hwv, hc0v⟩ := qMulN_valid_inv (YuQ9.Cert.qEq_sound hc0).2.1
  have ⟨_, hcav⟩ := qMulN_valid_inv (YuQ9.Cert.qEq_sound hca).2.1
  have ⟨_, hcbv⟩ := qMulN_valid_inv (YuQ9.Cert.qEq_sound hcb).2.1
  rw [qMulN_toReal hwSp_v (QInt.ofInt_valid _), qMulN_toReal hwv hc0v, QInt.ofInt_toReal] at heq0
  rw [qMulN_toReal hwSp_v (QInt.ofInt_valid _), qMulN_toReal hwv hcav, QInt.ofInt_toReal] at heqa
  rw [qMulN_toReal hwSp_v (QInt.ofInt_valid _), qMulN_toReal hwv hcbv, QInt.ofInt_toReal] at heqb
  rw [mul_max_of_nonneg _ _ hw_nn, mul_zero]
  change _ = wSp.toReal * max 0 (evalLineI h.line a b)
  rw [mul_max_of_nonneg _ _ hwSp_nn, mul_zero]
  congr 1
  unfold evalLineI
  linear_combination -(heq0 + a * heqa + b * heqb)

private lemma checkHingeList_sound :
    ∀ {exps : List (QInt × QInt × QInt × QInt)} {hs : List HingeSpec},
      checkHingeList exps hs = true →
      (∀ e ∈ exps, 0 ≤ e.2.2.2.toReal) →
      ∀ a b : ℝ,
        (exps.map fun (c0, ca, cb, wEff) =>
          wEff.toReal * max 0 (c0.toReal + ca.toReal * a + cb.toReal * b)).sum = evalHinges hs a b
  | [], [], _, _, _, _ => by simp [evalHinges]
  | e :: es, h :: hs, hok, hnn, a, b => by
    unfold checkHingeList at hok
    obtain ⟨h1, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
    change e.2.2.2.toReal * max 0 (e.1.toReal + e.2.1.toReal * a + e.2.2.1.toReal * b) +
        (es.map fun (c0, ca, cb, wEff) =>
          wEff.toReal * max 0 (c0.toReal + ca.toReal * a + cb.toReal * b)).sum =
      ((h.wNum : ℝ) / (h.wDen : ℝ)) * max 0 (evalLineI h.line a b) + evalHinges hs a b
    rw [checkOneHinge_sound h1 (hnn e (List.mem_cons_self ..)) a b,
        checkHingeList_sound h2 (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) a b]
  | [], _ :: _, h, _, _, _ => by simp [checkHingeList] at h
  | _ :: _, [], h, _, _, _ => by simp [checkHingeList] at h

theorem expandLorenzHinges_sound {r0 : QInt} (hr0 : r0.valid = true) :
    ∀ {lorenz : List LorenzCutUse} {hs : List HingeSpec},
      (∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true) →
      checkHingeList (expandLorenzHinges r0 lorenz) hs = true →
      ∀ a b : ℝ,
        (lorenz.map fun u => lorenzCutPolyReal r0.toReal u a b).sum = evalHinges hs a b := by
  intro lorenz hs hvalid hcheck a b
  have hexp : (lorenz.map fun u => lorenzCutPolyReal r0.toReal u a b).sum =
      ((expandLorenzHinges r0 lorenz).map fun (c0, ca, cb, wEff) =>
        wEff.toReal * max 0 (c0.toReal + ca.toReal * a + cb.toReal * b)).sum ∧
      ∀ e ∈ expandLorenzHinges r0 lorenz, 0 ≤ e.2.2.2.toReal := by
    clear hcheck
    induction lorenz with
    | nil => simp [expandLorenzHinges]
    | cons u rest ih =>
      obtain ⟨htau_v, hw_le⟩ := hvalid u (List.mem_cons_self ..)
      have hw_v : (rpToQ u.w).valid = true := (Base97Sound.qLe_sound hw_le).2.1
      have hw_nn : 0 ≤ ratReal u.w := by
        have h := (Base97Sound.qLe_sound hw_le).2.2
        rw [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h; exact h
      obtain ⟨ih_sum, ih_nn⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
      unfold expandLorenzHinges
      cases hw0 : intBeq u.w.1 0
      · rw [hbsel_false, show (lorenzExpectedHinges r0 u).append (expandLorenzHinges r0 rest) =
          lorenzExpectedHinges r0 u ++ expandLorenzHinges r0 rest from rfl, List.map_append, List.sum_append]
        have h1 : lorenzCutPolyReal r0.toReal u a b =
            ((lorenzExpectedHinges r0 u).map fun (c0, ca, cb, wEff) =>
              wEff.toReal * max 0 (c0.toReal + ca.toReal * a + cb.toReal * b)).sum ∧
            ∀ e ∈ lorenzExpectedHinges r0 u, 0 ≤ e.2.2.2.toReal := by
          have hq4v : (⟨1, 4⟩ : QInt).valid = true := rfl
          have hq4r : (⟨1, 4⟩ : QInt).toReal = 1 / 4 := by simp [QInt.toReal]
          have htau_qv : (rpToQ u.tau).valid = true := htau_v
          cases hc : u.ch <;> unfold lorenzCutPolyReal lorenzExpectedHinges <;> simp only [hc]
          · refine ⟨?_, fun e he => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                qNeg_toReal, QInt.zero_toReal, QInt.one_toReal, rpToQ_toReal]
              congr 2; ring
            · simp only [List.mem_singleton] at he; subst he; exact hw_nn
          · refine ⟨?_, fun e he => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                qSubN_toReal QInt.one_valid htau_qv, QInt.zero_toReal, QInt.one_toReal,
                QInt.ofInt_toReal, rpToQ_toReal]
              push_cast; congr 2; ring
            · simp only [List.mem_singleton] at he; subst he; exact hw_nn
          · have hst := qSubN_toReal QInt.half_valid htau_qv
            have hw2 := qMulN_toReal QInt.half_valid hw_v
            have hmh := qMulN_toReal QInt.half_valid (QInt.ofInt_valid (-1))
            refine ⟨?_, fun e he => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                hst, hw2, hmh, qNeg_toReal, QInt.half_toReal, QInt.ofInt_toReal, rpToQ_toReal]
              push_cast
              have e1 : 1 / 2 - ratReal u.tau + 1 / 2 * a + -(1 / 2) * b = (1 + a - b) / 2 - ratReal u.tau := by ring
              have e2 : 1 / 2 - ratReal u.tau + -(1 / 2) * a + -(1 / 2) * b = (1 - a - b) / 2 - ratReal u.tau := by ring
              have e3 : 1 / 2 * (-1 : ℝ) = -(1 / 2) := by ring
              rw [e3, e1, e2]; ring
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> (rw [hw2, QInt.half_toReal, rpToQ_toReal]; linarith)
          · have hst := qSubN_toReal QInt.half_valid htau_qv
            have hw2 := qMulN_toReal QInt.half_valid hw_v
            refine ⟨?_, fun e he => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                hst, hw2, qNeg_toReal, QInt.half_toReal, rpToQ_toReal]
              have e1 : 1 / 2 - ratReal u.tau + 1 / 2 * a + 1 / 2 * b = (1 + a + b) / 2 - ratReal u.tau := by ring
              have e2 : 1 / 2 - ratReal u.tau + -(1 / 2) * a + 1 / 2 * b = (1 - a + b) / 2 - ratReal u.tau := by ring
              rw [e1, e2]; ring
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> (rw [hw2, QInt.half_toReal, rpToQ_toReal]; linarith)
          · have hst := qSubN_toReal QInt.half_valid htau_qv
            have hw4 := qMulN_toReal hq4v hw_v
            have hr0h := qMulN_toReal QInt.half_valid hr0
            refine ⟨?_, fun e he => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                hst, hw4, hr0h, hq4r, qNeg_toReal, QInt.half_toReal, rpToQ_toReal]
              have e1 : (1 / 2 - ratReal u.tau) + 1 / 2 * a + 1 / 2 * r0.toReal * b =
                  (1 + a + r0.toReal * b) / 2 - ratReal u.tau := by ring
              have e2 : (1 / 2 - ratReal u.tau) + -(1 / 2) * a + -(1 / 2 * r0.toReal) * b =
                  (1 - a - r0.toReal * b) / 2 - ratReal u.tau := by ring
              have e3 : (1 / 2 - ratReal u.tau) + 1 / 2 * a + -(1 / 2 * r0.toReal) * b =
                  (1 + a - r0.toReal * b) / 2 - ratReal u.tau := by ring
              have e4 : (1 / 2 - ratReal u.tau) + -(1 / 2) * a + 1 / 2 * r0.toReal * b =
                  (1 - a + r0.toReal * b) / 2 - ratReal u.tau := by ring
              rw [e1, e2, e3, e4]; ring
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl <;> (rw [hw4, hq4r, rpToQ_toReal]; linarith)
        refine ⟨by rw [List.map_cons, List.sum_cons, h1.1, ih_sum], fun e he => ?_⟩
        rcases List.mem_append.mp he with h | h
        · exact h1.2 e h
        · exact ih_nn e h
      · rw [hbsel_true]
        have hu0 : ratReal u.w = 0 := by
          have : u.w.1 = 0 := (YuQ9.Cert.intBeq_iff _ _).mp hw0
          simp [ratReal, this]
        have hl0 : lorenzCutPolyReal r0.toReal u a b = 0 := by
          cases hc : u.ch <;> unfold lorenzCutPolyReal <;> simp [hc, hu0]
        exact ⟨by rw [List.map_cons, List.sum_cons, hl0, zero_add, ih_sum], ih_nn⟩
  rw [hexp.1]
  exact checkHingeList_sound hcheck hexp.2 a b

/-! ## 2. `FourierSection` Bridge & Fourier Cut / Exclusion Hypotheses -/

/-- Level-1 Fourier coefficient of a monotone function is nonnegative (`fc f {i} ≥ 0`). -/
lemma fc_singleton_nonneg_of_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) : 0 ≤ fc f {i} := by
  unfold fc E
  apply div_nonneg _ (by positivity)
  have hpart : ∑ x : ι → Bool, f x * chi {i} x =
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool => x i = true),
        (f x - f (Function.update x i false)) := by
    set S_t := Finset.univ.filter (fun x : ι → Bool => x i = true)
    set S_f := Finset.univ.filter (fun x : ι → Bool => x i = false)
    have hsplit : (Finset.univ : Finset (ι → Bool)) = S_t ∪ S_f := by
      ext x; simp [S_t, S_f]
    have hdisj : Disjoint S_t S_f := by
      rw [Finset.disjoint_left]; intro x ht hf
      simp only [S_t, S_f, Finset.mem_filter, Finset.mem_univ, true_and] at ht hf
      rw [ht] at hf; cases hf
    rw [hsplit, Finset.sum_union hdisj]
    have hbij : ∑ x ∈ S_f, f x * chi {i} x = ∑ x ∈ S_t, (-f (Function.update x i false)) := by
      refine Finset.sum_bij (fun x _ => Function.update x i true) ?_ ?_ ?_ ?_
      · intro x _; simp [S_t]
      · intro x hx y hy hxy
        have hxf : x i = false := (Finset.mem_filter.mp hx).2
        have hyf : y i = false := (Finset.mem_filter.mp hy).2
        funext j
        by_cases hji : j = i
        · subst hji; rw [hxf, hyf]
        · have := congrFun hxy j; simpa [Function.update, hji] using this
      · intro y hy
        refine ⟨Function.update y i false, by simp [S_f], ?_⟩
        funext j; by_cases hji : j = i
        · subst hji; simp [(Finset.mem_filter.mp hy).2]
        · simp [Function.update, hji]
      · intro x hx
        have hxf : x i = false := (Finset.mem_filter.mp hx).2
        have hupd : Function.update (Function.update x i true) i false = x := by
          funext j; by_cases hji : j = i
          · subst hji; simp [hxf]
          · simp [Function.update, hji]
        rw [hupd, chi_singleton, hxf]; simp [sgn]
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxt : x i = true := (Finset.mem_filter.mp hx).2
    rw [chi_singleton, hxt]; simp [sgn]; ring
  rw [hpart]
  refine Finset.sum_nonneg fun x _ => ?_
  have hle : Function.update x i false ≤ x := fun j => by
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update, hji]
  linarith [hmono hle]

/-- Convert `sectionLawOfFin hbal hbool hmono hmax` into a `YuQ9.Fourier.FourierSection` with
identical `(c, d, β, v, Y)` fields! -/
noncomputable def fourierSectionOfFin {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g)
    (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀}) :
    FourierSection { j : Fin N // j ≠ i₀ } where
  c := (sectionLawOfFin hbal hbool hmono hmax).c
  d := (sectionLawOfFin hbal hbool hmono hmax).d
  hc_vals := (sectionLawOfFin hbal hbool hmono hmax).hc_vals
  hd_vals := (sectionLawOfFin hbal hbool hmono hmax).hd_vals
  hcd := (sectionLawOfFin hbal hbool hmono hmax).hcd
  hc_bal := (sectionLawOfFin hbal hbool hmono hmax).hc_bal
  hfib_mono := fun j => by
    set S := sectionLawOfFin hbal hbool hmono hmax
    have hmono_pos : Monotone (fun z => S.c z + S.d z) := by
      intro z1 z2 hz
      dsimp only
      have h1 : ∀ z, S.c z + S.d z = pullSplit i₀ g (QStab.HC.ocons true z) := fun z => by
        simp [S, sectionLawOfFin, SectionLaw.ofBalancedBoolean]; ring
      rw [h1 z1, h1 z2]
      apply hmono; intro k
      simp only [Function.comp_apply, splitCoordEquiv, Equiv.coe_fn_symm_mk]
      split_ifs with hk
      · exact le_rfl
      · exact hz ⟨k, hk⟩
    have hmono_neg : Monotone (fun z => S.c z - S.d z) := by
      intro z1 z2 hz
      dsimp only
      have h1 : ∀ z, S.c z - S.d z = pullSplit i₀ g (QStab.HC.ocons false z) := fun z => by
        simp [S, sectionLawOfFin, SectionLaw.ofBalancedBoolean]; ring
      rw [h1 z1, h1 z2]
      apply hmono; intro k
      simp only [Function.comp_apply, splitCoordEquiv, Equiv.coe_fn_symm_mk]
      split_ifs with hk
      · exact le_rfl
      · exact hz ⟨k, hk⟩
    have hp : 0 ≤ fc (fun z => S.c z + S.d z) {j} := fc_singleton_nonneg_of_monotone hmono_pos j
    have hn : 0 ≤ fc (fun z => S.c z - S.d z) {j} := fc_singleton_nonneg_of_monotone hmono_neg j
    have hadd : fc (fun z => S.c z + S.d z) {j} = fc S.c {j} + fc S.d {j} := by
      unfold fc
      have : (fun z => (S.c z + S.d z) * chi {j} z) = fun z => S.c z * chi {j} z + S.d z * chi {j} z :=
        funext fun z => by ring
      rw [this, E_add]
    have hsub : fc (fun z => S.c z - S.d z) {j} = fc S.c {j} - fc S.d {j} := by
      unfold fc
      have : (fun z => (S.c z - S.d z) * chi {j} z) = fun z => S.c z * chi {j} z + (-1 : ℝ) * (S.d z * chi {j} z) :=
        funext fun z => by ring
      rw [this, E_add, E_smul]; ring
    rw [hadd] at hp; rw [hsub] at hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  hmax_coord := fun j => (le_abs_self _).trans ((sectionLawOfFin hbal hbool hmono hmax).hc_fc_le j)

/-- Validity predicate for a global 2D affine Fourier cut entry `e : FourierCutEntry`
(matches `YuQ9.Cert.FourierEval.checkFourierCut` verbatim!). -/
def FourierCutValid (e : FourierCutEntry) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : FourierSection ι),
    ratReal e.bLo ≤ S.β → S.β ≤ ratReal e.bHi →
    ratReal e.vLo ≤ S.v → S.v ≤ ratReal e.vHi →
    match e.obj with
    | .w1d =>
        S.W1d + ratReal e.gB * (S.β - ratReal e.bLo) + ratReal e.gV * (S.v - ratReal e.vLo) ≤
          ratReal e.uGlob
    | .coupled m =>
        ratReal m * S.W1d - 2 * S.S4c +
          ratReal e.gB * (S.β - ratReal e.bLo) + ratReal e.gV * (S.v - ratReal e.vLo) ≤
          ratReal e.uGlob

/-- Validity predicate for a `fourier_w1d` box exclusion entry `e : FourierExclEntry`
(matches `YuQ9.Cert.FourierEval.checkFourierExcl` verbatim!). -/
def FourierExclValid (e : FourierExclEntry) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : FourierSection ι),
    ratReal e.bLo ≤ S.β → S.β ≤ ratReal e.bHi →
    ratReal e.vLo ≤ S.v → S.v ≤ ratReal e.vHi →
    False

/-- Exact real polynomial of Fourier row `rowIdx ∈ {98, 115..132}` at anchor `bp.r0`. -/
noncomputable def fourierRowPolyReal (bp : BoxParams) (rowIdx : ℕ) (e : FourierCutEntry)
    (_c d _a b y : ℝ) : ℝ :=
  let r0 := ratReal bp.r0
  let Blo := ratReal bp.bLo; let Bhi := ratReal bp.bHi
  let Vlo := ratReal bp.vLo; let Vhi := ratReal bp.vHi
  let gB := ratReal e.gB; let gV := ratReal e.gV
  let mW := (1 - r0 ^ 4) * (Blo + Bhi) + r0 ^ 4
  let mTilt := (1 - r0 ^ 2) * (Blo + Bhi)
  let mDb := (1 - r0 ^ 2) * (Blo + Bhi) + r0 ^ 2
  if rowIdx = 98 then
    b ^ 2 - mW * d + (r0 ^ 2 - r0 ^ 4) * (gB * d + gV * y ^ 2)
  else if rowIdx = 115 then
    b ^ 2 - r0 ^ 2 * (d * b) - mTilt * d + r0 ^ 2 * (1 - r0) * (gB * d + gV * y ^ 2)
  else if rowIdx = 116 then
    d * b - mDb * d + (r0 - r0 ^ 2) * (gB * d + gV * y ^ 2)
  else if rowIdx = 117 then
    y ^ 4 - 3 * (Vlo + Vhi) * y ^ 2 + gB * d + gV * y ^ 2
  else
    let off0 := rowIdx - 118
    let mS := ratReal (ey4SlopeRP (off0 / 3))
    let y4eff := y ^ 4 - 3 * (Vlo + Vhi) * y ^ 2 + gB * d + gV * y ^ 2
    if off0 % 3 = 0 then
      (b ^ 2 - r0 ^ 2 * (d * b)) - mTilt * d + (r0 ^ 2 * (1 - r0) / mS) * y4eff
    else if off0 % 3 = 1 then
      b ^ 2 - mW * d + ((r0 ^ 2 - r0 ^ 4) / mS) * y4eff
    else
      d * b - mDb * d + ((r0 - r0 ^ 2) / mS) * y4eff

/-- Exact real RHS upper bound of Fourier row `rowIdx ∈ {98, 115..132}`. -/
noncomputable def fourierRowRhsReal (bp : BoxParams) (rowIdx : ℕ) (e : FourierCutEntry) : ℝ :=
  let r0 := ratReal bp.r0
  let Blo := ratReal bp.bLo; let Bhi := ratReal bp.bHi
  let Vlo := ratReal bp.vLo; let Vhi := ratReal bp.vHi
  let u := ratReal e.uGlob; let gB := ratReal e.gB; let gV := ratReal e.gV
  let shift := gB * Blo + gV * Vlo
  if rowIdx = 98 then
    -(1 - r0 ^ 4) * (Blo * Bhi) + (r0 ^ 2 - r0 ^ 4) * (u + shift)
  else if rowIdx = 115 then
    -(1 - r0 ^ 2) * (Blo * Bhi) + r0 ^ 2 * (1 - r0) * (u + shift)
  else if rowIdx = 116 then
    -(1 - r0 ^ 2) * (Blo * Bhi) + (r0 - r0 ^ 2) * (u + shift)
  else if rowIdx = 117 then
    -3 * Vlo * Vhi + u + shift
  else
    let off0 := rowIdx - 118
    let mS := ratReal (ey4SlopeRP (off0 / 3))
    let rhsBase := u - 3 * Vlo * Vhi + shift
    if off0 % 3 = 0 then
      -(1 - r0 ^ 2) * (Blo * Bhi) + (r0 ^ 2 * (1 - r0) / mS) * rhsBase
    else if off0 % 3 = 1 then
      -(1 - r0 ^ 4) * (Blo * Bhi) + ((r0 ^ 2 - r0 ^ 4) / mS) * rhsBase
    else
      -(1 - r0 ^ 2) * (Blo * Bhi) + ((r0 - r0 ^ 2) / mS) * rhsBase

lemma fourierRowPolyReal_reflect (bp : BoxParams) (rowIdx : ℕ) (e : FourierCutEntry)
    (c d a b y : ℝ) :
    fourierRowPolyReal bp rowIdx e (-c) d (-a) b (-y) =
      fourierRowPolyReal bp rowIdx e c d a b y := by
  unfold fourierRowPolyReal; split_ifs <;> ring

private lemma ey4SlopeRP_spec (k : ℕ) :
    (rpToQ (ey4SlopeRP k)).valid = true ∧ (rpToQ (ey4SlopeRP k)).n ≠ 0 ∧
    0 < ratReal (ey4SlopeRP k) := by
  match k with
  | 0 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | 1 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | 2 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | 3 => exact ⟨rfl, by decide, by unfold ey4SlopeRP ratReal; norm_num⟩
  | _ + 4 =>
    change (⟨7, 2⟩ : QInt).valid = true ∧ (⟨7, 2⟩ : QInt).n ≠ 0 ∧ 0 < ratReal (7, 2)
    exact ⟨rfl, by decide, by unfold ratReal; norm_num⟩

private lemma listGet?_mem_bridge {α : Type} : ∀ {l : List α} {i : ℕ} {x : α},
    listGet? l i = some x → x ∈ l
  | [], _, _, h => by simp [listGet?] at h
  | _ :: _, 0, _, h => by simp [listGet?] at h; subst h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (listGet?_mem_bridge h)

private lemma lookupFourierCut_spec {bp : BoxParams} {fTable : List FourierCutEntry}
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
    cases hget : listGet? fTable u.cutIdx with
    | none => rw [hget] at h; cases h
    | some e0 =>
      rw [hget] at h
      dsimp only at h
      cases hok : band (Base97Eval.qLe (0, 1) u.w)
          (band (Base97Eval.qEq e0.bLo bp.bLo)
          (band (Base97Eval.qEq e0.bHi bp.bHi)
          (band (Base97Eval.qEq e0.vLo bp.vLo)
          (band (Base97Eval.qEq e0.vHi bp.vHi)
          (band (fourierObjEq e0.obj expObj)
          (band (Base97Eval.qValid e0.uGlob)
          (band (Base97Eval.qValid e0.gB) (Base97Eval.qValid e0.gV))))))))
      · rw [hok, hbsel_false] at h; cases h
      · rw [hok, hbsel_true] at h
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
        refine ⟨listGet?_mem_bridge hget, hw,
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

private lemma E_fourierRowPolyReal_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v)
    {fTable : List FourierCutEntry} {u : FourierRowUse} {e : FourierCutEntry}
    (hlook : lookupFourierCut bp fTable u = some e) (hvalid : FourierCutValid e) :
    E (fun z => fourierRowPolyReal bp u.rowIdx e (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z)) ≤
      fourierRowRhsReal bp u.rowIdx e := by
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0 : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  have hr01 : ratReal bp.r0 ≤ 1 := hord.1.2.2.2
  obtain ⟨_, _, hbLo, hbHi, hvLo, hvHi, _, _, _, hidx, hobj⟩ := lookupFourierCut_spec hlook
  have hcut := hvalid S (by rw [hbLo]; exact hbp.hb_lo) (by rw [hbHi]; exact hbp.hb_hi)
                        (by rw [hvLo]; exact hbp.hv_lo) (by rw [hvHi]; exact hbp.hv_hi)
  rw [hbLo, hvLo] at hcut
  rcases hidx with h98 | h115 | h116 | h117 | ⟨h118, h132⟩
  · rw [h98] at hobj ⊢
    have heobj : e.obj = .w1d := by
      rw [show fourierRowExpectedObj 98 = some .w1d from rfl] at hobj; exact hobj
    rw [heobj] at hcut
    unfold fourierRowPolyReal fourierRowRhsReal
    simp only [↓reduceIte]
    exact (S.row98_tilted hr0 hrr0 hr01 hbp.hb_lo hbp.hb_hi hcut).trans_eq (by ring)
  · rw [h115] at hobj ⊢
    have heobj : e.obj = .w1d := by
      rw [show fourierRowExpectedObj 115 = some .w1d from rfl] at hobj; exact hobj
    rw [heobj] at hcut
    unfold fourierRowPolyReal fourierRowRhsReal
    simp only [Nat.reduceEqDiff, ↓reduceIte]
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
    unfold fourierRowPolyReal fourierRowRhsReal
    simp only [Nat.reduceEqDiff, ↓reduceIte]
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
    unfold fourierRowPolyReal fourierRowRhsReal
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h := S.row117_EY4 (B_lo := ratReal bp.bLo) (V_lo := ratReal bp.vLo) (V_hi := ratReal bp.vHi)
      (g_Bd := ratReal e.gB) (g_Vd := ratReal e.gV) (d0_min := -ratReal e.uGlob)
      hbp.hv_lo hbp.hv_hi (by linarith)
    linarith
  · have hne : u.rowIdx ≠ 98 ∧ u.rowIdx ≠ 115 ∧ u.rowIdx ≠ 116 ∧ u.rowIdx ≠ 117 := by omega
    have hexp : fourierRowExpectedObj u.rowIdx = some (.coupled (ey4SlopeRP ((u.rowIdx - 118) / 3))) := by
      unfold fourierRowExpectedObj
      have hb1 : bor (Nat.beq u.rowIdx 98) (bor (Nat.beq u.rowIdx 115) (Nat.beq u.rowIdx 116)) = false := by
        simp [bor, YuQ9.Cert.bor, nat_beq_false' hne.1, nat_beq_false' hne.2.1, nat_beq_false' hne.2.2.1]
      have hb2 : Nat.beq u.rowIdx 117 = false := nat_beq_false' hne.2.2.2
      have hb3 : band (Nat.ble 118 u.rowIdx) (Nat.ble u.rowIdx 132) = true := by
        rw [band, YuQ9.Cert.band_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨h118, h132⟩
      simp [hb1, hb2, hb3]
    rw [hexp] at hobj
    obtain ⟨m', hm', hm'r⟩ := hobj
    rw [hm'] at hcut; dsimp only at hcut
    rw [hm'r] at hcut
    have hm_pos : 0 < ratReal (ey4SlopeRP ((u.rowIdx - 118) / 3)) := (ey4SlopeRP_spec _).2.2
    unfold fourierRowPolyReal fourierRowRhsReal
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
    split_ifs with h0 h1
    · exact (S.rows118_132_coupled_115 hr0 hrr0 hr01 hm_pos hbp.hb_lo hbp.hb_hi hbp.hv_lo hbp.hv_hi hcut).trans_eq (by ring)
    · exact (S.rows118_132_coupled_98 hr0 hrr0 hr01 hm_pos hbp.hb_lo hbp.hb_hi hbp.hv_lo hbp.hv_hi hcut).trans_eq (by ring)
    · exact (S.rows118_132_coupled_116 hr0 hrr0 hr01 hm_pos hbp.hb_lo hbp.hb_hi hbp.hv_lo hbp.hv_hi hcut).trans_eq (by ring)

private lemma fourierRowExactPoly_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {fTable : List FourierCutEntry} {u : FourierRowUse} {e : FourierCutEntry}
    (hlook : lookupFourierCut bp fTable u = some e) (st : SrcState) :
    (fourierRowExactPoly bp u.rowIdx e st).Sound
      (fun a b y => fourierRowPolyReal bp u.rowIdx e st.cReal st.dReal a b y) := by
  obtain ⟨_, _, hr0v, hbLov, hbHiv, hvLov, hvHiv, _⟩ := boxParams_qValid hbp
  obtain ⟨_, _, _, _, _, _, _, hgBv, hgVv, hidx, _⟩ := lookupFourierCut_spec hlook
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
      hmWr, hr02r, hr04r, rpToQ_toReal]
    ring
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
      hmTiltr, hr02r, rpToQ_toReal, hdr]
    ring
  · rw [h116]; simp only [Nat.beq_refl, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 116 98 = false by rfl, show Nat.beq 116 115 = false by rfl]
    have hcv := qSubN_valid hr0v hr02v
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, _,
      Bmem_mul (Bmem_qIntToB _) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qAddN_toReal (qNeg_valid hmDbv) (qMulN_valid hcv hgB_qv), qNeg_toReal,
      qMulN_toReal hcv hgB_qv, qMulN_toReal hcv hgV_qv, qSubN_toReal hr0v hr02v,
      hmDbr, hr02r, rpToQ_toReal, hdr]
    ring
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
    obtain ⟨hmv, hmne, _⟩ := ey4SlopeRP_spec ((u.rowIdx - 118) / 3)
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
        hmTiltr, hαr, hy2r, hr02r, rpToQ_toReal, hdr]
      ring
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
          qMulN_toReal hαv hgB_qv, qMulN_toReal hαv hy2v, hmWr, hαr, hy2r, rpToQ_toReal]
        ring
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
          qMulN_toReal hαv hgB_qv, qMulN_toReal hαv hy2v, hmDbr, hαr, hy2r, rpToQ_toReal, hdr]
        ring

private lemma fourierRowRhsB_Bmem {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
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
    have h := Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr04) hbP))
      (Bmem_mul (Bmem_sub hr02 hr04) (Bmem_add hu hsh))
    exact Bmem_rw' h (by ring)
  have h98b := nat_beq_false' h98
  by_cases h115 : rowIdx = 115
  · subst h115; simp only [h98, h98b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr02) hbP))
      (Bmem_mul (Bmem_mul hr02 (Bmem_sub Bmem_one hr0)) (Bmem_add hu hsh))
    exact Bmem_rw' h (by ring)
  have h115b := nat_beq_false' h115
  by_cases h116 : rowIdx = 116
  · subst h116; simp only [h98, h98b, h115, h115b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_add (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr02) hbP))
      (Bmem_mul (Bmem_sub hr0 hr02) (Bmem_add hu hsh))
    exact Bmem_rw' h (by ring)
  have h116b := nat_beq_false' h116
  by_cases h117 : rowIdx = 117
  · subst h117; simp only [h98, h98b, h115, h115b, h116, h116b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_add (Bmem_add h3v hu) hsh
    exact Bmem_rw' h (by ring)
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

/-! ## 3. `weven`, `ep3`, and `lorenz` Auxiliary Cut Soundness -/

/-- Exact real polynomial of the three `weven` spectral rows. -/
noncomputable def wevenPolyReal (r0 : ℝ) (wev : WevenLeafSpec) (c d a _b y : ℝ) : ℝ :=
  ratReal wev.w1 * (a ^ 2 + r0 ^ 6 * d - (r0 ^ 2 - r0 ^ 6) * y ^ 2) +
  ratReal wev.w2 * (c * a + r0 ^ 3 * d - (r0 - r0 ^ 3) * y ^ 2) +
  ratReal wev.w3 * (a ^ 2 - r0 ^ 3 * (c * a) - (r0 ^ 2 - r0 ^ 4) * y ^ 2)

lemma wevenPolyReal_reflect (r0 : ℝ) (wev : WevenLeafSpec) (c d a b y : ℝ) :
    wevenPolyReal r0 wev (-c) d (-a) b (-y) = wevenPolyReal r0 wev c d a b y := by
  unfold wevenPolyReal; ring

private lemma wevenExactPoly_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {wev : WevenLeafSpec} (hw1 : Base97Eval.qValid wev.w1 = true)
    (hw2 : Base97Eval.qValid wev.w2 = true) (hw3 : Base97Eval.qValid wev.w3 = true)
    (st : SrcState) {acc : DualPolyAcc} {P : ℝ → ℝ → ℝ → ℝ} (hacc : acc.Sound P) :
    (wevenExactPoly bp wev st acc).Sound
      (fun a b y => P a b y + wevenPolyReal (ratReal bp.r0) wev st.cReal st.dReal a b y) := by
  obtain ⟨_, _, hr0v, _, _, _, _, _⟩ := boxParams_qValid hbp
  have hcv := srcCQ_valid st; have hcr := srcCQ_toReal st; have hdB := st.Bmem_dB; have hr0B := hbp.r0B_ok
  have hr02v := qPow_valid hr0v 2; have hr03v := qMulN_valid hr02v hr0v
  have hr04v := qPow_valid hr02v 2; have hr06v := qMulN_valid hr04v hr02v
  have hr02r : (qPow (rpToQ bp.r0) 2).toReal = ratReal bp.r0 ^ 2 := qPow_toReal hr0v 2
  have hr03r : (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)).toReal = ratReal bp.r0 ^ 3 := by
    rw [qMulN_toReal hr02v hr0v, hr02r]; rfl
  have hr04r : (qPow (qPow (rpToQ bp.r0) 2) 2).toReal = ratReal bp.r0 ^ 4 := by
    rw [qPow_toReal hr02v 2, hr02r]; ring
  have hr06r : (qMulN (qPow (qPow (rpToQ bp.r0) 2) 2) (qPow (rpToQ bp.r0) 2)).toReal = ratReal bp.r0 ^ 6 := by
    rw [qMulN_toReal hr04v hr02v, hr04r, hr02r]; ring
  have hp1 : DualPolyAcc.Sound
      { fTerms := [(2, 0, QInt.one)], aTerms := [], bTerms := []
        cTerms := [(2, qNeg (qSubN (qPow (rpToQ bp.r0) 2)
          (qMulN (qPow (qPow (rpToQ bp.r0) 2) 2) (qPow (rpToQ bp.r0) 2))))]
        c00B := B.mul (B.powNat bp.r0B 6) st.dB }
      (fun a _ y => a ^ 2 + ratReal bp.r0 ^ 6 * st.dReal - (ratReal bp.r0 ^ 2 - ratReal bp.r0 ^ 6) * y ^ 2) := by
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      _, Bmem_mul (Bmem_powNat hr0B 6) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qSubN_toReal hr02v hr06v, hr02r, hr06r]
    ring
  have hp2 : DualPolyAcc.Sound
      { fTerms := [(1, 0, srcCQ st)], aTerms := [], bTerms := []
        cTerms := [(2, qNeg (qSubN (rpToQ bp.r0) (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0))))]
        c00B := B.mul (B.powNat bp.r0B 3) st.dB }
      (fun a _ y => st.cReal * a + ratReal bp.r0 ^ 3 * st.dReal - (ratReal bp.r0 - ratReal bp.r0 ^ 3) * y ^ 2) := by
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid,
      _, Bmem_mul (Bmem_powNat hr0B 3) hdB, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal,
      qNeg_toReal, qSubN_toReal hr0v hr03v, hr03r, rpToQ_toReal, hcr]
    ring
  have hp3 : DualPolyAcc.Sound
      { fTerms := [(2, 0, QInt.one), (1, 0, qNeg (qMulN (qMulN (qPow (rpToQ bp.r0) 2) (rpToQ bp.r0)) (srcCQ st)))]
        aTerms := [], bTerms := []
        cTerms := [(2, qNeg (qSubN (qPow (rpToQ bp.r0) 2) (qPow (qPow (rpToQ bp.r0) 2) 2)))]
        c00B := B.zero }
      (fun a _ y => a ^ 2 - ratReal bp.r0 ^ 3 * (st.cReal * a) - (ratReal bp.r0 ^ 2 - ratReal bp.r0 ^ 4) * y ^ 2) := by
    refine ⟨QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, QInt.zero_valid, 0, Bmem_zero, fun a b y => ?_⟩
    unfold evalNonConst evalBiQ evalUniQ evalRhcAcc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QInt.zero_toReal, QInt.one_toReal,
      qNeg_toReal, qMulN_toReal hr03v hcv, qSubN_toReal hr02v hr04v, hr02r, hr03r, hr04r, hcr]
    ring
  have hstep : ∀ (w : RatPair) (acc0 row : DualPolyAcc) (P0 Q0 : ℝ → ℝ → ℝ → ℝ),
      Base97Eval.qValid w = true → acc0.Sound P0 → row.Sound Q0 →
      (bsel (intBeq w.1 0) acc0 (DualPolyAcc.addScaled (rpToQ w) (Base97Eval.qToB w) acc0 row)).Sound
        (fun a b y => P0 a b y + ratReal w * Q0 a b y) := by
    intro w acc0 row P0 Q0 hwv hP0 hQ0
    cases hw0 : intBeq w.1 0
    · rw [hbsel_false]
      exact DualPolyAcc.addScaled_sound hwv (Bmem_qToB w) hP0 hQ0
    · rw [hbsel_true]
      have hwz : ratReal w = 0 := by simp [ratReal, (YuQ9.Cert.intBeq_iff _ _).mp hw0]
      have heq : (fun a b y => P0 a b y + ratReal w * Q0 a b y) = P0 := funext fun a => funext fun b => funext fun y => by
        rw [hwz]; ring
      rw [heq]; exact hP0
  unfold wevenExactPoly
  have ha1 := hstep wev.w1 acc _ P _ hw1 hacc hp1
  have ha2 := hstep wev.w2 _ _ _ _ hw2 ha1 hp2
  have ha3 := hstep wev.w3 _ _ _ _ hw3 ha2 hp3
  refine ⟨ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2.1, ?_⟩
  obtain ⟨c0, hc0, heq⟩ := ha3.2.2.2.2
  refine ⟨c0, hc0, fun a b y => ?_⟩
  rw [← heq a b y]; unfold wevenPolyReal; ring

private lemma wevenEvalRhsB_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v)
    {wev : WevenLeafSpec} (hok : (wevenEvalRhsB bp wev).1 = true) :
    Base97Eval.qValid wev.w1 = true ∧ Base97Eval.qValid wev.w2 = true ∧ Base97Eval.qValid wev.w3 = true ∧
    ∃ rhsR : ℝ,
      E (fun z => wevenPolyReal (ratReal bp.r0) wev (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ rhsR ∧
      Bmem (wevenEvalRhsB bp wev).2 rhsR := by
  unfold wevenEvalRhsB at hok ⊢
  obtain ⟨hokP, hwev_ok⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
  obtain ⟨hsig, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hokP
  obtain ⟨hw1, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
  obtain ⟨hw2, hw3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
  have hw1v := (Base97Sound.qLe_sound hw1).2.1
  have hw2v := (Base97Sound.qLe_sound hw2).2.1
  have hw3v := (Base97Sound.qLe_sound hw3).2.1
  have hw1nn : 0 ≤ ratReal wev.w1 := by
    have h := (Base97Sound.qLe_sound hw1).2.2; rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
  have hw2nn : 0 ≤ ratReal wev.w2 := by
    have h := (Base97Sound.qLe_sound hw2).2.2; rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
  have hw3nn : 0 ≤ ratReal wev.w3 := by
    have h := (Base97Sound.qLe_sound hw3).2.2; rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
  refine ⟨hw1v, hw2v, hw3v, ?_⟩
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0 : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  have hr01 : ratReal bp.r0 ≤ 1 := hord.1.2.2.2
  have hc2 : E (fun z => S.c z ^ 2) = 1 - S.β := by
    have h := E_add (fun z => S.c z ^ 2) S.d
    have h1' : (fun z => S.c z ^ 2 + S.d z) = fun _ => (1 : ℝ) := funext S.hcd
    rw [h1', E_const] at h; unfold SectionLaw.β; linarith
  have hfc_le : ∀ i, |fc S.c {i}| ≤ ratReal bp.bHi := fun i => (S.hc_fc_le i).trans hbp.hb_hi
  obtain ⟨α, _, hEabs, hα_mem⟩ := peanoSteinAlphaBall_sound (fun i => fc S.c {i}) hbp.bHiB_ok hbp.vLoB_ok
    hfc_le hbp.hv_lo
  set wevB := Base97Eval.wevenCapBall bp.bLoB bp.bHiB bp.vLoB bp.vHiB
    (Base97Eval.qToB wev.sigma) (Base97Eval.peanoSteinAlphaBall bp.bHiB bp.vLoB)
  have hW : W_even S.c ≤ wevB.ubOf :=
    wevenCapBall_sound S.hc_vals S.hc_bal hbp.bLoB_ok hbp.bHiB_ok hbp.vLoB_ok hbp.vHiB_ok
      (Bmem_qToB wev.sigma) hα_mem hc2 hbp.hb_lo hfc_le hbp.hv_lo hbp.hv_hi hEabs hwev_ok
  have hwevB_mem : Bmem wevB wevB.ubOf := fun _ => Bin_ubOf wevB
  set r0 := ratReal bp.r0
  set W := wevB.ubOf
  set rhs1 := r0 ^ 6 + (r0 ^ 4 - r0 ^ 6) * W
  set rhs2 := r0 ^ 3 + (r0 ^ 2 - r0 ^ 3) * W
  set rhs3 := (r0 ^ 4 - r0 ^ 5) * W
  refine ⟨ratReal wev.w1 * rhs1 + ratReal wev.w2 * rhs2 + ratReal wev.w3 * rhs3, ?_, ?_⟩
  · have he1 := weven_spectral_row1 hr0 hrr0 hr01 S.hcd S.hc_bal hW
    have he2 := weven_spectral_row2 hr0 hrr0 hr01 S.hcd S.hc_bal hW
    have he3 := weven_spectral_row3 hr0 hrr0 hr01 S.hc_bal hW
    unfold wevenPolyReal
    rw [E_add, E_add, E_smul, E_smul, E_smul]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left he1 hw1nn)
      (mul_le_mul_of_nonneg_left he2 hw2nn))
      (mul_le_mul_of_nonneg_left he3 hw3nn)
  · have hm1 : Bmem (Base97Eval.wevenRow1RhsBall bp.r0B wevB) rhs1 := by
      unfold Base97Eval.wevenRow1RhsBall; rw [B.withStrict_eq, B.withStrict_eq]
      exact Bmem_add (Bmem_powNat hbp.r0B_ok 6)
        (Bmem_mul (Bmem_sub (Bmem_powNat hbp.r0B_ok 4) (Bmem_powNat hbp.r0B_ok 6)) hwevB_mem)
    have hm2 : Bmem (Base97Eval.wevenRow2RhsBall bp.r0B wevB) rhs2 := by
      unfold Base97Eval.wevenRow2RhsBall; rw [B.withStrict_eq, B.withStrict_eq]
      exact Bmem_add (Bmem_powNat hbp.r0B_ok 3)
        (Bmem_mul (Bmem_sub (Bmem_sq hbp.r0B_ok) (Bmem_powNat hbp.r0B_ok 3)) hwevB_mem)
    have hm3 : Bmem (Base97Eval.wevenRow3RhsBall bp.r0B wevB) rhs3 := by
      unfold Base97Eval.wevenRow3RhsBall; rw [B.withStrict_eq, B.withStrict_eq]
      exact Bmem_mul (Bmem_sub (Bmem_powNat hbp.r0B_ok 4) (Bmem_powNat hbp.r0B_ok 5)) hwevB_mem
    exact Bmem_add (Bmem_add (Bmem_mul (Bmem_qToB wev.w1) hm1) (Bmem_mul (Bmem_qToB wev.w2) hm2))
      (Bmem_mul (Bmem_qToB wev.w3) hm3)

/-- Validity predicate for active Lorenz cuts (vacuous on exterior covers where `lf.lorenz = []`). -/
def LorenzCutValid (r0 bLo bHi : ℝ) (u : LorenzCutUse) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι) (r : ℝ),
    0 ≤ r → r ≤ r0 → bLo ≤ S.β → S.β ≤ bHi →
    E (fun z => lorenzCutPolyReal r0 u (S.a r z) (S.b r z)) ≤ ratReal u.w * ratReal u.rhs

/-! ## 4. Fold Helpers & `checkStateBridge_sound` -/

private lemma foldEqsExact_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (st : SrcState) :
    ∀ (eqs : List (ℕ × RatPair)) (acc : DualPolyAcc) (P : ℝ → ℝ → ℝ → ℝ),
      acc.Sound P →
      (foldEqsExact bp st eqs acc).1 = true →
      (foldEqsExact bp st eqs acc).2.Sound
        (fun a b y => P a b y + evalEqListReal eqs (ratReal bp.r0) st.cReal st.dReal a b y)
  | [], acc, P, hacc, _ => by
    simpa [foldEqsExact, evalEqListReal] using hacc
  | (j, q) :: rest, acc, P, hacc, hok => by
    unfold foldEqsExact at hok ⊢
    dsimp only at hok ⊢
    cases hokJ : band (Nat.ble j 4) (Base97Eval.qValid q)
    · rw [hokJ, bnot, hbsel_false, if_pos rfl] at hok; cases hok
    · rw [hokJ] at hok; rw [bnot, hbsel_true, if_neg (by decide)] at hok ⊢
      obtain ⟨hj_b, hqv⟩ := (YuQ9.Cert.band_eq_true _ _).mp hokJ
      have hj : j ≤ 4 := Nat.ble_eq.mp hj_b
      have hqv' : (rpToQ q).valid = true := hqv
      have h1 := DualPolyAcc.addScaled_sound hqv' (Bmem_qToB q) hacc (eqExactPoly_sound hbp hj st)
      have h2 := foldEqsExact_sound hbp st rest _ _ h1 hok
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_⟩
      obtain ⟨c0, hc0, heq⟩ := h2.2.2.2.2
      refine ⟨c0, hc0, fun a b y => ?_⟩
      rw [← heq a b y]; simp [evalEqListReal, rpToQ_toReal]; ring

private lemma foldRowsExact_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (st : SrcState) :
    ∀ (lam : List (ℕ × RatPair)) (acc : DualPolyAcc) (P : ℝ → ℝ → ℝ → ℝ),
      acc.Sound P →
      (foldRowsExact bp st lam acc).1 = true →
      (foldRowsExact bp st lam acc).2.Sound
        (fun a b y => P a b y + evalRowListReal bp lam (ratReal bp.r0) st.cReal st.dReal a b y)
  | [], acc, P, hacc, _ => by
    simpa [foldRowsExact, evalRowListReal] using hacc
  | (idx, q) :: rest, acc, P, hacc, hok => by
    unfold foldRowsExact at hok ⊢
    dsimp only at hok ⊢
    cases hokR : band (Base97Eval.isRowAllowed bp idx) (Base97Eval.qLe (0, 1) q)
    · rw [hokR, bnot, hbsel_false, if_pos rfl] at hok; cases hok
    · rw [hokR] at hok; rw [bnot, hbsel_true, if_neg (by decide)] at hok ⊢
      obtain ⟨hallow, hqle⟩ := (YuQ9.Cert.band_eq_true _ _).mp hokR
      have hqv : (rpToQ q).valid = true := (Base97Sound.qLe_sound hqle).2.1
      have h1 := DualPolyAcc.addScaled_sound hqv (Bmem_qToB q) hacc (rowExactPoly_sound st hbp hallow)
      have h2 := foldRowsExact_sound hbp st rest _ _ h1 hok
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_⟩
      obtain ⟨c0, hc0, heq⟩ := h2.2.2.2.2
      refine ⟨c0, hc0, fun a b y => ?_⟩
      rw [← heq a b y]; simp [evalRowListReal, rpToQ_toReal]; ring

private noncomputable def evalFourierListReal (bp : BoxParams) (fTable : List FourierCutEntry) :
    List FourierRowUse → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _, _ => 0
  | u :: rest, c, d, a, b, y =>
    match lookupFourierCut bp fTable u with
    | none => 0
    | some e => ratReal u.w * fourierRowPolyReal bp u.rowIdx e c d a b y +
                evalFourierListReal bp fTable rest c d a b y

private lemma evalFourierListReal_reflect (bp : BoxParams) (fTable : List FourierCutEntry) :
    ∀ (fs : List FourierRowUse) (c d a b y : ℝ),
      evalFourierListReal bp fTable fs (-c) d (-a) b (-y) =
        evalFourierListReal bp fTable fs c d a b y
  | [], _, _, _, _, _ => rfl
  | u :: rest, c, d, a, b, y => by
    unfold evalFourierListReal
    cases lookupFourierCut bp fTable u with
    | none => rfl
    | some e => dsimp only; rw [fourierRowPolyReal_reflect, evalFourierListReal_reflect bp fTable rest]

private lemma evalFourierListReal_cons (bp : BoxParams) (fTable : List FourierCutEntry)
    (u : FourierRowUse) (rest : List FourierRowUse) (e : FourierCutEntry)
    (hl : lookupFourierCut bp fTable u = some e) (c d a b y : ℝ) :
    evalFourierListReal bp fTable (u :: rest) c d a b y =
      ratReal u.w * fourierRowPolyReal bp u.rowIdx e c d a b y +
        evalFourierListReal bp fTable rest c d a b y := by
  simp only [evalFourierListReal, hl]

private lemma foldFourierExact_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    (fTable : List FourierCutEntry) (st : SrcState) :
    ∀ (fs : List FourierRowUse) (acc : DualPolyAcc) (P : ℝ → ℝ → ℝ → ℝ),
      acc.Sound P →
      (foldFourierExact bp fTable st fs acc).1 = true →
      (foldFourierExact bp fTable st fs acc).2.Sound
        (fun a b y => P a b y + evalFourierListReal bp fTable fs st.cReal st.dReal a b y)
  | [], acc, P, hacc, _ => by
    simpa [foldFourierExact, evalFourierListReal] using hacc
  | u :: rest, acc, P, hacc, hok => by
    unfold foldFourierExact at hok ⊢
    cases hl : lookupFourierCut bp fTable u with
    | none => rw [hl] at hok; cases hok
    | some e =>
      rw [hl] at hok; dsimp only at hok ⊢
      have hwv : (rpToQ u.w).valid = true := (Base97Sound.qLe_sound (lookupFourierCut_spec hl).2.1).2.1
      have h1 := DualPolyAcc.addScaled_sound hwv (Bmem_qToB u.w) hacc (fourierRowExactPoly_sound hbp hl st)
      have h2 := foldFourierExact_sound hbp fTable st rest _ _ h1 hok
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_⟩
      obtain ⟨c0, hc0, heq⟩ := h2.2.2.2.2
      refine ⟨c0, hc0, fun a b y => ?_⟩
      dsimp only at heq ⊢
      rw [← heq a b y, evalFourierListReal_cons bp fTable u rest e hl, rpToQ_toReal]; ring

private lemma foldFourierRhs_sound {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v)
    {fTable : List FourierCutEntry} (hfTable : ∀ e ∈ fTable, FourierCutValid e) :
    ∀ (fs : List FourierRowUse) (accB : B) (accR : ℝ),
      Bmem accB accR →
      (foldFourierRhs bp fTable fs accB).1 = true →
      ∃ rhsR : ℝ,
        E (fun z => evalFourierListReal bp fTable fs (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z)) ≤ rhsR ∧
        Bmem (foldFourierRhs bp fTable fs accB).2 (accR + rhsR)
  | [], accB, accR, hacc, _ => ⟨0, by simp [evalFourierListReal, E_const], by simpa [foldFourierRhs] using hacc⟩
  | u :: rest, accB, accR, hacc, hok => by
    unfold foldFourierRhs at hok ⊢
    cases hl : lookupFourierCut bp fTable u with
    | none => rw [hl] at hok; cases hok
    | some e =>
      rw [hl] at hok; dsimp only at hok ⊢
      obtain ⟨he_mem, hwle, _⟩ := lookupFourierCut_spec hl
      have hw_nn : 0 ≤ ratReal u.w := by
        have h := (Base97Sound.qLe_sound hwle).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hB1 : Bmem (B.add accB (B.mul (Base97Eval.qToB u.w) (fourierRowRhsB bp u.rowIdx e)))
          (accR + ratReal u.w * fourierRowRhsReal bp u.rowIdx e) :=
        Bmem_add hacc (Bmem_mul (Bmem_qToB u.w) (fourierRowRhsB_Bmem hbp))
      obtain ⟨rhsRest, hERest, hBRest⟩ := foldFourierRhs_sound S hbp hfTable rest _ _ hB1 hok
      refine ⟨ratReal u.w * fourierRowRhsReal bp u.rowIdx e + rhsRest, ?_, ?_⟩
      · have hrew : (fun z => evalFourierListReal bp fTable (u :: rest) (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z)) =
            fun z => ratReal u.w * fourierRowPolyReal bp u.rowIdx e (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z) +
              evalFourierListReal bp fTable rest (S.c z) (S.d z) (T r S.c z) (T r S.d z) (S.Y z) := by
          funext z; exact evalFourierListReal_cons bp fTable u rest e hl _ _ _ _ _
        rw [hrew, E_add, E_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left (E_fourierRowPolyReal_le S hbp hl (hfTable e he_mem)) hw_nn) hERest
      · exact Bmem_rw' hBRest (by ring)

private lemma foldEp3Rhs_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (ep3 : List (RatPair × RatPair)) (accB : B) (accR : ℝ),
      Bmem accB accR →
      (foldEp3Rhs bp ep3 accB).1 = true →
      ∃ rhsR : ℝ,
        E (fun z => (ep3.map fun (t, w) => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3).sum) ≤ rhsR ∧
        Bmem (foldEp3Rhs bp ep3 accB).2 (accR + rhsR)
  | [], accB, accR, hacc, _ => ⟨0, by simp [E_const], by simpa [foldEp3Rhs] using hacc⟩
  | (t, w) :: rest, accB, accR, hacc, hok => by
    unfold foldEp3Rhs at hok ⊢
    dsimp only at hok ⊢
    cases hok1 : band (Base97Eval.qLt (0, 1) t) (Base97Eval.qLe (0, 1) w)
    · rw [hok1, bnot, hbsel_false, if_pos rfl] at hok; cases hok
    · rw [hok1] at hok; rw [bnot, hbsel_true, if_neg (by decide)] at hok ⊢
      obtain ⟨htlt, hwle⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok1
      have ht_nn : 0 ≤ ratReal t := le_of_lt (by
        have h := (Base97Sound.qLt_sound htlt).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h)
      have hw_nn : 0 ≤ ratReal w := by
        have h := (Base97Sound.qLe_sound hwle).2.2
        rwa [show ratReal (0, 1) = 0 by unfold ratReal; norm_num] at h
      have hB1 : Bmem (B.add accB (B.mul (Base97Eval.qToB w) (Base97Eval.ep3RhsBall (Base97Eval.qToB t) bp.vHiB)))
          (accR + ratReal w * ep3Rhs (ratReal t) (ratReal bp.vHi)) :=
        Bmem_add hacc (Bmem_mul (Bmem_qToB w) (ep3RhsBall_Bmem (Bmem_qToB t) hbp.vHiB_ok))
      obtain ⟨rhsRest, hERest, hBRest⟩ := foldEp3Rhs_sound S hbp rest _ _ hB1 hok
      refine ⟨ratReal w * ep3Rhs (ratReal t) (ratReal bp.vHi) + rhsRest, ?_, Bmem_rw' hBRest (by ring)⟩
      have hrew : (fun z => (((t, w) :: rest).map fun (t, w) => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3).sum) =
          fun z => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3 +
            (rest.map fun (t, w) => ratReal w * (max (|S.Y z| - ratReal t) 0) ^ 3).sum := by
        funext z; simp
      rw [hrew, E_add, E_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (ep3_abs_box S.ai ht_nn hbp.hv_hi) hw_nn) hERest

private lemma foldLorenzRhs_cons_false (u : LorenzCutUse) (rest : List LorenzCutUse) (accB : B)
    (h : band (Base97Eval.qLt (0, 1) u.tau)
      (band (Base97Eval.qLt u.tau (1, 1)) (band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs))) = false) :
    foldLorenzRhs (u :: rest) accB = (false, accB) := by
  conv_lhs => unfold foldLorenzRhs
  dsimp only; rw [h]; rfl

private lemma foldLorenzRhs_cons_true (u : LorenzCutUse) (rest : List LorenzCutUse) (accB : B)
    (h : band (Base97Eval.qLt (0, 1) u.tau)
      (band (Base97Eval.qLt u.tau (1, 1)) (band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs))) = true) :
    foldLorenzRhs (u :: rest) accB = foldLorenzRhs rest (B.add accB (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs))) := by
  conv_lhs => unfold foldLorenzRhs
  dsimp only; rw [h]; rfl

private lemma foldLorenzRhs_sound {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} (hbp : bp.Sound r S.β S.v) :
    ∀ (lorenz : List LorenzCutUse) (accB : B) (accR : ℝ),
      (∀ u ∈ lorenz, LorenzCutValid (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi) u) →
      Bmem accB accR →
      (foldLorenzRhs lorenz accB).1 = true →
      (∀ u ∈ lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true) ∧
      ∃ rhsR : ℝ,
        E (fun z => (lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u (S.a r z) (S.b r z)).sum) ≤ rhsR ∧
        Bmem (foldLorenzRhs lorenz accB).2 (accR + rhsR)
  | [], accB, accR, _, hacc, _ =>
    ⟨(fun _ h => nomatch h), 0, by simp [E_const], by simpa [foldLorenzRhs] using hacc⟩
  | u :: rest, accB, accR, hlor, hacc, hok => by
    cases hok1 : band (Base97Eval.qLt (0, 1) u.tau)
        (band (Base97Eval.qLt u.tau (1, 1)) (band (Base97Eval.qLe (0, 1) u.w) (Base97Eval.qValid u.rhs)))
    · rw [foldLorenzRhs_cons_false u rest accB hok1] at hok; cases hok
    · rw [foldLorenzRhs_cons_true u rest accB hok1] at hok ⊢
      obtain ⟨ht0, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok1
      obtain ⟨_, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
      obtain ⟨hwle, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
      have htau_v := (Base97Sound.qLt_sound ht0).2.1
      have hB1 : Bmem (B.add accB (B.mul (Base97Eval.qToB u.w) (Base97Eval.qToB u.rhs)))
          (accR + ratReal u.w * ratReal u.rhs) :=
        Bmem_add hacc (Bmem_mul (Bmem_qToB u.w) (Bmem_qToB u.rhs))
      obtain ⟨hvalR, rhsRest, hERest, hBRest⟩ :=
        foldLorenzRhs_sound S hbp rest _ _ (fun x hx => hlor x (List.mem_cons_of_mem _ hx)) hB1 hok
      have hord := BoxParams.valid_order hbp.valid
      have hr0_le : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
      have hrr0_le : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
      have hu_val : LorenzCutValid (ratReal bp.r0) (ratReal bp.bLo) (ratReal bp.bHi) u :=
        hlor u (List.mem_cons_self ..)
      have hEu := hu_val S r hr0_le hrr0_le hbp.hb_lo hbp.hb_hi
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

/-! ## 5. `checkStateBridge_sound`, `checkCertLeaf_sound`, `checkShardAgainstPoly3D_sound` -/

/-- Full real dual expression for a leaf (base equalities + base rows + Fourier + weven + ep3 + lorenz - sectionObjF9). -/
private noncomputable def leafDualExprReal (bp : BoxParams) (fTable : List FourierCutEntry)
    (lf : CertLeafData) (c d a b y : ℝ) : ℝ :=
  evalEqListReal lf.eqs (ratReal bp.r0) c d a b y +
  evalRowListReal bp lf.lam (ratReal bp.r0) c d a b y +
  evalFourierListReal bp fTable lf.fourier c d a b y +
  (match lf.weven with | none => 0 | some wev => wevenPolyReal (ratReal bp.r0) wev c d a b y) +
  (lf.ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum +
  (lf.lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum -
  sectionObjF9 a b (ratReal bp.r0)

private lemma checkStateBridge_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {fTable : List FourierCutEntry} {lf : CertLeafData} (st : SrcState) {spec : Poly3DSpec}
    (hwev_v : ∀ wev, lf.weven = some wev →
      Base97Eval.qValid wev.w1 = true ∧ Base97Eval.qValid wev.w2 = true ∧ Base97Eval.qValid wev.w3 = true)
    (hlor_v : ∀ u ∈ lf.lorenz, Base97Eval.qValid u.tau = true ∧ Base97Eval.qLe (0, 1) u.w = true)
    (hok : (checkStateBridge bp fTable lf st spec).1 = true) :
    ∃ Δ : ℝ, Bmem (checkStateBridge bp fTable lf st spec).2 Δ ∧
      ∀ a b y : ℝ, 0 ≤ y →
        evalFull spec a b y = leafDualExprReal bp fTable lf st.cReal st.dReal a b y + Δ := by
  obtain ⟨_, _, hr0v, _, _, _, _, _⟩ := boxParams_qValid hbp
  unfold checkStateBridge at hok ⊢
  set initAcc := negSectionObjF9Poly (rpToQ bp.r0)
  dsimp only at hok ⊢
  have hinit : initAcc.Sound (fun a b _ => -sectionObjF9 a b (ratReal bp.r0)) :=
    negSectionObjF9Poly_sound hr0v
  cases h1 : foldEqsExact bp st lf.eqs initAcc with
  | mk ok1 acc1 =>
    rw [h1] at hok
    cases ok1
    · cases hok
    · dsimp only at hok ⊢
      have hacc1 : acc1.Sound (fun a b y => -sectionObjF9 a b (ratReal bp.r0) +
          evalEqListReal lf.eqs (ratReal bp.r0) st.cReal st.dReal a b y) := by
        have h := foldEqsExact_sound hbp st lf.eqs initAcc _ hinit (by rw [h1])
        rwa [h1] at h
      cases h2 : foldRowsExact bp st lf.lam acc1 with
      | mk ok2 acc2 =>
        rw [h2] at hok
        cases ok2
        · cases hok
        · dsimp only at hok ⊢
          have hacc2 : acc2.Sound (fun a b y => -sectionObjF9 a b (ratReal bp.r0) +
              evalEqListReal lf.eqs (ratReal bp.r0) st.cReal st.dReal a b y +
              evalRowListReal bp lf.lam (ratReal bp.r0) st.cReal st.dReal a b y) := by
            have h := foldRowsExact_sound hbp st lf.lam acc1 _ hacc1 (by rw [h2])
            rwa [h2] at h
          cases h3 : foldFourierExact bp fTable st lf.fourier acc2 with
          | mk ok3 acc3 =>
            rw [h3] at hok
            cases ok3
            · cases hok
            · dsimp only at hok ⊢
              have hacc3 : acc3.Sound (fun a b y => -sectionObjF9 a b (ratReal bp.r0) +
                  evalEqListReal lf.eqs (ratReal bp.r0) st.cReal st.dReal a b y +
                  evalRowListReal bp lf.lam (ratReal bp.r0) st.cReal st.dReal a b y +
                  evalFourierListReal bp fTable lf.fourier st.cReal st.dReal a b y) := by
                have h := foldFourierExact_sound hbp fTable st lf.fourier acc2 _ hacc2 (by rw [h3])
                rwa [h3] at h
              set acc4 := match lf.weven with | none => acc3 | some wev => wevenExactPoly bp wev st acc3
              have hacc4 : acc4.Sound (fun a b y => -sectionObjF9 a b (ratReal bp.r0) +
                  evalEqListReal lf.eqs (ratReal bp.r0) st.cReal st.dReal a b y +
                  evalRowListReal bp lf.lam (ratReal bp.r0) st.cReal st.dReal a b y +
                  evalFourierListReal bp fTable lf.fourier st.cReal st.dReal a b y +
                  (match lf.weven with | none => 0 | some wev => wevenPolyReal (ratReal bp.r0) wev st.cReal st.dReal a b y)) := by
                cases hwev : lf.weven with
                | none =>
                  simpa [acc4, hwev] using hacc3
                | some wev =>
                  obtain ⟨hw1, hw2, hw3⟩ := hwev_v wev hwev
                  simpa [acc4, hwev] using wevenExactPoly_sound hbp hw1 hw2 hw3 st hacc3
              obtain ⟨hpolyOk, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
              obtain ⟨hBi, hp1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hpolyOk
              obtain ⟨hA, hp2⟩ := (YuQ9.Cert.band_eq_true _ _).mp hp1
              obtain ⟨hB, hp3⟩ := (YuQ9.Cert.band_eq_true _ _).mp hp2
              obtain ⟨hC, hp4⟩ := (YuQ9.Cert.band_eq_true _ _).mp hp3
              obtain ⟨hRhc, hp5⟩ := (YuQ9.Cert.band_eq_true _ _).mp hp4
              obtain ⟨hEp3, hHinge⟩ := (YuQ9.Cert.band_eq_true _ _).mp hp5
              obtain ⟨hu_v, _, _, hv_v, c0, hc0B, hacc4_eq⟩ := hacc4
              have hdenP : 0 < spec.denP := (checkBiMatch_sound hBi 0 0).1
              have hdenP_b : Nat.blt 0 spec.denP = true := Nat.blt_eq.mpr hdenP
              set cNum : ℤ := Int.add (sumBiSpec 0 0 spec.fTerms 0) (sumUniSpec 0 spec.cTerms 0)
              have hspecC_mem : Bmem (specConstB spec) ((cNum : ℝ) / (spec.denP : ℝ)) := by
                unfold specConstB; rw [hdenP_b, hbsel_true]; exact Bmem_ofRat cNum spec.denP
              refine ⟨(cNum : ℝ) / (spec.denP : ℝ) - c0, Bmem_sub hspecC_mem hc0B, fun a b y hy => ?_⟩
              have hBi_eq : evalBiQ acc4.fTerms a b = (evalFTerms spec.fTerms a b - ((sumBiSpec 0 0 spec.fTerms 0 : ℤ) : ℝ)) / (spec.denP : ℝ) :=
                (checkBiMatch_sound hBi a b).2
              have hA_eq : evalUniQ acc4.aTerms y = (evalYTerms spec.aTerms y - (if 1 = 0 then ((sumUniSpec 0 spec.aTerms 0 : ℤ) : ℝ) else 0)) / (spec.denP : ℝ) :=
                (checkUniMatch_sound hA y).2
              have hB_eq : evalUniQ acc4.bTerms y = (evalYTerms spec.bTerms y - (if 1 = 0 then ((sumUniSpec 0 spec.bTerms 0 : ℤ) : ℝ) else 0)) / (spec.denP : ℝ) :=
                (checkUniMatch_sound hB y).2
              have hC_eq : evalUniQ acc4.cTerms y = (evalYTerms spec.cTerms y - (if 0 = 0 then ((sumUniSpec 0 spec.cTerms 0 : ℤ) : ℝ) else 0)) / (spec.denP : ℝ) :=
                (checkUniMatch_sound hC y).2
              have hRhc_eq := checkRhcMatch_sound hu_v hv_v hRhc a b
              have hEp3_eq := checkEp3Match_sound hEp3 y hy
              have hHinge_eq := expandLorenzHinges_sound hr0v hlor_v hHinge a b
              rw [rpToQ_toReal] at hHinge_eq
              have hcNum_eq : (cNum : ℝ) = ((sumBiSpec 0 0 spec.fTerms 0 : ℤ) : ℝ) +
                  ((sumUniSpec 0 spec.cTerms 0 : ℤ) : ℝ) := by
                dsimp only [cNum]; change ((_ + _ : ℤ) : ℝ) = _; push_cast; ring
              have h4 := hacc4_eq a b y
              unfold evalFull leafDualExprReal
              unfold evalNonConst at h4
              dsimp only at h4
              simp only [if_neg (by decide : ¬(1 = 0)), ↓reduceIte, sub_zero] at hA_eq hB_eq hC_eq
              rw [← hEp3_eq, ← hHinge_eq, ← hRhc_eq, hcNum_eq]
              have hden_ne : (spec.denP : ℝ) ≠ 0 := by exact_mod_cast hdenP.ne'
              have hpoly_sum : (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
                  b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ) =
                  evalBiQ acc4.fTerms a b + a * evalUniQ acc4.aTerms y +
                  b * evalUniQ acc4.bTerms y + evalUniQ acc4.cTerms y +
                  (((sumBiSpec 0 0 spec.fTerms 0 : ℤ) : ℝ) + ((sumUniSpec 0 spec.cTerms 0 : ℤ) : ℝ)) / (spec.denP : ℝ) := by
                rw [hBi_eq, hA_eq, hB_eq, hC_eq]
                field_simp [hden_ne]; ring
              rw [hpoly_sum]
              linarith

/-- Certified leaf predicate: for every balanced monotone Boolean `g : (Fin N → Bool) → ℝ` with
maximal coordinate `i₀`, whenever `(r, β, v)` lies in `lf.box` (plus `W₁` flags),
`expect (F9 ∘ noiseOp r g) < F9 r` strictly! -/
def LeafCertified (allowW1Range allowW1Ge25 : Bool) (lf : CertLeafData) : Prop :=
  ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N} {r : ℝ},
    YuQ9.Spec.IsBalanced g → YuQ9.Spec.IsBoolean g → YuQ9.Bridge.IsMonotone g →
    (∀ i : Fin N, |fc g {i}| ≤ fc g {i₀}) →
    MemBox3D lf.box r (fc g {i₀}) (W1 g - fc g {i₀} ^ 2) →
    (allowW1Range = true → W1 g ≤ 29 / 32) →
    (allowW1Ge25 = true → 2 / 5 ≤ W1 g) →
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r

private lemma boxToParams_sound {box : Box3D} {allow1 allow2 : Bool} {r β v : ℝ}
    (hvalid : (boxToParams box allow1 allow2).valid = true)
    (hmem : MemBox3D box r β v)
    (hW1 : allow1 = true → β ^ 2 + v ≤ 29 / 32)
    (hW2 : allow2 = true → 2 / 5 ≤ β ^ 2 + v) :
    (boxToParams box allow1 allow2).Sound r β v :=
  BoxParams.mkExact_sound hvalid hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2.1 hmem.2.2.2.2.2 hW1 hW2

/-- **Master Single-Leaf Soundness Theorem (`checkCertLeaf_sound`)**:
Combines `checkCertLeaf = true` with the 3 `Poly3D` positivity theorems `checkPoly3D s{M1,0,P1} c{M1,0,P1} = true`
to prove `LeafCertified` strictly! -/
theorem checkCertLeaf_sound {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    {lf : CertLeafData} {sM1 s0 sP1 : Poly3DSpec} {cM1 c0 cP1 : Poly3DCert}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    (hlor : ∀ u ∈ lf.lorenz, LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u)
    (hleaf : checkCertLeaf fTable allow1 allow2 lf sM1 s0 sP1 = true)
    (hpM1 : checkPoly3D sM1 cM1 = true) (hp0 : checkPoly3D s0 c0 = true)
    (hpP1 : checkPoly3D sP1 cP1 = true) :
    LeafCertified allow1 allow2 lf := by
  intro N g i₀ r hbal hbool hmono hmax hmem hW1 hW2
  unfold checkCertLeaf at hleaf
  set bp := boxToParams lf.box allow1 allow2
  dsimp only at hleaf
  have hbp_valid : bp.valid = true := by
    cases hv : bp.valid
    · rw [hv, bnot, hbsel_false, if_pos rfl] at hleaf; cases hleaf
    · rfl
  rw [hbp_valid, bnot, hbsel_true, if_neg (by decide)] at hleaf
  have hW_eq : fc g {i₀} ^ 2 + (W1 g - fc g {i₀} ^ 2) = W1 g := by ring
  have hbp : bp.Sound r (fc g {i₀}) (W1 g - fc g {i₀} ^ 2) :=
    boxToParams_sound hbp_valid hmem (fun h => by rw [hW_eq]; exact hW1 h) (fun h => by rw [hW_eq]; exact hW2 h)
  set S := sectionLawOfFin hbal hbool hmono hmax
  set FS := fourierSectionOfFin hbal hbool hmono hmax
  have hSβ : S.β = fc g {i₀} := sectionLawOfFin_β hbal hbool hmono hmax
  have hSv : S.v = W1 g - fc g {i₀} ^ 2 := by
    have := sectionLawOfFin_W1 hbal hbool hmono hmax; rw [hSβ] at this; linarith
  have hbpS : bp.Sound r S.β S.v := by rw [hSβ, hSv]; exact hbp
  have hbpFS : bp.Sound r FS.β FS.v := hbpS
  cases hF : foldFourierRhs bp fTable lf.fourier B.zero with
  | mk okF rhs1 =>
    rw [hF] at hleaf
    cases okF
    · cases hleaf
    · dsimp only at hleaf
      obtain ⟨rhsF, hEF, hBF⟩ := foldFourierRhs_sound FS hbpFS hfTable lf.fourier B.zero 0 Bmem_zero (by rw [hF])
      rw [hF, zero_add] at hBF
      have hWevStep : ∀ (K : Bool × B → Bool),
          K (match lf.weven with | none => (true, B.zero) | some wev => wevenEvalRhsB bp wev) = true →
          (∀ b, K (false, b) = false) →
          ∃ (wevRhs : B) (rhsW : ℝ),
            (∀ wev, lf.weven = some wev →
              Base97Eval.qValid wev.w1 = true ∧ Base97Eval.qValid wev.w2 = true ∧ Base97Eval.qValid wev.w3 = true) ∧
            E (fun z => match lf.weven with | none => 0 | some wev => wevenPolyReal (ratReal bp.r0) wev (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤ rhsW ∧
            Bmem wevRhs rhsW ∧ K (true, wevRhs) = true := by
        intro K hK hKfalse
        cases hw : lf.weven with
        | none =>
          rw [hw] at hK; dsimp only at hK ⊢
          exact ⟨B.zero, 0, (fun _ h => by cases h), by simp [E_const], Bmem_zero, hK⟩
        | some wev =>
          rw [hw] at hK; dsimp only at hK ⊢
          cases hwe : wevenEvalRhsB bp wev with
          | mk ok b =>
            rw [hwe] at hK
            cases ok
            · rw [hKfalse] at hK; cases hK
            · obtain ⟨hw1, hw2, hw3, rhsW, hEW, hBW⟩ := wevenEvalRhsB_sound S hbpS (by rw [hwe])
              rw [hwe] at hBW
              exact ⟨b, rhsW, (fun w' h' => by cases h'; exact ⟨hw1, hw2, hw3⟩), hEW, hBW, hK⟩
      let Kwev : Bool × B → Bool := fun p =>
        if bnot p.1 then false
        else match foldEp3Rhs bp lf.ep3 (B.add rhs1 p.2) with
          | (false, _) => false
          | (true, rhs2) =>
            match foldLorenzRhs lf.lorenz rhs2 with
            | (false, _) => false
            | (true, auxRhsB) =>
              let (okM1, diffM1) := checkStateBridge bp fTable lf .neg1 sM1
              let (ok0,  diff0)  := checkStateBridge bp fTable lf .zero s0
              let (okP1, diffP1) := checkStateBridge bp fTable lf .pos1 sP1
              if bnot (band okM1 (band ok0 okP1)) then false
              else
                let deltaConstB := B.max B.zero (B.max diffM1 diffP1)
                let deltaDB := B.sub diff0 deltaConstB
                let bridgeRhsB := B.add deltaConstB
                  (B.max (B.mul deltaDB bp.bLoB) (B.mul deltaDB bp.bHiB))
                Base97Eval.evalDualExpectGap bp lf.eqs lf.lam (B.add auxRhsB bridgeRhsB)
      obtain ⟨wevRhs, rhsW, hwev_v, hEW, hBW, hleaf⟩ :=
        hWevStep Kwev hleaf (fun _ => rfl)
      dsimp only [Kwev] at hleaf
      rw [bnot, hbsel_true, if_neg (by decide)] at hleaf
      cases hEp : foldEp3Rhs bp lf.ep3 (B.add rhs1 wevRhs) with
      | mk okEp rhs2 =>
        rw [hEp] at hleaf
        cases okEp
        · cases hleaf
        · dsimp only at hleaf
          obtain ⟨rhsEp, hEEp, hBEp⟩ := foldEp3Rhs_sound S hbpS lf.ep3 _ _ (Bmem_add hBF hBW) (by rw [hEp])
          rw [hEp] at hBEp
          cases hLo : foldLorenzRhs lf.lorenz rhs2 with
          | mk okLo auxRhsB =>
            rw [hLo] at hleaf
            cases okLo
            · cases hleaf
            · dsimp only at hleaf
              obtain ⟨hlor_v, rhsLo, hELo, hBLo⟩ :=
                foldLorenzRhs_sound S hbpS lf.lorenz _ _ hlor hBEp (by rw [hLo])
              rw [hLo] at hBLo
              cases hM1 : checkStateBridge bp fTable lf .neg1 sM1 with
              | mk okM1 diffM1 =>
              cases h0 : checkStateBridge bp fTable lf .zero s0 with
              | mk ok0 diff0 =>
              cases hP1 : checkStateBridge bp fTable lf .pos1 sP1 with
              | mk okP1 diffP1 =>
                rw [hM1, h0, hP1] at hleaf; dsimp only at hleaf
                have h3ok : band okM1 (band ok0 okP1) = true := by
                  cases hb : band okM1 (band ok0 okP1)
                  · rw [hb, bnot, hbsel_false, if_pos rfl] at hleaf; cases hleaf
                  · rfl
                rw [h3ok, bnot, hbsel_true, if_neg (by decide)] at hleaf
                obtain ⟨hokM1, h0P1⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3ok
                obtain ⟨hok0, hokP1⟩ := (YuQ9.Cert.band_eq_true _ _).mp h0P1
                obtain ⟨ΔM1, hBΔM1, hEqM1⟩ := checkStateBridge_sound hbpS .neg1 hwev_v hlor_v (by rw [hM1]; exact hokM1)
                obtain ⟨Δ0, hBΔ0, hEq0⟩ := checkStateBridge_sound hbpS .zero hwev_v hlor_v (by rw [h0]; exact hok0)
                obtain ⟨ΔP1, hBΔP1, hEqP1⟩ := checkStateBridge_sound hbpS .pos1 hwev_v hlor_v (by rw [hP1]; exact hokP1)
                rw [hM1] at hBΔM1; rw [h0] at hBΔ0; rw [hP1] at hBΔP1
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
                have hBTotal : Bmem totalExtraB (((rhsF + rhsW) + rhsEp) + rhsLo + rhsBridge) :=
                  Bmem_add hBLo hBBridge
                have hTotalOk : totalExtraB.ok = true :=
                  (Base97Sound.evalDualExpectGap_sound S hbpS hleaf).1
                have hTotalLe : (((rhsF + rhsW) + rhsEp) + rhsLo + rhsBridge) ≤ totalExtraB.ubOf :=
                  ((Bin_iff_Icc _ _).mp (hBTotal hTotalOk)).2
                let auxCuts : List ((ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ) :=
                  [ (fun c d a b y => evalFourierListReal bp fTable lf.fourier c d a b y, rhsF),
                    (fun c d a b y => match lf.weven with | none => 0 | some wev => wevenPolyReal (ratReal bp.r0) wev c d a b y, rhsW),
                    (fun _ _ _ _ y => (lf.ep3.map fun (t, w) => ratReal w * (max (|y| - ratReal t) 0) ^ 3).sum, rhsEp),
                    (fun _ _ a b _ => (lf.lorenz.map fun u => lorenzCutPolyReal (ratReal bp.r0) u a b).sum, rhsLo),
                    (fun _ d _ _ _ => dC + dD * d, rhsBridge) ]
                refine Base97Sound.leafDual_strict_neg hbal hbool hmono hmax auxCuts hbp ?_ ?_ ?_ ?_ hleaf
                · intro cut hcut c d a b y
                  simp only [auxCuts, List.mem_cons, List.not_mem_nil, or_false] at hcut
                  rcases hcut with rfl | rfl | rfl | rfl | rfl
                  · exact evalFourierListReal_reflect bp fTable lf.fourier c d a b y
                  · cases lf.weven with
                    | none => rfl
                    | some wev => exact wevenPolyReal_reflect _ wev c d a b y
                  · simp only [abs_neg]
                  · dsimp only; congr 1; apply List.map_congr_left; intro u _; exact lorenzCutPolyReal_reflect _ u a b
                  · rfl
                · intro cut hcut
                  simp only [auxCuts, List.mem_cons, List.not_mem_nil, or_false] at hcut
                  rcases hcut with rfl | rfl | rfl | rfl | rfl
                  · exact hEF
                  · exact hEW
                  · exact hEEp
                  · exact hELo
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
                  · have hpos := poly3D_cert_sound hpM1 a b y hab hb hy
                    have heq := hEqM1 a b y hy
                    unfold leafDualExprReal at heq
                    simp only [SrcState.cReal, SrcState.dReal] at heq
                    have hdC : ΔM1 ≤ dC := (le_max_left _ _).trans (le_max_right _ _)
                    linarith
                  · have hpos := poly3D_cert_sound hp0 a b y hab hb hy
                    have heq := hEq0 a b y hy
                    unfold leafDualExprReal at heq
                    simp only [SrcState.cReal, SrcState.dReal] at heq
                    have hdCD : dC + dD * 1 = Δ0 := by dsimp only [dD]; ring
                    linarith
                  · have hpos := poly3D_cert_sound hpP1 a b y hab hb hy
                    have heq := hEqP1 a b y hy
                    unfold leafDualExprReal at heq
                    simp only [SrcState.cReal, SrcState.dReal] at heq
                    have hdC : ΔP1 ≤ dC := (le_max_right _ _).trans (le_max_right _ _)
                    linarith

/-- Pure-`Bool` check that every leaf in a shard has no active Lorenz cuts (`lorenz = []`). -/
def shardNoLorenz (lfs : List CertLeafData) : Bool :=
  lfs.all fun lf => lf.lorenz.isEmpty

/-- Pure-`Bool` check that every leaf in a list of shards has no active Lorenz cuts. -/
def shardsNoLorenz (shs : List (List CertLeafData)) : Bool :=
  shs.all shardNoLorenz

theorem shardNoLorenz_sound {lfs : List CertLeafData} (h : shardNoLorenz lfs = true) :
    ∀ lf ∈ lfs, lf.lorenz = [] := by
  intro lf hlf
  have h1 := List.all_eq_true.mp h lf hlf
  cases hl : lf.lorenz with
  | nil => rfl
  | cons _ _ => rw [hl] at h1; cases h1

theorem shardsNoLorenz_sound {shs : List (List CertLeafData)} (h : shardsNoLorenz shs = true) :
    ∀ sh ∈ shs, ∀ lf ∈ sh, lf.lorenz = [] := by
  intro sh hsh
  exact shardNoLorenz_sound (List.all_eq_true.mp h sh hsh)

/-- **Master Shard Soundness (`checkShardAgainstPoly3D_sound`)**:
Combines `checkShardAgainstPoly3D = true` with `entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true`
(already proved in `MidPoly3D.S*.entries_ok` and `HighRhoPoly3D.S*.entries_ok`!). -/
theorem checkShardAgainstPoly3D_sound {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e) :
    ∀ {lfs : List CertLeafData} {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)},
      (∀ lf ∈ lfs, lf.lorenz = []) →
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
    · have hnil : x.lorenz = [] := hlor x (List.mem_cons_self ..)
      exact checkCertLeaf_sound hfTable (fun u hu => by rw [hnil] at hu; cases hu) hleaf hp1 hp2 hp3
    · exact checkShardAgainstPoly3D_sound hfTable (fun y hy => hlor y (List.mem_cons_of_mem _ hy))
        hrest hprest x hx'
  | _ :: _, [], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk
  | _ :: _, [_], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk
  | _ :: _, [_, _], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk

private lemma boxEq_sound {b1 b2 : Box3D} (h : boxEq b1 b2 = true) {r β v : ℝ}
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

/-- Pure-`Bool` filter checking that an exterior leaf is not `.exclW1Gt25`. -/
def isNotW1Gt25 : ExtLeaf → Bool
  | .exclW1Gt25 => false
  | _ => true

/-- Pure-`Bool` check that a split tree contains no `.exclW1Gt25` leaves. -/
def treeNoW1Gt25 : PartTree3D ExtLeaf → Bool
  | .leaf lf => isNotW1Gt25 lf
  | .split _ _ lo hi => YuQ9.Cert.band (treeNoW1Gt25 lo) (treeNoW1Gt25 hi)

/-- Pure-`Bool` check that a `RootGrid3D ExtLeaf` contains no `.exclW1Gt25` leaves. -/
def gridNoW1Gt25 (grid : RootGrid3D ExtLeaf) : Bool :=
  grid.trees.all treeNoW1Gt25

private lemma checkTree3D_strengthen_noW1Gt25 (f : Box3D → ExtLeaf → Bool) :
    ∀ (t : PartTree3D ExtLeaf) (box : Box3D),
      checkTree3D f box t = true → treeNoW1Gt25 t = true →
      checkTree3D (fun b lf => YuQ9.Cert.band (isNotW1Gt25 lf) (f b lf)) box t = true
  | .leaf lf, box, hf, hno => by
    simp only [checkTree3D, treeNoW1Gt25] at hf hno ⊢
    exact (YuQ9.Cert.band_eq_true _ _).mpr ⟨hno, hf⟩
  | .split axis mid lo hi, box, hf, hno => by
    simp only [checkTree3D, YuQ9.Cert.band_eq_true, treeNoW1Gt25] at hf hno ⊢
    exact ⟨hf.1,
      checkTree3D_strengthen_noW1Gt25 f lo _ hf.2.1 hno.1,
      checkTree3D_strengthen_noW1Gt25 f hi _ hf.2.2 hno.2⟩

private lemma checkGridV_strengthen_noW1Gt25 (f : Box3D → ExtLeaf → Bool)
    (rLo rHi bLo bHi : QInt) :
    ∀ (vPart : List QInt) (ts rem : List (PartTree3D ExtLeaf)),
      checkGridV f rLo rHi bLo bHi vPart ts = some rem →
      ts.all treeNoW1Gt25 = true →
      checkGridV (fun b lf => YuQ9.Cert.band (isNotW1Gt25 lf) (f b lf)) rLo rHi bLo bHi vPart ts = some rem ∧
      rem.all treeNoW1Gt25 = true
  | [_], ts, rem, hchk, hall => by
    simp only [checkGridV, Option.some.injEq] at hchk ⊢
    exact ⟨hchk, hchk ▸ hall⟩
  | vLo :: vHi :: vs, t :: ts, rem, hchk, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [checkGridV] at hchk ⊢
    cases hcond : YuQ9.Cert.band (qLe vLo vHi) (checkTree3D f ⟨rLo, rHi, bLo, bHi, vLo, vHi⟩ t)
    · rw [hcond, bsel_false] at hchk; cases hchk
    · rw [hcond, bsel_true] at hchk
      obtain ⟨hvle, htree⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcond
      have htree' := checkTree3D_strengthen_noW1Gt25 f t _ htree hall.1
      have hcond' : YuQ9.Cert.band (qLe vLo vHi)
          (checkTree3D (fun b lf => YuQ9.Cert.band (isNotW1Gt25 lf) (f b lf)) ⟨rLo, rHi, bLo, bHi, vLo, vHi⟩ t) = true :=
        (YuQ9.Cert.band_eq_true _ _).mpr ⟨hvle, htree'⟩
      rw [hcond', bsel_true]
      exact checkGridV_strengthen_noW1Gt25 f rLo rHi bLo bHi (vHi :: vs) ts rem hchk hall.2
  | [], _, _, hchk, _ => by simp [checkGridV] at hchk
  | _ :: _ :: _, [], _, hchk, _ => by simp [checkGridV] at hchk

private lemma checkGridB_strengthen_noW1Gt25 (f : Box3D → ExtLeaf → Bool)
    (rLo rHi : QInt) (vPart : List QInt) :
    ∀ (bPart : List QInt) (ts rem : List (PartTree3D ExtLeaf)),
      checkGridB f rLo rHi vPart bPart ts = some rem →
      ts.all treeNoW1Gt25 = true →
      checkGridB (fun b lf => YuQ9.Cert.band (isNotW1Gt25 lf) (f b lf)) rLo rHi vPart bPart ts = some rem ∧
      rem.all treeNoW1Gt25 = true
  | [_], ts, rem, hchk, hall => by
    simp only [checkGridB, Option.some.injEq] at hchk ⊢
    exact ⟨hchk, hchk ▸ hall⟩
  | bLo :: bHi :: bs, ts, rem, hchk, hall => by
    simp only [checkGridB] at hchk ⊢
    cases hble : qLe bLo bHi
    · rw [hble, bsel_false] at hchk; cases hchk
    · rw [hble, bsel_true] at hchk; rw [bsel_true]
      cases hv : checkGridV f rLo rHi bLo bHi vPart ts with
      | none => rw [hv] at hchk; cases hchk
      | some ts' =>
        rw [hv] at hchk; dsimp only at hchk
        obtain ⟨hv', hall'⟩ := checkGridV_strengthen_noW1Gt25 f rLo rHi bLo bHi vPart ts ts' hv hall
        rw [hv']
        exact checkGridB_strengthen_noW1Gt25 f rLo rHi vPart (bHi :: bs) ts' rem hchk hall'
  | [], _, _, hchk, _ => by simp [checkGridB] at hchk

private lemma checkGridR_strengthen_noW1Gt25 (f : Box3D → ExtLeaf → Bool)
    (bPart vPart : List QInt) :
    ∀ (rPart : List QInt) (ts rem : List (PartTree3D ExtLeaf)),
      checkGridR f bPart vPart rPart ts = some rem →
      ts.all treeNoW1Gt25 = true →
      checkGridR (fun b lf => YuQ9.Cert.band (isNotW1Gt25 lf) (f b lf)) bPart vPart rPart ts = some rem ∧
      rem.all treeNoW1Gt25 = true
  | [_], ts, rem, hchk, hall => by
    simp only [checkGridR, Option.some.injEq] at hchk ⊢
    exact ⟨hchk, hchk ▸ hall⟩
  | rLo :: rHi :: rs, ts, rem, hchk, hall => by
    simp only [checkGridR] at hchk ⊢
    cases hrle : qLe rLo rHi
    · rw [hrle, bsel_false] at hchk; cases hchk
    · rw [hrle, bsel_true] at hchk; rw [bsel_true]
      cases hb : checkGridB f rLo rHi vPart bPart ts with
      | none => rw [hb] at hchk; cases hchk
      | some ts' =>
        rw [hb] at hchk; dsimp only at hchk
        obtain ⟨hb', hall'⟩ := checkGridB_strengthen_noW1Gt25 f rLo rHi vPart bPart ts ts' hb hall
        rw [hb']
        exact checkGridR_strengthen_noW1Gt25 f bPart vPart (rHi :: rs) ts' rem hchk hall'
  | [], _, _, hchk, _ => by simp [checkGridR] at hchk

/-- Strengthens an already-checked `checkRootGrid3D f box grid = true` with `isNotW1Gt25`
whenever `gridNoW1Gt25 grid = true` (evaluated via `decide +kernel` in `< 1 ms`). -/
theorem checkRootGrid3D_strengthen_noW1Gt25 {f : Box3D → ExtLeaf → Bool} {box : Box3D}
    {grid : RootGrid3D ExtLeaf}
    (hok : checkRootGrid3D f box grid = true) (hno : gridNoW1Gt25 grid = true) :
    checkRootGrid3D (fun b lf => YuQ9.Cert.band (isNotW1Gt25 lf) (f b lf)) box grid = true := by
  simp only [checkRootGrid3D, YuQ9.Cert.band_eq_true] at hok ⊢
  refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_⟩
  cases hres : checkGridR f grid.bPart grid.vPart grid.rPart grid.trees with
  | none => rw [hres] at hok; cases hok.2.2.2
  | some rem =>
    cases rem with
    | cons _ _ => rw [hres] at hok; cases hok.2.2.2
    | nil =>
      have hres' := (checkGridR_strengthen_noW1Gt25 f grid.bPart grid.vPart grid.rPart grid.trees [] hres hno).1
      rw [hres']

/-- **Master Exterior Leaf Soundness (`checkExtLeaf_sound`)**:
Discharges ALL 4 `ExtLeaf` variants (`exclW1Gt25`, `exclNonFourier`, `exclFourier`, `cert`)
for `Part3D.rootGrid3D_sound`. When `guardGt25 = false` (Claim 4 Mid), `W1 g ≤ 2 / 5`
discharges `.exclW1Gt25`; when `guardGt25 = true` (Claim 5a HighRho), `isNotW1Gt25`
rules out `.exclW1Gt25` directly via `checkRootGrid3D_strengthen_noW1Gt25`! -/
theorem checkExtLeaf_sound {allow1 allow2 guardGt25 : Bool}
    {exclTable : List FourierExclEntry} {leafShards : List (List CertLeafData)}
    (hExclTable : ∀ e ∈ exclTable, FourierExclValid e)
    (hShardsCert : ∀ sh ∈ leafShards, ∀ lf ∈ sh, LeafCertified allow1 allow2 lf)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hmax : ∀ i : Fin N, |fc g {i}| ≤ fc g {i₀})
    (hW1 : allow1 = true → W1 g ≤ 29 / 32)
    (hW2 : allow2 = true → 2 / 5 ≤ W1 g)
    (hGt25 : guardGt25 = false → W1 g ≤ 2 / 5) :
    ∀ (box : Box3D) (lf : ExtLeaf),
      (if guardGt25 = true then YuQ9.Cert.band (isNotW1Gt25 lf) (checkExtLeaf allow1 allow2 exclTable leafShards box lf)
       else checkExtLeaf allow1 allow2 exclTable leafShards box lf) = true →
      ∀ r β v, MemBox3D box r β v →
        β = fc g {i₀} → v = W1 g - fc g {i₀} ^ 2 →
        YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
  intro box lf hok0 r β v hmem hβ hv
  subst hβ; subst hv
  have hok : checkExtLeaf allow1 allow2 exclTable leafShards box lf = true := by
    cases guardGt25
    · simpa using hok0
    · simp only [↓reduceIte, YuQ9.Cert.band_eq_true] at hok0; exact hok0.2
  have hW_eq : fc g {i₀} ^ 2 + (W1 g - fc g {i₀} ^ 2) = W1 g := by ring
  set S := sectionLawOfFin hbal hbool hmono hmax
  set FS := fourierSectionOfFin hbal hbool hmono hmax
  have hSβ : S.β = fc g {i₀} := sectionLawOfFin_β hbal hbool hmono hmax
  have hSv : S.v = W1 g - fc g {i₀} ^ 2 := by
    have := sectionLawOfFin_W1 hbal hbool hmono hmax; rw [hSβ] at this; linarith
  cases lf with
  | exclW1Gt25 =>
    cases hg : guardGt25
    · unfold checkExtLeaf at hok; dsimp only at hok
      have hbp_valid : (boxToParams box allow1 allow2).valid = true := by
        unfold Base97Eval.exclW1Gt25OK at hok
        exact (Iff.mp YuHalf.Cert.band_eq_true_iff hok).1
      have hbp : (boxToParams box allow1 allow2).Sound r S.β S.v := by
        rw [hSβ, hSv]
        exact boxToParams_sound hbp_valid hmem (fun h => by rw [hW_eq]; exact hW1 h) (fun h => by rw [hW_eq]; exact hW2 h)
      exact False.elim (Base97Sound.exclW1Gt25OK_sound S hbp (by rw [hSβ, hSv, hW_eq]; exact hGt25 hg) hok)
    · rw [hg] at hok0
      simp only [↓reduceIte, isNotW1Gt25, YuQ9.Cert.band] at hok0
      cases hok0
  | exclNonFourier =>
    unfold checkExtLeaf at hok; dsimp only at hok
    have hbp_valid : (boxToParams box allow1 allow2).valid = true := by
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
    have hbp : (boxToParams box allow1 allow2).Sound r S.β S.v := by
      rw [hSβ, hSv]
      exact boxToParams_sound hbp_valid hmem (fun h => by rw [hW_eq]; exact hW1 h) (fun h => by rw [hW_eq]; exact hW2 h)
    exact False.elim (Base97Sound.exclAnyOK_sound S hbp hok)
  | exclFourier idx =>
    unfold checkExtLeaf at hok; dsimp only at hok
    cases hget : listGet? exclTable idx with
    | none => rw [hget] at hok; cases hok
    | some e =>
      rw [hget] at hok
      dsimp only at hok
      obtain ⟨_, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hok
      obtain ⟨hbLo, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
      obtain ⟨hbHi, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
      obtain ⟨hvLo, hvHi⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
      have hqEqR : ∀ x y, Base97Eval.qEq x y = true → ratReal x = ratReal y := fun x y hq => by
        unfold Base97Eval.qEq at hq
        obtain ⟨hx, hq'⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hq
        obtain ⟨hy, _⟩ := Iff.mp YuHalf.Cert.band_eq_true_iff hq'
        exact (Base97Sound.qEq_iff hx hy).mp hq
      have hFSβ : FS.β = fc g {i₀} := hSβ
      have hFSv : FS.v = W1 g - fc g {i₀} ^ 2 := hSv
      exact False.elim (hExclTable e (listGet?_mem_bridge hget) FS
        (by rw [hqEqR _ _ hbLo, hFSβ]; exact hmem.2.2.1)
        (by rw [hqEqR _ _ hbHi, hFSβ]; exact hmem.2.2.2.1)
        (by rw [hqEqR _ _ hvLo, hFSv]; exact hmem.2.2.2.2.1)
        (by rw [hqEqR _ _ hvHi, hFSv]; exact hmem.2.2.2.2.2))
  | cert shardIdx localIdx =>
    unfold checkExtLeaf at hok; dsimp only at hok
    cases hs : listGet? leafShards shardIdx with
    | none => rw [hs] at hok; cases hok
    | some sh =>
      rw [hs] at hok; dsimp only at hok
      cases hl : listGet? sh localIdx with
      | none => rw [hl] at hok; cases hok
      | some cLeaf =>
        rw [hl] at hok; dsimp only at hok
        exact hShardsCert sh (listGet?_mem_bridge hs) cLeaf (listGet?_mem_bridge hl)
          hbal hbool hmono hmax (boxEq_sound hok hmem) hW1 hW2

/-- Every balanced monotone Boolean function `g : (Fin N → Bool) → ℝ` has `N > 0` and therefore
admits a maximal level-1 coordinate `i₀ : Fin N` satisfying `0 ≤ fc g {i₀}` and
`∀ i, |fc g {i}| ≤ fc g {i₀}`, with `fc g {i₀} ^ 2 ≤ W1 g` and `0 ≤ W1 g - fc g {i₀} ^ 2`. -/
theorem exists_max_fc_coord {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hbool : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) :
    ∃ i₀ : Fin N,
      0 ≤ fc g {i₀} ∧
      (∀ i : Fin N, |fc g {i}| ≤ fc g {i₀}) ∧
      fc g {i₀} ^ 2 ≤ W1 g := by
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hex : g (fun i => False.elim i.elim0) = 0 := by
      have hbal' : ∑ x : Fin 0 → Bool, g x = 0 := hbal
      have hsum : ∑ x : Fin 0 → Bool, g x = g (fun i => False.elim i.elim0) := by
        rw [Finset.sum_eq_single (fun i => False.elim i.elim0)]
        · intro x _ hx; exfalso; apply hx; funext i; exact i.elim0
        · intro h; exact False.elim (h (Finset.mem_univ _))
      linarith
    rcases hbool (fun i => False.elim i.elim0) with h1 | h1 <;> linarith
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N => fc g {i}) Finset.univ_nonempty
  have hnn : ∀ i : Fin N, 0 ≤ fc g {i} := fun i => fc_singleton_nonneg_of_monotone hmono i
  refine ⟨i₀, hnn i₀, fun i => ?_, ?_⟩
  · rw [abs_of_nonneg (hnn i)]; exact hi₀ i (Finset.mem_univ i)
  · unfold W1
    have hmem : i₀ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i₀
    have hle : fc g {i₀} ^ 2 ≤ ∑ i : Fin N, fc g {i} ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin N => fc g {i} ^ 2) (fun i _ => sq_nonneg _) hmem
    exact hle

end YuQ9.Cert.LeafPolyBridge


