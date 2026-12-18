-- Prove2me | Definitions.hex_f3.hex_26.Def_OAIQ847CP007
-- name    : OAIQ847CP007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:17:58.083576+00:00
-- url     : https://prove2.me/theorems/f326499f-b957-5ae5-aeea-db16bae358bd
-- title:
--   Definitions bundle OAIQ847CP007 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1332 declarations of OpenAI's Lean: 1018 definitions, 26 inductive types or structures, 15 instances and 273 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Arith.Gauge.Candidates`, `OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Poly`, `OAI.NumberTheory.Transcendence.CurvePeriods.Boost.observe`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.ec20782_2128_1_135`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.ec20782_2128_1_139`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.ec20782_2128_1_140`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.ec20782_2128_1_141`, `OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Harness.useAt`, `OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Harness.weight`, `OAI.NumberTheory.Transcendence.CurvePeriods.KeyData.localHigh`, `OAI.NumberTheory.Transcendence.CurvePeriods.KeyData.normalHigh`, `OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Diagonal.sliceAt`, `OAI.NumberTheory.Transcendence.Curves.Bipartite.Partial`, `OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle.Loop.regular`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Approx`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.ψ`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.Circles`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.curve`, `OAI.NumberTheory.Transcendence.Curves.Kernel.Trim.sign`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_100`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1000`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1001`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1002`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1007`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_101`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1013`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1014`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1015`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1016`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1017`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1019`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_102`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1020`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1021`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1023`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1024`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1026`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1028`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1029`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_103` and 1004 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arith_Galois`, `Transcendence_Arith_Gauge_Operations`, `Transcendence_CurvePeriods_Boost_Transfer`, `Transcendence_CurvePeriods_Bridge_Recovery`, `Transcendence_CurvePeriods_Descent_Harness`, `Transcendence_CurvePeriods_Jets_Global`, `Transcendence_CurvePeriods_Seed_Interpolation`, `Transcendence_Curves_Localization_Cauchy`, `Transcendence_Curves_Localization_Trim`, `Transcendence_Curves_Localization_Uniformization`, `Transcendence_Curves_Patching`, `Transcendence_Curves_Paths_Graph`, `Transcendence_Deep_Gauss_Core`, `Transcendence_Exponential_ME_Estimates`, `Transcendence_Shared_Compound`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_PatchCrossing`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Dual_LaurentSpec`, `Transcendence_Tensor_Dual_Multiplicity`, `Transcendence_Tensor_Dual_Probe`, `Transcendence_Tensor_Dual_Spec`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Price_Power`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Final`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Routes`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_Tropical_Trajectory`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_LogPrice`, `Transcendence_Torsion_ZHat`.
--
--   **Imports.** It imports the bundles `OAIQ847CP000`, `OAIQ847CP001`, `OAIQ847CP002` and `OAIQ847CP003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP012`, `OAIQ847CP013`, `OAIQ847CP014` and `OAIQ847CP017`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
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
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Definitions.hex_09.hex_22.Def_OAIQ847CP000
import Definitions.hex_af.hex_47.Def_OAIQ847CP001
import Definitions.hex_96.hex_79.Def_OAIQ847CP002
import Definitions.hex_6a.hex_1d.Def_OAIQ847CP003

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Galois
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

/-! ## Dual -/

/-! ## Tensor seminorm -/

section

variable {g : V → ℝ} {h : W → ℝ}

abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}

end

/-! ## Contractions -/

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-step dual boosting

Taylor coefficients against the probe function can be transferred
through small displacements at a small cost to the order of nonvanishing,
as in the local split-power argument. Here we have nonvanishing **at a
specified jet**, to be maintained through the displacement. The key
arithmetic step `Stage.propagate` then moves to a conjugate, low-price
coefficient in a low chart; one final displacement cuts a descendant.

This completes the boost step of paper 6 in a dual form, assuming the
jet estimate.

Guide to the proof (see `Spec` for the statement).
Keep the integral probe fixed. A "split" below is a Taylor coefficient
`splitDot` of the probe at a polynomial tuple along a direction.
`Goal` asks for nonvanishing in a descendant, i.e., after returning to
chart coordinates at some low model and taking an admissible coefficient,
with order increase at most `k / m`.

* `Ready.works`: find a stage by `JetEstimate` applied to a split with
  integral inputs (more precisely a coefficient in the parameters).
  This gives quantitative nonvanishing after the high substitution and
  application of the stage's jet functional.
* `of_family`: specialize the parameters to roots of unity retaining
  this lower bound. Work now in base coordinates.
* `of_deform`: move to an approximable tuple on the deformation,
  retaining the jet bound (again by Fourier filtering). Move to the
  arithmetic approximant by `displace`, retaining at least nonvanishing
  and allowing order increase at most `k / (2m)`.
* `of_arith`: replace the direction also with an arithmetic direction.
  Now the split is an arithmetic polynomial of controlled height,
  detected by the jet. Propagate (`via_den`, using the product formula)
  to quantitatively detect a conjugate of the split by an admissible
  coefficient functional in a low chart.
* `of_low`: second displacement to a low model; conclude `Goal`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)

variable {L : ℕ} {p : Pace L}
  {I : Type} [Fintype I] {k : ℕ} {f : (Fin k → I) → ℤ}

open MvPolynomial Pace
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] [NumberField K] {i : Arith.RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}
  {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ}
  {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

abbrev Poly (L : ℕ) := MvPolynomial (Vars L) ℂ

def observe (e : n ↪ Lane L) (M : Samples L → Matrix n n ℂ)
    (a : Vars L →₀ ℕ) : Poly L →ₗ[ℂ] ℂ :=
  (lcoeff ℂ a).comp (pump e M).toLinearMap

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Layout
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

namespace Layout

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

variable (L : Layout S X) (M : Layout S Y)

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

/-- A reindexing function that acts independently at each site. -/
def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]

end Layout

/-! ## Tensor products -/

/-! ## Shared labels -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor price bounds

We use a **synthetic supply** predicate `TP` for tensor price upper bounds,
rather than committing to a particular dual price function.

Roughly, `TP L T p` means that tensor powers can be supplied by short sums of
wire networks at asymptotic cost at most `p` per copy. This is deliberately a
weak requirement. Each summand can have its own wires, cost allocation,
auxiliary sites and local tensors. Restrictions are exact but the magnitudes
and fields of definition of coefficients are not controlled.

This module defines the predicate and associated data. Rules (including
sharp sum bounds) and obstructions are developed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X : Type}

variable [Dist S]

/-- Upper bound on price per bit to share a label among sites in `A`. -/
structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Recovery
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for low-side recovery

Two protocols as tensor restrictions:

* When using a regular low gate, between the gauge frames the whole
  central part of the computation is obtained using the next scalar
  register. We need passive wires in addition; in particular, to let
  the input see its position, a coarse label for the active track
  takes a detour (W–A–B).
* When using a rank loss term, we send even the carrier for this track
  on that detour. Now the gate itself can be executed at the input,
  up to factoring, so this time our A–B wire is thin.

Both price estimates and asymptotics will be handled separately.
Here we check shapes and the tensor algebra.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

/-! ## Paying for a sum with broadcast from B -/

@[reducible] noncomputable def ec20782_2128_1_135 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_130 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_139 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_135 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_140 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_139 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_141 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_130 P ec_h0

/-! ## Resources -/

/-! ## Expand one term of the script -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Layout_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩

/-- Support sites can be told apart by their agreement tests. -/
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

/-! ## Map identities -/

@[simp] theorem map_id : L.map id = L := by
  ext s x y
  simp

theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  ext s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl

@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  ext t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  ext s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  ext s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

/-! ## Local maps -/

theorem local_id : L.Local L id := fun _ _ _ => id

theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

section
variable {L M N D}

theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)

theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

/-- An injective local function also reflects agreement at each site. -/
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs

theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]

end

/-! ## Decomposition into site indices -/

def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩

/-- The actual index at one site: quotient by agreement there. -/
abbrev Leg (s : S) := Quotient (L.setoid s)

def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

variable {L} in
def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h

variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

instance instNonemptyLeg [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

/-! ## Restriction calculus -/

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Pull back along a local map, multiply by a pure tensor and sum out
an index. -/
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

/-! ## Short sums -/

namespace ShortSupply

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

end ShortSupply

/-! ## Tensor price upper bounds -/

namespace TP

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

end TP

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Power
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking roots of price upper bounds

If a block (tensor power) is a sum of terms with price bounds, the
`ShortSupply` witnesses for those terms combine over repetitions of the
block. In the log-cardinality rate we need only pay an additional
`bits`(index set) per block. In particular we have a price upper bound
if blocks give arbitrarily good rates with o(block length) additional
bits.

The bookkeeping uses `Rate`: supplies along affine lines with arbitrary
fixed overhead in cost and log-cardinality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor-price multiplicity obstruction

For arithmetic applications we want high-multiplicity vanishing with
controlled coefficient height. We obtain this at any fixed layout and
format, in all sufficiently high degrees.

The coefficients are indexed by words; they describe a homogeneous
polynomial, obtained by pairing against a tensor power. `PairVanishes`
asserts vanishing to order strictly greater than `θ*n` at an atom of
discount `g`, along a direction of price within `d` of the benchmark.
Even when the overhead `h` for pricing arbitrary tensors is very large,
the multiplicity ratio can be taken independent of `h`. It is the
*coefficient height bound* which grows with `h`.

This is a dual form of the meshes/truncations used in the arithmetic
transfer arguments in the target papers. The multiplicity obstruction
serves all six papers, in conjunction with product-formula iteration
for sensor certificates or the direct transfer criterion of
`TransferSpec` here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I X : Type}

/-- Algebraic-integer atom. `Cheap` will be a price bound, tested in all conjugates. -/
structure Atom (Cheap : (I → ℂ) → ℝ → Prop) (B p : ℝ) (T : I → qbar) : Prop where
  integral (i : I) : IsIntegral ℤ (T i)
  house (σ : qbar →+* ℂ) (i : I) : ‖σ (T i)‖ ≤ (2 : ℝ) ^ B
  cheap (σ : qbar →+* ℂ) : Cheap (σ ∘ T) p

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Harness
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External operations on a bridge

The elementary bridge has no spectators, and concerns the raw
tensor (no local restrictions). To use such a bridge to run the descent
engine we ask for the following external operations:

* Tensor product with a passive spectator;
* Local restrictions;
* Add a cashed-in part.

Here we handle the arithmetic and universality steps to do that.
The harness lemma `Harness.makes` reduces our task to checking
**purely geometric** postconditions on the low model, on doing
these operations, working always in the polynomial ring. This
in particular separates out the verification of cost bounds from
heights of universal polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial
open Shape hiding C
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L}
variable {O I J : Shape} {P : Type}

/-! ## Cash -/

variable {h h' c c' : ℝ}

/-! ## The harness lemma -/

variable {n τ : Type} [Fintype n] [DecidableEq n]

namespace Harness

variable {F : J.Idx → ℂ}
  {f d : ℝ}

section
variable (F) (g : (I.prod J).Param O → P) (r : O.Idx → MvPolynomial P ℂ)

/-- Linear part of the harness specialization. -/
def weight (z : O.Idx) (i : I.Idx) : MvPolynomial P ℂ :=
  ∑ j, Local.kernel (MvPolynomial.X ∘ g) (pair i j) z * C (F j)

/-- Harness operations, affine form. -/
def useAt {S : Type} [CommRing S]
    (base : ℂ →+* S) (q : P → S) (Y : I.Idx → S) (z : O.Idx) : S :=
  eval₂Hom base q (r z) + ∑ i, eval₂Hom base q (weight F g z i) * Y i

end

end Harness

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Jets_Global
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global jet estimate

We detect jets over the completion at the tilted place. If that place
is finite, we are in the trivial-comparison case; here detection is
needed only for nonvanishing. We have to transfer it to the high
chart at the distinguished archimedean place with a lower bound,
which comes from the product formula.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith NumberField MvPolynomial
open Real (exp)

namespace KeyData
open Jets

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K} (D : KeyData i cmp S)

def localHigh (H : ℕ) (u : S) (X : Matrix n n K) : Matrix n n u.val.Completion :=
  (H : u.val.Completion) • D.eval i u X

def normalHigh (H : ℕ) (X : Matrix n n K) :
    Matrix n n D.tilt.val.Completion :=
  (H : D.tilt.val.Completion)⁻¹ • (D.eval i D.tilt X)⁻¹

/-! ## Product formula in the algebraic case -/

open Filter

end

end KeyData

/-! ## Assembly -/

open Jets

end OAI.NumberTheory.Transcendence.CurvePeriods
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Interpolation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation at the diagonal

Integers on the diagonal of an m-box, with rectangular jets.
With well-separated side lengths D_i, p^m such points will see every
polynomial in the box already at depths only slightly above D_i/p.

This supplies the separation/spanning step in P6 §i9 without an
intersection estimate. We work at an auxiliary small prime p. Reading
one base-p digit at a time, we can distinguish the polynomial in the
first variable mod p from jets at the p residues. The slop in depth
there gives enough p-adic precision to run recursively in the other
variables.

The application is to characteristic zero: `Diagonal.interpolate`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

namespace Diagonal

/-! ## Univariate via all residues -/

/-!
## Recursive argument

We prove a quantitative form of injectivity over ℤ (`Bound`). From high
divisibility of the data for a box polynomial f, we must recover at
least one digit (mod p); repeating gives the estimate.

By univariate interpolation mod p on the first variable, it suffices
to detect mod p a slice (a jet in that variable alone at an integer
residue r). For t ≡ r mod p, shift first-coordinate jets from t back
to r; although we do not have the whole derivative list, we have
enough slack to approximate p-adically, and now the slice's
remaining-coordinate jets at these centers t are highly divisible.

On the renormalized box with first variable omitted and translated
and scaled remaining variables, t is a good full set of centers
again, so induction supplies the claim for the slice.
-/
variable {p m : ℕ}

section
variable {D : Fin (m+1) → ℕ}

/-- Jet in the first variable only. -/
def sliceAt (r : ℤ) (d : ℕ) (f : Monos D → ℤ)
    (a : Monos (fun i => D (Fin.succ i))) : ℤ :=
  ∑ i : Fin (D 0), pascal r d i.val * f (Fin.cons i a)

end

end Diagonal

/-! ## Interpolation over ℂ -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Cauchy
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cauchy polynomialization

* Global Cauchy formula for a cycle of circles, with a winding number
  condition.
* Polynomial approximation on a subset with varying norms, **not**
  assumed to be locally constant or continuous. We use a low-degree
  extension hypothesis on individual values on the contours; a weighted
  division controls each Cauchy integrand modulo polynomials, and we
  pass to averages by closed convexity.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle

/-! ## Circle averages -/

variable {c : ℂ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℂ E] {V : Set ℂ}

/-! ## One contour -/

namespace Loop

variable (L : Loop)

def regular (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => (b - L.c) • dslope f z b) L.c L.r

end Loop

/-! ## Cauchy formula -/

/-! ## Approximation -/

end OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Uniformization
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniformization of open sets omitting two points, for localization

For bounded targets, consider projections with analytic inverse branches
as desired, but from a possibly smaller open subset of the disc.
Try to *minimize* the absolute derivative at 0. Pullback through
two-sheeted disc maps branched at omitted points shows that domains of
near minimizers must fill out the disc. Now exhaust the actual target by
bounded targets and take limits, using normality (Schottky), both of
projections and of inverse branches.

No global statements like surjectivity needed. We use the local
disc-lifting property directly instead of covering-space terminology.

Also prove the derivative square-sum estimate for inverse branches
by Bloch and a packing bound.
-/

open Filter Metric Set
open scoped Topology ComplexConjugate

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc

variable {U V : Set ℂ} {x z a : ℂ} {f : ℂ → ℂ}

/-! ## Disc automorphisms -/

/-! ## Branch derivative estimates -/

/-! ## Squaring operation -/

variable {b : ℂ}

def ψ (b : ℂ) : ℂ → ℂ := T (b^2) ∘ (T b ^ 2)

/-! ## Approximate projections for bounded targets -/

/-! ## Taking limits -/

structure Approx (U : Set ℂ) (x : ℂ) (p : Ultrafilter ℕ) (W S : ℕ → Set ℂ)
    (F : ℕ → ℂ → ℂ) : Prop where
  cov (n : ℕ) : Cover (W n) x (S n) (F n)
  sub (n : ℕ) : W n ⊆ U
  source {r : ℝ} : r < 1 → ∀ᶠ n in (p : Filter ℕ), ball 0 r ⊆ S n
  target {c : ℂ} {r : ℝ} : ball c r ⊆ U → ∀ᶠ n in (p : Filter ℕ), ball c r ⊆ W n

/-! ## Fibre API and packing estimate -/

open MeasureTheory

end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Trim
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The trimmed region and estimates for polynomialization

Use circular contours at radii exp(T), exp(-T), and a projecting
disc as constructed in `Weight` for the region with these radii relaxed
by a factor two. This ensures path complexity and growth can later
be controlled. Here we check the weight estimates are still good on
the contours themselves: given a pushforward with suitable cost bound,
we can polynomialize it.
-/

noncomputable section

open Set Metric
open Real (exp)

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Trim

open CircleCycle Poincare

/-! ## Scales -/

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

/-! ## Domain -/

/-! ## Contours -/

abbrev Circles (A : Finset ℂ) (R : ℝ) := Option (holes A R)

def curve (T : ℝ) : Circles A R → Loop
  | none => ⟨0, exp T, Real.exp_pos _⟩
  | some a => ⟨a, exp (-T), Real.exp_pos _⟩

def sign : Circles A R → ℂ
  | none => 1
  | some _ => -1

end OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Patching
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Patching curves by a pair of projections

A pair of principal opens covering the curve can be chosen via projections,
i.e., each is given as a cover of a punctured line. We give an explicit
equalizer diagram for functions and forms and package overlap algebras for
convenient use avoiding instance diamonds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

section Pull
variable (k A B R : Type) [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra A B] [Algebra B R] [Algebra A R]
  [IsScalarTower k A B] [IsScalarTower k B R] [IsScalarTower k A R] [IsScalarTower A B R]

attribute [local instance] SMulCommClass.of_commMonoid
open KaehlerDifferential

omit [Algebra k A] [IsScalarTower k A B] [IsScalarTower k A R] in
lemma locForm (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (Submonoid.powers s) ((omegaPull k B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _

end Pull

open TensorProduct

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_Graph
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path coordinates from a bipartite decomposition

Suppose a space is covered by two opens U, V, each made up of
contractible patches, and likewise for the overlap. We use
a spanning tree of the resulting graph; paths carry words in the
remaining edges. A positive crossing goes **from U to V**.

Construction via monodromy: glue two frames using edge labels.
* Generation (surjectivity) by connectedness of the tree.
* Faithfulness (injectivity): every monodromy factors through ours,
  because we can trivialize on each patch and renormalize along the tree
  (possible by acyclicity).
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves
namespace Bipartite

variable {X A B : Type} [TopologicalSpace X]

section Tree

/-! A tree criterion with just what we'll need. -/

variable {V E : Type} (l r : E → V)

variable {l r}

structure Partial (l r : E → V) (T : Set E) (s : Set V) : Prop where
  ends : ∀ e ∈ T, l e ∈ s ∧ r e ∈ s
  joins : Joins l r T s
  sync : Sync l r T
  card : T.ncard + 1 = s.ncard
  ne : s.Nonempty

end Tree

end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Gauss_Core
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauss fields: basics

Tools for vertical estimates in sections V, N, R (paper 1).

* `OAI.NumberTheory.Transcendence.IsGauss`: a variable inside a normed field having
  the Gauss property over a smaller field.
* `OAI.NumberTheory.Transcendence.gaussAbs`: absolute value on a rational function
  field.

The input field need not carry normed-field instances (e.g. using
different places of one number field).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

variable {k : Type*} [Field k]

section

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

/-- The Gauss absolute value of a rational function. -/
def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)

@[simp] theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _

@[simp] theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]

@[simp] theorem gaussAbs_algebraMap (a : k) :
    gaussAbs v hv (algebraMap k (RatFunc k) a) = v a :=
  gaussAbs_C v hv a

@[simp] theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp

@[simp] theorem gaussAbs_coe (f : k[X]) : gaussAbs v hv f = f.gaussNorm v 1 :=
  gaussAbs_polynomial v hv f

end

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_430_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 373293136) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3780) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_13 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_29 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_46 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316644) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72351784) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777220) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335544484) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_94 :
    Real :=
  ec60404_430_1_29 (nat_lit 2)

@[reducible] noncomputable def ec60404_430_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_96 :
    Real :=
  ec60404_430_1_29 (nat_lit 8)

@[reducible] noncomputable def ec60404_430_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec60404_430_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec60404_430_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335544484) ec60404_430_1_87

@[reducible] noncomputable def ec60404_430_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_53

@[reducible] noncomputable def ec60404_430_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_430_1_41

@[reducible] noncomputable def ec60404_430_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_430_1_34

@[reducible] noncomputable def ec60404_430_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_42

@[reducible] noncomputable def ec60404_430_1_113 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec60404_430_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_430_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec60404_430_1_48

@[reducible] noncomputable def ec60404_430_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) ec60404_430_1_17

@[reducible] noncomputable def ec60404_430_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316644) ec60404_430_1_81

@[reducible] noncomputable def ec60404_430_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72351784) ec60404_430_1_85

@[reducible] noncomputable def ec60404_430_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_430_1_36

@[reducible] noncomputable def ec60404_430_1_120 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec60404_430_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_430_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec60404_430_1_56

@[reducible] noncomputable def ec60404_430_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_28

@[reducible] noncomputable def ec60404_430_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_40

@[reducible] noncomputable def ec60404_430_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_12

@[reducible] noncomputable def ec60404_430_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_430_1_48

@[reducible] noncomputable def ec60404_430_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_430_1_50

@[reducible] noncomputable def ec60404_430_1_133 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec60404_430_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_430_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec60404_430_1_57

@[reducible] noncomputable def ec60404_430_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23

@[reducible] noncomputable def ec60404_430_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_430_1_38

@[reducible] noncomputable def ec60404_430_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_430_1_43

@[reducible] noncomputable def ec60404_430_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_430_1_25

@[reducible] noncomputable def ec60404_430_1_141 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_430_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec60404_430_1_59

@[reducible] noncomputable def ec60404_430_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3780) ec60404_430_1_9

@[reducible] noncomputable def ec60404_430_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_75

@[reducible] noncomputable def ec60404_430_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_430_1_57

@[reducible] noncomputable def ec60404_430_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_430_1_56

@[reducible] noncomputable def ec60404_430_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 373293136) ec60404_430_1_5

@[reducible] noncomputable def ec60404_430_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_430_1_67

@[reducible] noncomputable def ec60404_430_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_26

@[reducible] noncomputable def ec60404_430_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59

@[reducible] noncomputable def ec60404_430_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_430_1_44

@[reducible] noncomputable def ec60404_430_1_154 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec60404_430_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_430_1_40

@[reducible] noncomputable def ec60404_430_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_89

@[reducible] noncomputable def ec60404_430_1_158 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_430_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_430_1_23

@[reducible] noncomputable def ec60404_430_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_79

@[reducible] noncomputable def ec60404_430_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) ec60404_430_1_54

@[reducible] noncomputable def ec60404_430_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777220) ec60404_430_1_86

@[reducible] noncomputable def ec60404_430_1_166 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec60404_430_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_430_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec60404_430_1_41

@[reducible] noncomputable def ec60404_430_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_95

@[reducible] noncomputable def ec60404_430_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_104

@[reducible] noncomputable def ec60404_430_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_102

@[reducible] noncomputable def ec60404_430_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_143

@[reducible] noncomputable def ec60404_430_1_212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec60404_430_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_123) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_430_1_123

@[reducible] noncomputable def ec60404_430_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_128

@[reducible] noncomputable def ec60404_430_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_430_1_140

@[reducible] noncomputable def ec60404_430_1_220 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316488) ec60404_430_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) ec60404_430_1_162) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503316488) ec60404_430_1_162

@[reducible] noncomputable def ec60404_430_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) ec60404_430_1_162

@[reducible] noncomputable def ec60404_430_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_121

@[reducible] noncomputable def ec60404_430_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) ec60404_430_1_114

@[reducible] noncomputable def ec60404_430_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec60404_430_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec60404_430_1_144

@[reducible] noncomputable def ec60404_430_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_134

@[reducible] noncomputable def ec60404_430_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_430_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_430_1_150

@[reducible] noncomputable def ec60404_430_1_234 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_430_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_134) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_430_1_134

@[reducible] noncomputable def ec60404_430_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec60404_430_1_145 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_430_1_145

@[reducible] noncomputable def ec60404_430_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_106

@[reducible] noncomputable def ec60404_430_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_123

@[reducible] noncomputable def ec60404_430_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_430_1_110

@[reducible] noncomputable def ec60404_430_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_161

@[reducible] noncomputable def ec60404_430_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_111

@[reducible] noncomputable def ec60404_430_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_149

@[reducible] noncomputable def ec60404_430_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_430_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_430_1_134

@[reducible] noncomputable def ec60404_430_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_157

@[reducible] noncomputable def ec60404_430_1_295 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_298 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316488) ec60404_430_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503316488) ec60404_430_1_221

@[reducible] noncomputable def ec60404_430_1_357 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_430_1_298

@[reducible] noncomputable def ec60404_430_1_361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec60404_430_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec60404_430_1_240

@[reducible] noncomputable def ec60404_430_1_368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_430_1_46 ec60404_430_1_103 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_430_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_430_1_231 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_430_1_231

@[reducible] noncomputable def ec60404_430_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_269

@[reducible] noncomputable def ec60404_430_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec60404_430_1_82 ec60404_430_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec60404_430_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_239

@[reducible] noncomputable def ec60404_430_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  ec60404_430_1_13 ec60404_430_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec60404_430_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_222

@[reducible] noncomputable def ec60404_430_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec60404_430_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_430_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_258

@[reducible] noncomputable def ec60404_430_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_245

@[reducible] noncomputable def ec60404_430_1_438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  ec60404_430_1_21 ec60404_430_1_104 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec60404_430_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_214

@[reducible] noncomputable def ec60404_430_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_208

@[reducible] noncomputable def ec60404_430_1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_283

@[reducible] noncomputable def ec60404_430_1_452 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_298

@[reducible] noncomputable def ec60404_430_1_454 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_430_1_307

@[reducible] noncomputable def ec60404_430_1_465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 373293136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 373293136) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 373293136) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 373293136))

@[reducible] noncomputable def ec60404_430_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_441

@[reducible] noncomputable def ec60404_430_1_467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316644) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503316644) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503316644))

@[reducible] noncomputable def ec60404_430_1_468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec60404_430_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec60404_430_1_473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec60404_430_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_391

@[reducible] noncomputable def ec60404_430_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72351784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72351784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72351784) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72351784))

@[reducible] noncomputable def ec60404_430_1_478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15833498624))

@[reducible] noncomputable def ec60404_430_1_482 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec60404_430_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec60404_430_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec60404_430_1_82 ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec60404_430_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200))

@[reducible] noncomputable def ec60404_430_1_493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_430_1_46 ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_430_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_414

@[reducible] noncomputable def ec60404_430_1_508 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 576555600))

@[reducible] noncomputable def ec60404_430_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777220) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777220) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16777220))

@[reducible] noncomputable def ec60404_430_1_514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 723530640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 723530640) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 723530640))

@[reducible] noncomputable def ec60404_430_1_517 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335544484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335544484) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335544484) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 335544484))

@[reducible] noncomputable def ec60404_430_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec60404_430_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_428

@[reducible] noncomputable def ec60404_430_1_533 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 270216149448786028))

@[reducible] noncomputable def ec60404_430_1_534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_430_1_16 ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_430_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_422

@[reducible] noncomputable def ec60404_430_1_542 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec60404_430_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_440

@[reducible] noncomputable def ec60404_430_1_551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec60404_430_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec60404_430_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_445

@[reducible] noncomputable def ec60404_430_1_559 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec60404_430_1_560 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3780) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3780) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3780))

@[reducible] noncomputable def ec60404_430_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_436

@[reducible] noncomputable def ec60404_430_1_563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2971056094284912660724285184000))

@[reducible] noncomputable def ec60404_430_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851670039762000))

@[reducible] noncomputable def ec60404_430_1_567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) (nat_lit 1) ec60404_430_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 697704986845303179768523464784826800))

@[reducible] noncomputable def ec60404_430_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_549

@[reducible] noncomputable def ec60404_430_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_531

@[reducible] noncomputable def ec60404_430_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_466

@[reducible] noncomputable def ec60404_430_1_629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_541

@[reducible] noncomputable def ec60404_430_1_632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_561

@[reducible] noncomputable def ec60404_430_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_430_1_16 ec60404_430_1_298 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_430_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_502

@[reducible] noncomputable def ec60404_430_1_647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_474

@[reducible] noncomputable def ec60404_430_1_660 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_556

@[reducible] noncomputable def ec60404_430_1_668 :
    Real :=
  ec60404_430_1_357 ec60404_430_1_196

@[reducible] noncomputable def ec60404_430_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_596

@[reducible] noncomputable def ec60404_430_1_670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_629

@[reducible] noncomputable def ec60404_430_1_671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_660

@[reducible] noncomputable def ec60404_430_1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_602

@[reducible] noncomputable def ec60404_430_1_676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_613

@[reducible] noncomputable def ec60404_430_1_683 :
    Real :=
  ec60404_430_1_357 ec60404_430_1_193

@[reducible] noncomputable def ec60404_430_1_694 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_643

@[reducible] noncomputable def ec60404_430_1_697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_647

@[reducible] noncomputable def ec60404_430_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_632

@[reducible] noncomputable def ec60404_430_1_706 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_698

@[reducible] noncomputable def ec60404_430_1_711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_676

@[reducible] noncomputable def ec60404_430_1_714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_697

@[reducible] noncomputable def ec60404_430_1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_694

@[reducible] noncomputable def ec60404_430_1_721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_673

@[reducible] noncomputable def ec60404_430_1_728 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_670

@[reducible] noncomputable def ec60404_430_1_729 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_683

@[reducible] noncomputable def ec60404_430_1_732 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_668

@[reducible] noncomputable def ec60404_430_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_671

@[reducible] noncomputable def ec60404_430_1_738 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_669

@[reducible] noncomputable def ec60404_430_1_739 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_430_1_732

@[reducible] noncomputable def ec60404_430_1_740 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_430_1_729

@[reducible] noncomputable def ec60404_430_1_742 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_430_1_41) :=
  ec60404_430_1_166 ec60404_430_1_93 ec60404_430_1_403

@[reducible] noncomputable def ec60404_430_1_743 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_430_1_48) :=
  ec60404_430_1_113 ec60404_430_1_100 ec60404_430_1_438

@[reducible] noncomputable def ec60404_430_1_747 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_430_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_430_1_36 ec60404_430_1_103 ec60404_430_1_424

@[reducible] noncomputable def ec60404_430_1_751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_733

@[reducible] noncomputable def ec60404_430_1_754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_711

@[reducible] noncomputable def ec60404_430_1_756 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_721

@[reducible] noncomputable def ec60404_430_1_757 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_706

@[reducible] noncomputable def ec60404_430_1_759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_714

@[reducible] noncomputable def ec60404_430_1_760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_728

@[reducible] noncomputable def ec60404_430_1_762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_738

@[reducible] noncomputable def ec60404_430_1_765 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_717

@[reducible] noncomputable def ec60404_430_1_772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_430_1_16 ec60404_430_1_683 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_430_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_430_1_41) :=
  ec60404_430_1_166 ec60404_430_1_102 ec60404_430_1_491

@[reducible] noncomputable def ec60404_430_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 373293136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 373293136) ec60404_430_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 373293136) ec60404_430_1_5 ec60404_430_1_95 ec60404_430_1_465

@[reducible] noncomputable def ec60404_430_1_775 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3780) ec60404_430_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3780) ec60404_430_1_9 ec60404_430_1_100 ec60404_430_1_560

@[reducible] noncomputable def ec60404_430_1_777 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_40) :=
  ec60404_430_1_154 ec60404_430_1_100 ec60404_430_1_542

@[reducible] noncomputable def ec60404_430_1_778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_430_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec60404_430_1_43 ec60404_430_1_98 ec60404_430_1_468

@[reducible] noncomputable def ec60404_430_1_779 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_430_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) ec60404_430_1_38 ec60404_430_1_104 ec60404_430_1_478

@[reducible] noncomputable def ec60404_430_1_780 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_430_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec60404_430_1_44 ec60404_430_1_96 ec60404_430_1_484

@[reducible] noncomputable def ec60404_430_1_781 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_430_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_430_1_25 ec60404_430_1_104 ec60404_430_1_482

@[reducible] noncomputable def ec60404_430_1_782 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_430_1_16 ec60404_430_1_668 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_430_1_783 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_430_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec60404_430_1_67 ec60404_430_1_98 ec60404_430_1_528

@[reducible] noncomputable def ec60404_430_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_760

@[reducible] noncomputable def ec60404_430_1_786 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_765

@[reducible] noncomputable def ec60404_430_1_787 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec60404_430_1_749

@[reducible] noncomputable def ec60404_430_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_756

@[reducible] noncomputable def ec60404_430_1_790 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_757

@[reducible] noncomputable def ec60404_430_1_791 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_749

@[reducible] noncomputable def ec60404_430_1_792 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_430_1_749

@[reducible] noncomputable def ec60404_430_1_794 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_762

@[reducible] noncomputable def ec60404_430_1_796 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_759

@[reducible] noncomputable def ec60404_430_1_798 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_754

@[reducible] noncomputable def ec60404_430_1_800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_751

@[reducible] noncomputable def ec60404_430_1_802 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777220) ec60404_430_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777220) ec60404_430_1_86 ec60404_430_1_197 ec60404_430_1_511

@[reducible] noncomputable def ec60404_430_1_805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_786

@[reducible] noncomputable def ec60404_430_1_806 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_430_1_792

@[reducible] noncomputable def ec60404_430_1_812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_794

@[reducible] noncomputable def ec60404_430_1_815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_800

@[reducible] noncomputable def ec60404_430_1_817 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_796

@[reducible] noncomputable def ec60404_430_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_798

@[reducible] noncomputable def ec60404_430_1_827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_789

@[reducible] noncomputable def ec60404_430_1_829 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_784

@[reducible] noncomputable def ec60404_430_1_830 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_790

@[reducible] noncomputable def ec60404_430_1_834 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 723530640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) ec60404_430_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 723530640) ec60404_430_1_17 ec60404_430_1_295 ec60404_430_1_514

@[reducible] noncomputable def ec60404_430_1_836 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_28 ec60404_430_1_295 ec60404_430_1_492

@[reducible] noncomputable def ec60404_430_1_837 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  ec60404_430_1_141 ec60404_430_1_298 ec60404_430_1_534

@[reducible] noncomputable def ec60404_430_1_839 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_430_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_430_1_34 ec60404_430_1_295 ec60404_430_1_508

@[reducible] noncomputable def ec60404_430_1_844 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_827

@[reducible] noncomputable def ec60404_430_1_845 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_823

@[reducible] noncomputable def ec60404_430_1_848 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_815

@[reducible] noncomputable def ec60404_430_1_855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_830

@[reducible] noncomputable def ec60404_430_1_858 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_817

@[reducible] noncomputable def ec60404_430_1_859 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_829

@[reducible] noncomputable def ec60404_430_1_861 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_812

@[reducible] noncomputable def ec60404_430_1_865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_805

@[reducible] noncomputable def ec60404_430_1_870 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  ec60404_430_1_13 ec60404_430_1_792 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec60404_430_1_874 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_859

@[reducible] noncomputable def ec60404_430_1_875 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_861

@[reducible] noncomputable def ec60404_430_1_877 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_844

@[reducible] noncomputable def ec60404_430_1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_855

@[reducible] noncomputable def ec60404_430_1_888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_865

@[reducible] noncomputable def ec60404_430_1_889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_858

@[reducible] noncomputable def ec60404_430_1_892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_845

@[reducible] noncomputable def ec60404_430_1_894 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_848

@[reducible] noncomputable def ec60404_430_1_895 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  ec60404_430_1_141 ec60404_430_1_452 ec60404_430_1_634

@[reducible] noncomputable def ec60404_430_1_908 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_430_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_430_1_119 ec60404_430_1_98 ec60404_430_1_747

@[reducible] noncomputable def ec60404_430_1_910 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_875

@[reducible] noncomputable def ec60404_430_1_912 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_889

@[reducible] noncomputable def ec60404_430_1_913 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_877

@[reducible] noncomputable def ec60404_430_1_914 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_430_1_129) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec60404_430_1_129 ec60404_430_1_93 ec60404_430_1_743

@[reducible] noncomputable def ec60404_430_1_915 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_894

@[reducible] noncomputable def ec60404_430_1_919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_874

@[reducible] noncomputable def ec60404_430_1_920 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_887

@[reducible] noncomputable def ec60404_430_1_921 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_892

@[reducible] noncomputable def ec60404_430_1_922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_888

@[reducible] noncomputable def ec60404_430_1_925 :
    Real :=
  ec60404_430_1_357 ec60404_430_1_791

@[reducible] noncomputable def ec60404_430_1_930 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_430_1_140) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_430_1_140 ec60404_430_1_100 ec60404_430_1_781

@[reducible] noncomputable def ec60404_430_1_933 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_912

@[reducible] noncomputable def ec60404_430_1_934 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_921

@[reducible] noncomputable def ec60404_430_1_935 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_430_1_137) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec60404_430_1_137 ec60404_430_1_93 ec60404_430_1_778

@[reducible] noncomputable def ec60404_430_1_937 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_920

@[reducible] noncomputable def ec60404_430_1_938 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  ec60404_430_1_141 ec60404_430_1_683 ec60404_430_1_534

@[reducible] noncomputable def ec60404_430_1_939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_919

@[reducible] noncomputable def ec60404_430_1_940 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  ec60404_430_1_141 ec60404_430_1_668 ec60404_430_1_534

@[reducible] noncomputable def ec60404_430_1_941 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_915

@[reducible] noncomputable def ec60404_430_1_942 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72351784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72351784) ec60404_430_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72351784) ec60404_430_1_85 ec60404_430_1_683 ec60404_430_1_476

@[reducible] noncomputable def ec60404_430_1_944 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_430_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec60404_430_1_109 ec60404_430_1_97 ec60404_430_1_773

@[reducible] noncomputable def ec60404_430_1_945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_913

@[reducible] noncomputable def ec60404_430_1_949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_922

@[reducible] noncomputable def ec60404_430_1_950 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_910

@[reducible] noncomputable def ec60404_430_1_951 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_430_1_151) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec60404_430_1_151 ec60404_430_1_102 ec60404_430_1_780

@[reducible] noncomputable def ec60404_430_1_953 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3780) ec60404_430_1_142) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3780) ec60404_430_1_142 ec60404_430_1_95 ec60404_430_1_775

@[reducible] noncomputable def ec60404_430_1_962 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_430_1_925

@[reducible] noncomputable def ec60404_430_1_964 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_949

@[reducible] noncomputable def ec60404_430_1_965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_941

@[reducible] noncomputable def ec60404_430_1_966 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_933

@[reducible] noncomputable def ec60404_430_1_967 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_934

@[reducible] noncomputable def ec60404_430_1_968 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_937

@[reducible] noncomputable def ec60404_430_1_969 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_950

@[reducible] noncomputable def ec60404_430_1_972 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777220) ec60404_430_1_165) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777220) ec60404_430_1_165 ec60404_430_1_102 ec60404_430_1_802

@[reducible] noncomputable def ec60404_430_1_973 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_939

@[reducible] noncomputable def ec60404_430_1_974 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_945

@[reducible] noncomputable def ec60404_430_1_984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_968

@[reducible] noncomputable def ec60404_430_1_985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_964

@[reducible] noncomputable def ec60404_430_1_994 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_430_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_430_1_50 ec60404_430_1_749 ec60404_430_1_553

@[reducible] noncomputable def ec60404_430_1_995 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_430_1_57) :=
  ec60404_430_1_133 ec60404_430_1_792 ec60404_430_1_421

@[reducible] noncomputable def ec60404_430_1_996 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_974

@[reducible] noncomputable def ec60404_430_1_997 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_430_1_57) :=
  ec60404_430_1_133 ec60404_430_1_98 ec60404_430_1_870

@[reducible] noncomputable def ec60404_430_1_998 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_967

@[reducible] noncomputable def ec60404_430_1_999 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_430_1_16 ec60404_430_1_925 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_430_1_1000 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_965

@[reducible] noncomputable def ec60404_430_1_1001 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_973

@[reducible] noncomputable def ec60404_430_1_1002 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_966

@[reducible] noncomputable def ec60404_430_1_1007 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  ec60404_430_1_158 ec60404_430_1_749 ec60404_430_1_493

@[reducible] noncomputable def ec60404_430_1_1013 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_40) :=
  ec60404_430_1_154 ec60404_430_1_792 ec60404_430_1_542

@[reducible] noncomputable def ec60404_430_1_1014 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_430_1_91) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec60404_430_1_91 ec60404_430_1_792 ec60404_430_1_473

@[reducible] noncomputable def ec60404_430_1_1015 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_12 ec60404_430_1_792 ec60404_430_1_565

@[reducible] noncomputable def ec60404_430_1_1016 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_985

@[reducible] noncomputable def ec60404_430_1_1017 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1000

@[reducible] noncomputable def ec60404_430_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1002

@[reducible] noncomputable def ec60404_430_1_1020 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec60404_430_1_1006

@[reducible] noncomputable def ec60404_430_1_1021 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_998

@[reducible] noncomputable def ec60404_430_1_1023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_996

@[reducible] noncomputable def ec60404_430_1_1024 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_430_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec60404_430_1_74 ec60404_430_1_792 ec60404_430_1_559

@[reducible] noncomputable def ec60404_430_1_1026 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_984

@[reducible] noncomputable def ec60404_430_1_1028 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1001

@[reducible] noncomputable def ec60404_430_1_1029 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_430_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec60404_430_1_20 ec60404_430_1_792 ec60404_430_1_551

@[reducible] noncomputable def ec60404_430_1_1049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1017

@[reducible] noncomputable def ec60404_430_1_1053 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_1021

@[reducible] noncomputable def ec60404_430_1_1055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1028

@[reducible] noncomputable def ec60404_430_1_1056 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1023

@[reducible] noncomputable def ec60404_430_1_1058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1026

@[reducible] noncomputable def ec60404_430_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1019

@[reducible] noncomputable def ec60404_430_1_1064 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1016

@[reducible] noncomputable def ec60404_430_1_1092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1049

@[reducible] noncomputable def ec60404_430_1_1093 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1056

@[reducible] noncomputable def ec60404_430_1_1096 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1058

@[reducible] noncomputable def ec60404_430_1_1097 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1064

@[reducible] noncomputable def ec60404_430_1_1106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1055

@[reducible] noncomputable def ec60404_430_1_1110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1062

@[reducible] noncomputable def ec60404_430_1_1119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_430_1_136) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) ec60404_430_1_136 ec60404_430_1_668 ec60404_430_1_779

@[reducible] noncomputable def ec60404_430_1_1132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 373293136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 373293136) ec60404_430_1_146) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 373293136) ec60404_430_1_146 ec60404_430_1_683 ec60404_430_1_774

@[reducible] noncomputable def ec60404_430_1_1137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1110

@[reducible] noncomputable def ec60404_430_1_1138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1093

@[reducible] noncomputable def ec60404_430_1_1141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1106

@[reducible] noncomputable def ec60404_430_1_1144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1096

@[reducible] noncomputable def ec60404_430_1_1145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1092

@[reducible] noncomputable def ec60404_430_1_1147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1097

@[reducible] noncomputable def ec60404_430_1_1157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_430_1_219) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_430_1_219 ec60404_430_1_93 ec60404_430_1_930

@[reducible] noncomputable def ec60404_430_1_1165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1138

@[reducible] noncomputable def ec60404_430_1_1170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1141

@[reducible] noncomputable def ec60404_430_1_1172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1145

@[reducible] noncomputable def ec60404_430_1_1176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1147

@[reducible] noncomputable def ec60404_430_1_1180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1144

@[reducible] noncomputable def ec60404_430_1_1181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1137

@[reducible] noncomputable def ec60404_430_1_1184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  ec60404_430_1_141 ec60404_430_1_925 ec60404_430_1_534

@[reducible] noncomputable def ec60404_430_1_1186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1176

@[reducible] noncomputable def ec60404_430_1_1188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1172

@[reducible] noncomputable def ec60404_430_1_1190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1170

@[reducible] noncomputable def ec60404_430_1_1192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1165

@[reducible] noncomputable def ec60404_430_1_1196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1181

@[reducible] noncomputable def ec60404_430_1_1197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1180

@[reducible] noncomputable def ec60404_430_1_1198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_123) :=
  ec60404_430_1_212 ec60404_430_1_100 ec60404_430_1_1013

@[reducible] noncomputable def ec60404_430_1_1199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_430_1_148) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec60404_430_1_148 ec60404_430_1_792 ec60404_430_1_783

@[reducible] noncomputable def ec60404_430_1_1200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_430_1_123) :=
  ec60404_430_1_212 ec60404_430_1_792 ec60404_430_1_777

@[reducible] noncomputable def ec60404_430_1_1202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1188

@[reducible] noncomputable def ec60404_430_1_1203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1197

@[reducible] noncomputable def ec60404_430_1_1211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1190

@[reducible] noncomputable def ec60404_430_1_1213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1186

@[reducible] noncomputable def ec60404_430_1_1221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1211

@[reducible] noncomputable def ec60404_430_1_1230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1203

@[reducible] noncomputable def ec60404_430_1_1232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec60404_430_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec60404_430_1_61 ec60404_430_1_1006 ec60404_430_1_469

@[reducible] noncomputable def ec60404_430_1_1233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1213

@[reducible] noncomputable def ec60404_430_1_1236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1202

@[reducible] noncomputable def ec60404_430_1_1246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_121) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_121 ec60404_430_1_792 ec60404_430_1_836

@[reducible] noncomputable def ec60404_430_1_1248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 723530640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) ec60404_430_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 723530640) ec60404_430_1_114 ec60404_430_1_792 ec60404_430_1_834

@[reducible] noncomputable def ec60404_430_1_1249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_430_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_430_1_110 ec60404_430_1_792 ec60404_430_1_839

@[reducible] noncomputable def ec60404_430_1_1259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1236

@[reducible] noncomputable def ec60404_430_1_1269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1230

@[reducible] noncomputable def ec60404_430_1_1270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1221

@[reducible] noncomputable def ec60404_430_1_1274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1233

@[reducible] noncomputable def ec60404_430_1_1284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1259

@[reducible] noncomputable def ec60404_430_1_1286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1274

@[reducible] noncomputable def ec60404_430_1_1295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1269

@[reducible] noncomputable def ec60404_430_1_1299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1270

@[reducible] noncomputable def ec60404_430_1_1309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1295

@[reducible] noncomputable def ec60404_430_1_1319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1286

@[reducible] noncomputable def ec60404_430_1_1322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1284

@[reducible] noncomputable def ec60404_430_1_1331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1299

@[reducible] noncomputable def ec60404_430_1_1348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1331

@[reducible] noncomputable def ec60404_430_1_1351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1322

@[reducible] noncomputable def ec60404_430_1_1352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1309

@[reducible] noncomputable def ec60404_430_1_1370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1348

@[reducible] noncomputable def ec60404_430_1_1375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1352

@[reducible] noncomputable def ec60404_430_1_1379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1370

@[reducible] noncomputable def ec60404_430_1_1382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_430_1_130) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_430_1_130 ec60404_430_1_791 ec60404_430_1_994

@[reducible] noncomputable def ec60404_430_1_1384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1375

@[reducible] noncomputable def ec60404_430_1_1404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1379

@[reducible] noncomputable def ec60404_430_1_1414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1384

@[reducible] noncomputable def ec60404_430_1_1428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1414

@[reducible] noncomputable def ec60404_430_1_1434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1404

@[reducible] noncomputable def ec60404_430_1_1454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1434

@[reducible] noncomputable def ec60404_430_1_1456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1428

@[reducible] noncomputable def ec60404_430_1_1471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1454

@[reducible] noncomputable def ec60404_430_1_1473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1456

@[reducible] noncomputable def ec60404_430_1_1478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  ec60404_430_1_141 ec60404_430_1_962 ec60404_430_1_999

@[reducible] noncomputable def ec60404_430_1_1482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1471

@[reducible] noncomputable def ec60404_430_1_1498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1473

@[reducible] noncomputable def ec60404_430_1_1507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1498

@[reducible] noncomputable def ec60404_430_1_1512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1482

@[reducible] noncomputable def ec60404_430_1_1519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1507

@[reducible] noncomputable def ec60404_430_1_1524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1512

@[reducible] noncomputable def ec60404_430_1_1539 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1519

@[reducible] noncomputable def ec60404_430_1_1540 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1524

@[reducible] noncomputable def ec60404_430_1_1556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1539

@[reducible] noncomputable def ec60404_430_1_1559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1540

@[reducible] noncomputable def ec60404_430_1_1565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1556

@[reducible] noncomputable def ec60404_430_1_1566 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1559

@[reducible] noncomputable def ec60404_430_1_1576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1565

@[reducible] noncomputable def ec60404_430_1_1578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1566

@[reducible] noncomputable def ec60404_430_1_1587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1578

@[reducible] noncomputable def ec60404_430_1_1594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1576

@[reducible] noncomputable def ec60404_430_1_1599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1594

@[reducible] noncomputable def ec60404_430_1_1602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1587

@[reducible] noncomputable def ec60404_430_1_1610 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1602

@[reducible] noncomputable def ec60404_430_1_1616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1599

@[reducible] noncomputable def ec60404_430_1_1621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1616

@[reducible] noncomputable def ec60404_430_1_1624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1610

@[reducible] noncomputable def ec60404_430_1_1633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1624

@[reducible] noncomputable def ec60404_430_1_1649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1633

@[reducible] noncomputable def ec60404_430_1_1670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1649

@[reducible] noncomputable def ec60404_430_1_1678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1670

@[reducible] noncomputable def ec60404_430_1_2771 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_66 z)

@[reducible] noncomputable def ec60404_430_1_2774 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_66 z)

@[reducible] noncomputable def ec60404_430_1_2797 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2763 z)

@[reducible] noncomputable def ec60404_430_1_2801 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2762 z)

@[reducible] noncomputable def ec60404_430_1_2803 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2773 z)

@[reducible] noncomputable def ec60404_430_1_2804 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2766 z)

@[reducible] noncomputable def ec60404_430_1_2807 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2771 z)

@[reducible] noncomputable def ec60404_430_1_2808 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2770 z)

@[reducible] noncomputable def ec60404_430_1_2809 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2774 z)

@[reducible] noncomputable def ec60404_430_1_2813 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2776 z)

@[reducible] noncomputable def ec60404_430_1_2814 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2773 z)

@[reducible] noncomputable def ec60404_430_1_2818 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2770 z)

@[reducible] noncomputable def ec60404_430_1_2821 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2776 z)

@[reducible] noncomputable def ec60404_430_1_2829 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2784 z)

@[reducible] noncomputable def ec60404_430_1_2831 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2784 z)

@[reducible] noncomputable def ec60404_430_1_2842 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2796 z)

@[reducible] noncomputable def ec60404_430_1_2843 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2820 z)

@[reducible] noncomputable def ec60404_430_1_2845 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_222) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_222 (ec60404_430_1_2771 z) ec60404_430_1_1246

@[reducible] noncomputable def ec60404_430_1_2848 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2796 z)

@[reducible] noncomputable def ec60404_430_1_2851 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2809 z)

@[reducible] noncomputable def ec60404_430_1_2852 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2807 z)

@[reducible] noncomputable def ec60404_430_1_2854 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2798 z)

@[reducible] noncomputable def ec60404_430_1_2862 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2833 z)

@[reducible] noncomputable def ec60404_430_1_2863 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_430_1_1099 (ec60404_430_1_2848 z)

@[reducible] noncomputable def ec60404_430_1_2866 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_430_1_1099 (ec60404_430_1_2842 z)

@[reducible] noncomputable def ec60404_430_1_2867 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2833 z)

@[reducible] noncomputable def ec60404_430_1_2868 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_430_1_2828 z)

@[reducible] noncomputable def ec60404_430_1_2869 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2828 z)

@[reducible] noncomputable def ec60404_430_1_2883 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_3 (ec60404_430_1_2831 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec60404_430_1_2886 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ ec60404_430_1_213 (ec60404_430_1_2869 z)

@[reducible] noncomputable def ec60404_430_1_2890 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_430_1_740 (ec60404_430_1_2868 z)

@[reducible] noncomputable def ec60404_430_1_2892 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2846 z)

@[reducible] noncomputable def ec60404_430_1_2893 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2848 z)

@[reducible] noncomputable def ec60404_430_1_2895 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2842 z)

@[reducible] noncomputable def ec60404_430_1_2896 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2846 z)

@[reducible] noncomputable def ec60404_430_1_2900 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335544484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335544484) ec60404_430_1_87) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335544484) ec60404_430_1_87 (ec60404_430_1_2814 z) ec60404_430_1_517

@[reducible] noncomputable def ec60404_430_1_2902 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_46 (ec60404_430_1_2831 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_430_1_2904 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316644) ec60404_430_1_81) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503316644) ec60404_430_1_81 (ec60404_430_1_2814 z) ec60404_430_1_467

@[reducible] noncomputable def ec60404_430_1_2907 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2863 z)

@[reducible] noncomputable def ec60404_430_1_2908 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_46 (ec60404_430_1_2848 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_430_1_2914 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2866 z)

@[reducible] noncomputable def ec60404_430_1_2915 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164) (nat_lit 1) (ec60404_430_1_2803 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164))

@[reducible] noncomputable def ec60404_430_1_2916 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2869 z)

@[reducible] noncomputable def ec60404_430_1_2917 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_46 (ec60404_430_1_2842 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_430_1_2918 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2865 z)

@[reducible] noncomputable def ec60404_430_1_2922 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  fun (z : Nat) ↦ ec60404_430_1_158 (ec60404_430_1_2869 z) ec60404_430_1_368

@[reducible] noncomputable def ec60404_430_1_2930 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 723530640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) ec60404_430_1_223) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 723530640) ec60404_430_1_223 (ec60404_430_1_2852 z) ec60404_430_1_1248

@[reducible] noncomputable def ec60404_430_1_2931 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_46 (ec60404_430_1_2863 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_430_1_2933 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503316488) (nat_lit 1) (ec60404_430_1_2829 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503316488))

@[reducible] noncomputable def ec60404_430_1_2935 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72351784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72351784) ec60404_430_1_118) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72351784) ec60404_430_1_118 (ec60404_430_1_2852 z) ec60404_430_1_942

@[reducible] noncomputable def ec60404_430_1_2936 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  fun (z : Nat) ↦ ec60404_430_1_141 (ec60404_430_1_2890 z) ec60404_430_1_772

@[reducible] noncomputable def ec60404_430_1_2937 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_430_1_242) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_430_1_242 (ec60404_430_1_2852 z) ec60404_430_1_1249

@[reducible] noncomputable def ec60404_430_1_2942 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2888 z)

@[reducible] noncomputable def ec60404_430_1_2944 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2921 z)

@[reducible] noncomputable def ec60404_430_1_2946 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_430_1_2921 z)

@[reducible] noncomputable def ec60404_430_1_2951 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec60404_430_1_2846 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_430_1_2963 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_21 (ec60404_430_1_2918 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec60404_430_1_2966 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ ec60404_430_1_213 (ec60404_430_1_2944 z)

@[reducible] noncomputable def ec60404_430_1_2970 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_3 (ec60404_430_1_2942 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec60404_430_1_2979 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2944 z)

@[reducible] noncomputable def ec60404_430_1_2984 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_430_1_46 (ec60404_430_1_2942 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_430_1_2990 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_128) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_128 (ec60404_430_1_2907 z) ec60404_430_1_1015

@[reducible] noncomputable def ec60404_430_1_2997 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) ec60404_430_1_54) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503316488) ec60404_430_1_54 ec60404_430_1_182 (ec60404_430_1_2933 z)

@[reducible] noncomputable def ec60404_430_1_3003 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_75) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_75 (ec60404_430_1_2942 z) ec60404_430_1_563

@[reducible] noncomputable def ec60404_430_1_3012 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_430_1_56) :=
  fun (z : Nat) ↦ ec60404_430_1_120 (ec60404_430_1_2808 z) (ec60404_430_1_2883 z)

@[reducible] noncomputable def ec60404_430_1_3014 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335544484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335544484) ec60404_430_1_105) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335544484) ec60404_430_1_105 (ec60404_430_1_2774 z) (ec60404_430_1_2900 z)

@[reducible] noncomputable def ec60404_430_1_3015 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_2981 z)

@[reducible] noncomputable def ec60404_430_1_3016 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) (nat_lit 1) (ec60404_430_1_2942 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8279279600162254836963643761093509080))

@[reducible] noncomputable def ec60404_430_1_3017 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2981 z)

@[reducible] noncomputable def ec60404_430_1_3018 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316644) ec60404_430_1_115) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503316644) ec60404_430_1_115 (ec60404_430_1_2774 z) (ec60404_430_1_2904 z)

@[reducible] noncomputable def ec60404_430_1_3019 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  fun (z : Nat) ↦ ec60404_430_1_158 ec60404_430_1_104 (ec60404_430_1_2984 z)

@[reducible] noncomputable def ec60404_430_1_3026 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) ec60404_430_1_78) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164) ec60404_430_1_78 (ec60404_430_1_2771 z) (ec60404_430_1_2915 z)

@[reducible] noncomputable def ec60404_430_1_3028 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) ec60404_430_1_162) :=
  fun (z : Nat) ↦ ec60404_430_1_220 ec60404_430_1_1020 (ec60404_430_1_2997 z)

@[reducible] noncomputable def ec60404_430_1_3033 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_430_1_56) :=
  fun (z : Nat) ↦ ec60404_430_1_120 (ec60404_430_1_2843 z) (ec60404_430_1_2883 z)

@[reducible] noncomputable def ec60404_430_1_3037 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_430_1_2966 z (ec60404_430_1_2791 z)

@[reducible] noncomputable def ec60404_430_1_3044 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  fun (z : Nat) ↦ ec60404_430_1_158 (ec60404_430_1_2862 z) (ec60404_430_1_2902 z)

@[reducible] noncomputable def ec60404_430_1_3047 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_134) :=
  fun (z : Nat) ↦ ec60404_430_1_234 (ec60404_430_1_2843 z) (ec60404_430_1_2922 z)

@[reducible] noncomputable def ec60404_430_1_3058 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  fun (z : Nat) ↦ ec60404_430_1_158 (ec60404_430_1_2848 z) (ec60404_430_1_2931 z)

@[reducible] noncomputable def ec60404_430_1_3074 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_430_1_3037 z)

@[reducible] noncomputable def ec60404_430_1_3075 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_89) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_89 ec60404_430_1_182 (ec60404_430_1_3016 z)

@[reducible] noncomputable def ec60404_430_1_3078 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  fun (z : Nat) ↦ ec60404_430_1_158 (ec60404_430_1_2866 z) (ec60404_430_1_2917 z)

@[reducible] noncomputable def ec60404_430_1_3079 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_23) :=
  fun (z : Nat) ↦ ec60404_430_1_158 (ec60404_430_1_2863 z) (ec60404_430_1_2908 z)

@[reducible] noncomputable def ec60404_430_1_3093 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3051 z)

@[reducible] noncomputable def ec60404_430_1_3097 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3051 z)

@[reducible] noncomputable def ec60404_430_1_3108 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503316488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316488) ec60404_430_1_162) :=
  fun (z : Nat) ↦ ec60404_430_1_220 (ec60404_430_1_2818 z) (ec60404_430_1_2997 z)

@[reducible] noncomputable def ec60404_430_1_3119 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_430_1_48) :=
  fun (z : Nat) ↦ ec60404_430_1_113 (ec60404_430_1_2862 z) (ec60404_430_1_2963 z)

@[reducible] noncomputable def ec60404_430_1_3121 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_214) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_214 (ec60404_430_1_2813 z) (ec60404_430_1_2990 z)

@[reducible] noncomputable def ec60404_430_1_3124 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_53) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_53 (ec60404_430_1_3093 z) ec60404_430_1_533

@[reducible] noncomputable def ec60404_430_1_3132 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_430_1_56) :=
  fun (z : Nat) ↦ ec60404_430_1_120 (ec60404_430_1_2918 z) (ec60404_430_1_2970 z)

@[reducible] noncomputable def ec60404_430_1_3144 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_143) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_143 (ec60404_430_1_2918 z) (ec60404_430_1_3003 z)

@[reducible] noncomputable def ec60404_430_1_3145 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_430_1_134) :=
  fun (z : Nat) ↦ ec60404_430_1_234 (ec60404_430_1_2944 z) (ec60404_430_1_3019 z)

@[reducible] noncomputable def ec60404_430_1_3153 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_440) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_440 (ec60404_430_1_2807 z) (ec60404_430_1_3121 z)

@[reducible] noncomputable def ec60404_430_1_3157 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_208) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_208 ec60404_430_1_792 (ec60404_430_1_3144 z)

@[reducible] noncomputable def ec60404_430_1_3159 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_157) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_157 (ec60404_430_1_2918 z) (ec60404_430_1_3075 z)

@[reducible] noncomputable def ec60404_430_1_3160 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_430_1_2946 z) (ec60404_430_1_3074 z)

@[reducible] noncomputable def ec60404_430_1_3161 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_430_1_739 (ec60404_430_1_3160 z)

@[reducible] noncomputable def ec60404_430_1_3166 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_441) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_441 ec60404_430_1_104 (ec60404_430_1_3157 z)

@[reducible] noncomputable def ec60404_430_1_3167 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_430_1_59) :=
  fun (z : Nat) ↦ ec60404_430_1_141 (ec60404_430_1_3161 z) ec60404_430_1_782

@[reducible] noncomputable def ec60404_430_1_3176 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_283) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_283 ec60404_430_1_792 (ec60404_430_1_3159 z)

@[reducible] noncomputable def ec60404_430_1_3183 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_445) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_445 ec60404_430_1_104 (ec60404_430_1_3176 z)

@[reducible] noncomputable def ec60404_430_1_3185 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_549) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_549 (ec60404_430_1_2893 z) (ec60404_430_1_3153 z)

@[reducible] noncomputable def ec60404_430_1_3186 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_596) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_596 ec60404_430_1_100 (ec60404_430_1_3185 z)

@[reducible] noncomputable def ec60404_430_1_3187 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_466) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_466 (ec60404_430_1_2907 z) (ec60404_430_1_3166 z)

@[reducible] noncomputable def ec60404_430_1_3189 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_669) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_669 ec60404_430_1_101 (ec60404_430_1_3186 z)

@[reducible] noncomputable def ec60404_430_1_3190 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_556) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_556 (ec60404_430_1_2848 z) (ec60404_430_1_3183 z)

@[reducible] noncomputable def ec60404_430_1_3196 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_660) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_660 ec60404_430_1_668 (ec60404_430_1_3190 z)

@[reducible] noncomputable def ec60404_430_1_3202 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_613) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_613 (ec60404_430_1_2848 z) (ec60404_430_1_3187 z)

@[reducible] noncomputable def ec60404_430_1_3205 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_671) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_671 (ec60404_430_1_2771 z) (ec60404_430_1_3196 z)

@[reducible] noncomputable def ec60404_430_1_3208 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_676) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_676 (ec60404_430_1_2771 z) (ec60404_430_1_3202 z)

@[reducible] noncomputable def ec60404_430_1_3211 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_733) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_733 (ec60404_430_1_2807 z) (ec60404_430_1_3205 z)

@[reducible] noncomputable def ec60404_430_1_3217 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_711) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_711 (ec60404_430_1_2807 z) (ec60404_430_1_3208 z)

@[reducible] noncomputable def ec60404_430_1_3223 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_754) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_754 (ec60404_430_1_2862 z) (ec60404_430_1_3217 z)

@[reducible] noncomputable def ec60404_430_1_3233 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_798) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_798 (ec60404_430_1_2893 z) (ec60404_430_1_3223 z)

@[reducible] noncomputable def ec60404_430_1_3234 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_823) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_823 ec60404_430_1_100 (ec60404_430_1_3233 z)

@[reducible] noncomputable def ec60404_430_1_3238 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_845) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_845 ec60404_430_1_101 (ec60404_430_1_3234 z)

@[reducible] noncomputable def ec60404_430_1_3242 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_892) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_892 ec60404_430_1_93 (ec60404_430_1_3238 z)

@[reducible] noncomputable def ec60404_430_1_3245 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_921) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_921 (ec60404_430_1_2831 z) (ec60404_430_1_3242 z)

@[reducible] noncomputable def ec60404_430_1_3246 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_934) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_934 ec60404_430_1_98 (ec60404_430_1_3245 z)

@[reducible] noncomputable def ec60404_430_1_3249 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_967) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_967 (ec60404_430_1_2808 z) (ec60404_430_1_3246 z)

@[reducible] noncomputable def ec60404_430_1_3253 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_998) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_998 (ec60404_430_1_2944 z) (ec60404_430_1_3249 z)

@[reducible] noncomputable def ec60404_430_1_3254 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_1021) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_1021 (ec60404_430_1_2803 z) (ec60404_430_1_3253 z)

@[reducible] noncomputable def ec60404_430_1_3256 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2971056094284912660724285184000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_1053) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2971056094284912660724285184000) ec60404_430_1_1053 (ec60404_430_1_2863 z) (ec60404_430_1_3254 z)

@[reducible] noncomputable def ec60404_430_1_3392 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_66 m)

@[reducible] noncomputable def ec60404_430_1_3396 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_430_1_3383 m ec60404_430_1_454

@[reducible] noncomputable def ec60404_430_1_3416 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3387 m)

@[reducible] noncomputable def ec60404_430_1_3425 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3396 m)

@[reducible] noncomputable def ec60404_430_1_3438 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3392 m)

@[reducible] noncomputable def ec60404_430_1_3440 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2886 z (ec60404_430_1_3410 m)

@[reducible] noncomputable def ec60404_430_1_3449 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3410 m)

@[reducible] noncomputable def ec60404_430_1_3462 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2966 z (ec60404_430_1_3410 m)

@[reducible] noncomputable def ec60404_430_1_3464 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3410 m)

@[reducible] noncomputable def ec60404_430_1_3472 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2966 z (ec60404_430_1_3430 m)

@[reducible] noncomputable def ec60404_430_1_3474 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3438 m)

@[reducible] noncomputable def ec60404_430_1_3477 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2966 z (ec60404_430_1_3433 m)

@[reducible] noncomputable def ec60404_430_1_3480 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3437 m)

@[reducible] noncomputable def ec60404_430_1_3481 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3430 m)

@[reducible] noncomputable def ec60404_430_1_3489 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2886 z (ec60404_430_1_3430 m)

@[reducible] noncomputable def ec60404_430_1_3494 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3430 m)

@[reducible] noncomputable def ec60404_430_1_3502 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3437 m)

@[reducible] noncomputable def ec60404_430_1_3507 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3446 z m)

@[reducible] noncomputable def ec60404_430_1_3512 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3440 z m)

@[reducible] noncomputable def ec60404_430_1_3513 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3454 z m)

@[reducible] noncomputable def ec60404_430_1_3514 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3447 z m)

@[reducible] noncomputable def ec60404_430_1_3515 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3441 z m)

@[reducible] noncomputable def ec60404_430_1_3517 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2966 z (ec60404_430_1_3455 m)

@[reducible] noncomputable def ec60404_430_1_3519 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3462 z m)

@[reducible] noncomputable def ec60404_430_1_3526 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3450 z m)

@[reducible] noncomputable def ec60404_430_1_3529 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2886 z (ec60404_430_1_3455 m)

@[reducible] noncomputable def ec60404_430_1_3532 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3451 z m)

@[reducible] noncomputable def ec60404_430_1_3534 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3450 z m)

@[reducible] noncomputable def ec60404_430_1_3536 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3485 z m)

@[reducible] noncomputable def ec60404_430_1_3545 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3478 z m)

@[reducible] noncomputable def ec60404_430_1_3546 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3470 z m)

@[reducible] noncomputable def ec60404_430_1_3555 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3473 z m)

@[reducible] noncomputable def ec60404_430_1_3557 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3476 z m)

@[reducible] noncomputable def ec60404_430_1_3558 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3489 z m)

@[reducible] noncomputable def ec60404_430_1_3559 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3499 z m)

@[reducible] noncomputable def ec60404_430_1_3561 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3472 z m)

@[reducible] noncomputable def ec60404_430_1_3565 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3509 z m)

@[reducible] noncomputable def ec60404_430_1_3566 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3533 z m)

@[reducible] noncomputable def ec60404_430_1_3571 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_3459 m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2795 z))

@[reducible] noncomputable def ec60404_430_1_3576 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3506 z m)

@[reducible] noncomputable def ec60404_430_1_3577 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3523 z m)

@[reducible] noncomputable def ec60404_430_1_3579 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3511 z m)

@[reducible] noncomputable def ec60404_430_1_3581 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_42) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_42 (ec60404_430_1_3481 m) ec60404_430_1_567

@[reducible] noncomputable def ec60404_430_1_3582 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_430_1_3537 z m)

@[reducible] noncomputable def ec60404_430_1_3584 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3540 z m)

@[reducible] noncomputable def ec60404_430_1_3593 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (nat_lit 1)) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (nat_lit 1) (ec60404_430_1_3481 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15692993790894962209827932092039277696054378205247018578798400))

@[reducible] noncomputable def ec60404_430_1_3594 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) (nat_lit 1)) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) (nat_lit 1) (ec60404_430_1_3481 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925835019891600))

@[reducible] noncomputable def ec60404_430_1_3595 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_738) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_738 (ec60404_430_1_3481 m) (ec60404_430_1_3189 z)

@[reducible] noncomputable def ec60404_430_1_3597 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_106) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_106 (ec60404_430_1_3502 m) (ec60404_430_1_3124 z)

@[reducible] noncomputable def ec60404_430_1_3600 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_751) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_751 (ec60404_430_1_3519 z m) (ec60404_430_1_3211 z)

@[reducible] noncomputable def ec60404_430_1_3601 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_422) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_422 (ec60404_430_1_3519 z m) (ec60404_430_1_2845 z)

@[reducible] noncomputable def ec60404_430_1_3602 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_3538 z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_2899 z))

@[reducible] noncomputable def ec60404_430_1_3603 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3583 z m)

@[reducible] noncomputable def ec60404_430_1_3607 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_26) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_26 ec60404_430_1_182 (ec60404_430_1_3594 m)

@[reducible] noncomputable def ec60404_430_1_3608 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_79) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_79 ec60404_430_1_182 (ec60404_430_1_3593 m)

@[reducible] noncomputable def ec60404_430_1_3610 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_239) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_239 ec60404_430_1_749 (ec60404_430_1_3597 z m)

@[reducible] noncomputable def ec60404_430_1_3612 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_800) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_800 (ec60404_430_1_2862 z) (ec60404_430_1_3600 z m)

@[reducible] noncomputable def ec60404_430_1_3613 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3611 z m)

@[reducible] noncomputable def ec60404_430_1_3614 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_541) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_541 (ec60404_430_1_2807 z) (ec60404_430_1_3601 z m)

@[reducible] noncomputable def ec60404_430_1_3618 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3615 z m)

@[reducible] noncomputable def ec60404_430_1_3620 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_161) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_161 ec60404_430_1_295 (ec60404_430_1_3608 m)

@[reducible] noncomputable def ec60404_430_1_3621 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_414) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_414 ec60404_430_1_787 (ec60404_430_1_3610 z m)

@[reducible] noncomputable def ec60404_430_1_3622 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_149) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_149 (ec60404_430_1_2831 z) (ec60404_430_1_3607 m)

@[reducible] noncomputable def ec60404_430_1_3623 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_815) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_815 ec60404_430_1_100 (ec60404_430_1_3612 z m)

@[reducible] noncomputable def ec60404_430_1_3624 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_629) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_629 (ec60404_430_1_3161 z) (ec60404_430_1_3614 z m)

@[reducible] noncomputable def ec60404_430_1_3626 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_111) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_111 (ec60404_430_1_3558 z m) (ec60404_430_1_3581 m)

@[reducible] noncomputable def ec60404_430_1_3627 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_502) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_502 ec60404_430_1_925 (ec60404_430_1_3621 z m)

@[reducible] noncomputable def ec60404_430_1_3628 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_762) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_762 (ec60404_430_1_3559 z m) (ec60404_430_1_3595 z m)

@[reducible] noncomputable def ec60404_430_1_3629 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_245) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_245 (ec60404_430_1_2803 z) (ec60404_430_1_3620 m)

@[reducible] noncomputable def ec60404_430_1_3631 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_269) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_269 (ec60404_430_1_2803 z) (ec60404_430_1_3622 z m)

@[reducible] noncomputable def ec60404_430_1_3637 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_436) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_436 ec60404_430_1_792 (ec60404_430_1_3629 z m)

@[reducible] noncomputable def ec60404_430_1_3638 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_643) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_643 (ec60404_430_1_2774 z) (ec60404_430_1_3627 z m)

@[reducible] noncomputable def ec60404_430_1_3639 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_258) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_258 (ec60404_430_1_2831 z) (ec60404_430_1_3626 z m)

@[reducible] noncomputable def ec60404_430_1_3640 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_670) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_670 (ec60404_430_1_3392 m) (ec60404_430_1_3624 z m)

@[reducible] noncomputable def ec60404_430_1_3641 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_430_1_3636 z m)

@[reducible] noncomputable def ec60404_430_1_3645 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_428) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_428 (ec60404_430_1_2803 z) (ec60404_430_1_3639 z m)

@[reducible] noncomputable def ec60404_430_1_3646 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_561) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_561 (ec60404_430_1_3017 z) (ec60404_430_1_3637 z m)

@[reducible] noncomputable def ec60404_430_1_3647 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_848) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_848 (ec60404_430_1_3561 z m) (ec60404_430_1_3623 z m)

@[reducible] noncomputable def ec60404_430_1_3649 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_794) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_794 (ec60404_430_1_3514 z m) (ec60404_430_1_3628 z m)

@[reducible] noncomputable def ec60404_430_1_3650 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_391) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_391 (ec60404_430_1_3534 z m) (ec60404_430_1_3631 z m)

@[reducible] noncomputable def ec60404_430_1_3651 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_531) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_531 ec60404_430_1_792 (ec60404_430_1_3645 z m)

@[reducible] noncomputable def ec60404_430_1_3652 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_728) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_728 (ec60404_430_1_3438 m) (ec60404_430_1_3640 z m)

@[reducible] noncomputable def ec60404_430_1_3653 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_632) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_632 (ec60404_430_1_2863 z) (ec60404_430_1_3646 z m)

@[reducible] noncomputable def ec60404_430_1_3654 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_894) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_894 (ec60404_430_1_2831 z) (ec60404_430_1_3647 z m)

@[reducible] noncomputable def ec60404_430_1_3655 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_474) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_474 ec60404_430_1_792 (ec60404_430_1_3650 z m)

@[reducible] noncomputable def ec60404_430_1_3656 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_812) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_812 (ec60404_430_1_3097 z) (ec60404_430_1_3649 z m)

@[reducible] noncomputable def ec60404_430_1_3657 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_694) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_694 (ec60404_430_1_3577 z m) (ec60404_430_1_3638 z m)

@[reducible] noncomputable def ec60404_430_1_3658 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_602) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_602 (ec60404_430_1_2869 z) (ec60404_430_1_3651 z m)

@[reducible] noncomputable def ec60404_430_1_3659 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_698) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_698 (ec60404_430_1_2771 z) (ec60404_430_1_3653 z m)

@[reducible] noncomputable def ec60404_430_1_3660 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_915) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_915 (ec60404_430_1_2808 z) (ec60404_430_1_3654 z m)

@[reducible] noncomputable def ec60404_430_1_3661 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_647) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_647 (ec60404_430_1_3017 z) (ec60404_430_1_3655 z m)

@[reducible] noncomputable def ec60404_430_1_3662 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_673) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_673 (ec60404_430_1_2863 z) (ec60404_430_1_3658 z m)

@[reducible] noncomputable def ec60404_430_1_3663 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_717) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_717 (ec60404_430_1_2809 z) (ec60404_430_1_3657 z m)

@[reducible] noncomputable def ec60404_430_1_3667 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_706) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_706 (ec60404_430_1_2848 z) (ec60404_430_1_3659 z m)

@[reducible] noncomputable def ec60404_430_1_3669 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_760) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_760 (ec60404_430_1_3474 m) (ec60404_430_1_3652 z m)

@[reducible] noncomputable def ec60404_430_1_3670 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_941) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_941 (ec60404_430_1_2803 z) (ec60404_430_1_3660 z m)

@[reducible] noncomputable def ec60404_430_1_3672 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_697) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_697 (ec60404_430_1_2863 z) (ec60404_430_1_3661 z m)

@[reducible] noncomputable def ec60404_430_1_3673 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_765) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_765 (ec60404_430_1_2914 z) (ec60404_430_1_3663 z m)

@[reducible] noncomputable def ec60404_430_1_3674 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_721) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_721 (ec60404_430_1_2916 z) (ec60404_430_1_3662 z m)

@[reducible] noncomputable def ec60404_430_1_3675 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_861) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_861 (ec60404_430_1_3534 z m) (ec60404_430_1_3656 z m)

@[reducible] noncomputable def ec60404_430_1_3676 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_757) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_757 (ec60404_430_1_2807 z) (ec60404_430_1_3667 z m)

@[reducible] noncomputable def ec60404_430_1_3677 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_714) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_714 (ec60404_430_1_2771 z) (ec60404_430_1_3672 z m)

@[reducible] noncomputable def ec60404_430_1_3678 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_786) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_786 (ec60404_430_1_2851 z) (ec60404_430_1_3673 z m)

@[reducible] noncomputable def ec60404_430_1_3679 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_756) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_756 (ec60404_430_1_2848 z) (ec60404_430_1_3674 z m)

@[reducible] noncomputable def ec60404_430_1_3680 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_790) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_790 (ec60404_430_1_3416 m) (ec60404_430_1_3676 z m)

@[reducible] noncomputable def ec60404_430_1_3681 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_965) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_965 (ec60404_430_1_3534 z m) (ec60404_430_1_3670 z m)

@[reducible] noncomputable def ec60404_430_1_3682 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_759) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_759 (ec60404_430_1_2848 z) (ec60404_430_1_3677 z m)

@[reducible] noncomputable def ec60404_430_1_3683 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_805) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_805 (ec60404_430_1_2895 z) (ec60404_430_1_3678 z m)

@[reducible] noncomputable def ec60404_430_1_3684 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_784) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_784 (ec60404_430_1_3555 z m) (ec60404_430_1_3669 z m)

@[reducible] noncomputable def ec60404_430_1_3685 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_789) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_789 (ec60404_430_1_2771 z) (ec60404_430_1_3679 z m)

@[reducible] noncomputable def ec60404_430_1_3687 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1000) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1000 (ec60404_430_1_2896 z) (ec60404_430_1_3681 z m)

@[reducible] noncomputable def ec60404_430_1_3688 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_875) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_875 (ec60404_430_1_3546 z m) (ec60404_430_1_3675 z m)

@[reducible] noncomputable def ec60404_430_1_3689 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_865) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_865 ec60404_430_1_94 (ec60404_430_1_3683 z m)

@[reducible] noncomputable def ec60404_430_1_3690 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_796) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_796 (ec60404_430_1_2807 z) (ec60404_430_1_3682 z m)

@[reducible] noncomputable def ec60404_430_1_3691 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_827) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_827 (ec60404_430_1_2807 z) (ec60404_430_1_3685 z m)

@[reducible] noncomputable def ec60404_430_1_3692 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_830) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_830 (ec60404_430_1_3396 m) (ec60404_430_1_3680 z m)

@[reducible] noncomputable def ec60404_430_1_3693 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_888) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_888 ec60404_430_1_97 (ec60404_430_1_3689 z m)

@[reducible] noncomputable def ec60404_430_1_3694 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_910) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_910 (ec60404_430_1_2896 z) (ec60404_430_1_3688 z m)

@[reducible] noncomputable def ec60404_430_1_3695 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_817) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_817 (ec60404_430_1_2907 z) (ec60404_430_1_3690 z m)

@[reducible] noncomputable def ec60404_430_1_3696 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_844) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_844 (ec60404_430_1_2907 z) (ec60404_430_1_3691 z m)

@[reducible] noncomputable def ec60404_430_1_3698 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_829) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_829 (ec60404_430_1_3450 z m) (ec60404_430_1_3684 z m)

@[reducible] noncomputable def ec60404_430_1_3699 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_858) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_858 (ec60404_430_1_2896 z) (ec60404_430_1_3695 z m)

@[reducible] noncomputable def ec60404_430_1_3700 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_950) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_950 (ec60404_430_1_3017 z) (ec60404_430_1_3694 z m)

@[reducible] noncomputable def ec60404_430_1_3701 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1017) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1017 (ec60404_430_1_3449 m) (ec60404_430_1_3687 z m)

@[reducible] noncomputable def ec60404_430_1_3702 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_855) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_855 (ec60404_430_1_3425 m) (ec60404_430_1_3692 z m)

@[reducible] noncomputable def ec60404_430_1_3703 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_877) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_877 (ec60404_430_1_2893 z) (ec60404_430_1_3696 z m)

@[reducible] noncomputable def ec60404_430_1_3704 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_889) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_889 (ec60404_430_1_2893 z) (ec60404_430_1_3699 z m)

@[reducible] noncomputable def ec60404_430_1_3705 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1049) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1049 (ec60404_430_1_2907 z) (ec60404_430_1_3701 z m)

@[reducible] noncomputable def ec60404_430_1_3706 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_969) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851670039762000) ec60404_430_1_969 (ec60404_430_1_2863 z) (ec60404_430_1_3700 z m)

@[reducible] noncomputable def ec60404_430_1_3707 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_887) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_887 (ec60404_430_1_2890 z) (ec60404_430_1_3702 z m)

@[reducible] noncomputable def ec60404_430_1_3708 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_922) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_922 (ec60404_430_1_3526 z m) (ec60404_430_1_3693 z m)

@[reducible] noncomputable def ec60404_430_1_3720 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_912) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_912 ec60404_430_1_101 (ec60404_430_1_3704 z m)

@[reducible] noncomputable def ec60404_430_1_3724 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_920) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_920 ec60404_430_1_806 (ec60404_430_1_3707 z m)

@[reducible] noncomputable def ec60404_430_1_3725 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1092) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1092 (ec60404_430_1_2813 z) (ec60404_430_1_3705 z m)

@[reducible] noncomputable def ec60404_430_1_3726 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_913) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_913 (ec60404_430_1_3449 m) (ec60404_430_1_3703 z m)

@[reducible] noncomputable def ec60404_430_1_3728 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_949) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_949 (ec60404_430_1_2892 z) (ec60404_430_1_3708 z m)

@[reducible] noncomputable def ec60404_430_1_3730 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_933) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_933 (ec60404_430_1_2808 z) (ec60404_430_1_3720 z m)

@[reducible] noncomputable def ec60404_430_1_3731 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_945) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_945 ec60404_430_1_101 (ec60404_430_1_3726 z m)

@[reducible] noncomputable def ec60404_430_1_3732 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1145) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1145 (ec60404_430_1_2893 z) (ec60404_430_1_3725 z m)

@[reducible] noncomputable def ec60404_430_1_3733 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_937) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_937 (ec60404_430_1_3392 m) (ec60404_430_1_3724 z m)

@[reducible] noncomputable def ec60404_430_1_3734 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_966) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_966 ec60404_430_1_100 (ec60404_430_1_3730 z m)

@[reducible] noncomputable def ec60404_430_1_3735 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1172) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1172 ec60404_430_1_101 (ec60404_430_1_3732 z m)

@[reducible] noncomputable def ec60404_430_1_3736 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_974) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_974 (ec60404_430_1_2808 z) (ec60404_430_1_3731 z m)

@[reducible] noncomputable def ec60404_430_1_3737 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_964) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_964 (ec60404_430_1_3464 m) (ec60404_430_1_3728 z m)

@[reducible] noncomputable def ec60404_430_1_3738 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1002) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_1002 (ec60404_430_1_2804 z) (ec60404_430_1_3734 z m)

@[reducible] noncomputable def ec60404_430_1_3740 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_996) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_996 ec60404_430_1_100 (ec60404_430_1_3736 z m)

@[reducible] noncomputable def ec60404_430_1_3741 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1023) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1023 ec60404_430_1_103 (ec60404_430_1_3740 z m)

@[reducible] noncomputable def ec60404_430_1_3742 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_968) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_968 (ec60404_430_1_3509 z m) (ec60404_430_1_3733 z m)

@[reducible] noncomputable def ec60404_430_1_3743 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1188) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1188 (ec60404_430_1_3481 m) (ec60404_430_1_3735 z m)

@[reducible] noncomputable def ec60404_430_1_3744 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_859) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_859 (ec60404_430_1_3641 z m) (ec60404_430_1_3698 z m)

@[reducible] noncomputable def ec60404_430_1_3745 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1056) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1056 (ec60404_430_1_2804 z) (ec60404_430_1_3741 z m)

@[reducible] noncomputable def ec60404_430_1_3746 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_985) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_985 (ec60404_430_1_3582 z m) (ec60404_430_1_3737 z m)

@[reducible] noncomputable def ec60404_430_1_3747 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1019) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_1019 (ec60404_430_1_3565 z m) (ec60404_430_1_3738 z m)

@[reducible] noncomputable def ec60404_430_1_3748 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_984) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_984 (ec60404_430_1_3438 m) (ec60404_430_1_3742 z m)

@[reducible] noncomputable def ec60404_430_1_3749 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1202) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1202 (ec60404_430_1_3559 z m) (ec60404_430_1_3743 z m)

@[reducible] noncomputable def ec60404_430_1_3750 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_874) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_874 (ec60404_430_1_3579 z m) (ec60404_430_1_3744 z m)

@[reducible] noncomputable def ec60404_430_1_3751 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1093) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1093 (ec60404_430_1_3557 z m) (ec60404_430_1_3745 z m)

@[reducible] noncomputable def ec60404_430_1_3752 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1236) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1236 (ec60404_430_1_2944 z) (ec60404_430_1_3749 z m)

@[reducible] noncomputable def ec60404_430_1_3753 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1016) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1016 (ec60404_430_1_3507 z m) (ec60404_430_1_3746 z m)

@[reducible] noncomputable def ec60404_430_1_3756 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1026) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1026 (ec60404_430_1_3529 z m) (ec60404_430_1_3748 z m)

@[reducible] noncomputable def ec60404_430_1_3757 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1062) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_1062 (ec60404_430_1_3559 z m) (ec60404_430_1_3747 z m)

@[reducible] noncomputable def ec60404_430_1_3758 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1138) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1138 (ec60404_430_1_2843 z) (ec60404_430_1_3751 z m)

@[reducible] noncomputable def ec60404_430_1_3759 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1064) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1064 (ec60404_430_1_2867 z) (ec60404_430_1_3753 z m)

@[reducible] noncomputable def ec60404_430_1_3760 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1259) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1259 (ec60404_430_1_3097 z) (ec60404_430_1_3752 z m)

@[reducible] noncomputable def ec60404_430_1_3761 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1165) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1165 ec60404_430_1_98 (ec60404_430_1_3758 z m)

@[reducible] noncomputable def ec60404_430_1_3762 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1110) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_1110 (ec60404_430_1_2813 z) (ec60404_430_1_3757 z m)

@[reducible] noncomputable def ec60404_430_1_3763 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1284) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1284 (ec60404_430_1_2979 z) (ec60404_430_1_3760 z m)

@[reducible] noncomputable def ec60404_430_1_3764 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1097) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1097 (ec60404_430_1_2821 z) (ec60404_430_1_3759 z m)

@[reducible] noncomputable def ec60404_430_1_3765 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1058) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1058 (ec60404_430_1_3474 m) (ec60404_430_1_3756 z m)

@[reducible] noncomputable def ec60404_430_1_3766 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1322) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1322 (ec60404_430_1_3017 z) (ec60404_430_1_3763 z m)

@[reducible] noncomputable def ec60404_430_1_3767 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1147) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1147 (ec60404_430_1_2829 z) (ec60404_430_1_3764 z m)

@[reducible] noncomputable def ec60404_430_1_3769 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 697704986845303179768523464784826800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1192) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1192 (ec60404_430_1_3512 z m) (ec60404_430_1_3761 z m)

@[reducible] noncomputable def ec60404_430_1_3770 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8279279600162254836963643761093509080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1351) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1351 (ec60404_430_1_2863 z) (ec60404_430_1_3766 z m)

@[reducible] noncomputable def ec60404_430_1_3771 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_919) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_919 (ec60404_430_1_3618 z m) (ec60404_430_1_3750 z m)

@[reducible] noncomputable def ec60404_430_1_3772 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1137) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_1137 (ec60404_430_1_3557 z m) (ec60404_430_1_3762 z m)

@[reducible] noncomputable def ec60404_430_1_3798 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1096) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1096 (ec60404_430_1_3476 z m) (ec60404_430_1_3765 z m)

@[reducible] noncomputable def ec60404_430_1_3805 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1181) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_1181 (ec60404_430_1_2843 z) (ec60404_430_1_3772 z m)

@[reducible] noncomputable def ec60404_430_1_3810 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1176) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1176 (ec60404_430_1_3494 m) (ec60404_430_1_3767 z m)

@[reducible] noncomputable def ec60404_430_1_3812 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925835019891600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1196) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925835019891600) ec60404_430_1_1196 (ec60404_430_1_3097 z) (ec60404_430_1_3805 z m)

@[reducible] noncomputable def ec60404_430_1_3813 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_939) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_939 (ec60404_430_1_3449 m) (ec60404_430_1_3771 z m)

@[reducible] noncomputable def ec60404_430_1_3830 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_973) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_973 (ec60404_430_1_2801 z) (ec60404_430_1_3813 z m)

@[reducible] noncomputable def ec60404_430_1_3833 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1186) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1186 (ec60404_430_1_3513 z m) (ec60404_430_1_3810 z m)

@[reducible] noncomputable def ec60404_430_1_3834 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1144) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1144 (ec60404_430_1_3603 z m) (ec60404_430_1_3798 z m)

@[reducible] noncomputable def ec60404_430_1_3835 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1213) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1213 (ec60404_430_1_2818 z) (ec60404_430_1_3833 z m)

@[reducible] noncomputable def ec60404_430_1_3836 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1001) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1001 (ec60404_430_1_3515 z m) (ec60404_430_1_3830 z m)

@[reducible] noncomputable def ec60404_430_1_3837 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1233) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1233 (ec60404_430_1_3015 z) (ec60404_430_1_3835 z m)

@[reducible] noncomputable def ec60404_430_1_3839 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1274) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1274 (ec60404_430_1_2866 z) (ec60404_430_1_3837 z m)

@[reducible] noncomputable def ec60404_430_1_3840 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1180) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1180 (ec60404_430_1_3567 z m) (ec60404_430_1_3834 z m)

@[reducible] noncomputable def ec60404_430_1_3841 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1286) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1286 (ec60404_430_1_2842 z) (ec60404_430_1_3839 z m)

@[reducible] noncomputable def ec60404_430_1_3842 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1028) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1028 (ec60404_430_1_3536 z m) (ec60404_430_1_3836 z m)

@[reducible] noncomputable def ec60404_430_1_3843 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270216149448786028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1319) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270216149448786028) ec60404_430_1_1319 (ec60404_430_1_2854 z) (ec60404_430_1_3841 z m)

@[reducible] noncomputable def ec60404_430_1_3844 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1197) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1197 (ec60404_430_1_3440 z m) (ec60404_430_1_3840 z m)

@[reducible] noncomputable def ec60404_430_1_3860 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1055) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1055 (ec60404_430_1_3584 z m) (ec60404_430_1_3842 z m)

@[reducible] noncomputable def ec60404_430_1_3861 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1106) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1106 (ec60404_430_1_2907 z) (ec60404_430_1_3860 z m)

@[reducible] noncomputable def ec60404_430_1_3862 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1203) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1203 (ec60404_430_1_3613 z m) (ec60404_430_1_3844 z m)

@[reducible] noncomputable def ec60404_430_1_3863 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1141) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1141 (ec60404_430_1_3447 z m) (ec60404_430_1_3861 z m)

@[reducible] noncomputable def ec60404_430_1_3864 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1170) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1170 (ec60404_430_1_2921 z) (ec60404_430_1_3863 z m)

@[reducible] noncomputable def ec60404_430_1_3865 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1230) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1230 (ec60404_430_1_3489 z m) (ec60404_430_1_3862 z m)

@[reducible] noncomputable def ec60404_430_1_3866 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1190) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1190 (ec60404_430_1_2893 z) (ec60404_430_1_3864 z m)

@[reducible] noncomputable def ec60404_430_1_3867 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1269) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1269 (ec60404_430_1_3532 z m) (ec60404_430_1_3865 z m)

@[reducible] noncomputable def ec60404_430_1_3868 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1211) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1211 (ec60404_430_1_3602 z m) (ec60404_430_1_3866 z m)

@[reducible] noncomputable def ec60404_430_1_3869 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1221) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1221 ec60404_430_1_101 (ec60404_430_1_3868 z m)

@[reducible] noncomputable def ec60404_430_1_3870 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1295) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1295 (ec60404_430_1_3576 z m) (ec60404_430_1_3867 z m)

@[reducible] noncomputable def ec60404_430_1_3872 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1270) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1270 (ec60404_430_1_3481 m) (ec60404_430_1_3869 z m)

@[reducible] noncomputable def ec60404_430_1_3873 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1299) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1299 (ec60404_430_1_2797 z) (ec60404_430_1_3872 z m)

@[reducible] noncomputable def ec60404_430_1_3874 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1309) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1309 (ec60404_430_1_3565 z m) (ec60404_430_1_3870 z m)

@[reducible] noncomputable def ec60404_430_1_3875 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1331) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1331 (ec60404_430_1_2888 z) (ec60404_430_1_3873 z m)

@[reducible] noncomputable def ec60404_430_1_3876 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1352) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1352 (ec60404_430_1_2820 z) (ec60404_430_1_3874 z m)

@[reducible] noncomputable def ec60404_430_1_3877 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1348) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1348 (ec60404_430_1_2979 z) (ec60404_430_1_3875 z m)

@[reducible] noncomputable def ec60404_430_1_3878 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1370) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1370 (ec60404_430_1_2863 z) (ec60404_430_1_3877 z m)

@[reducible] noncomputable def ec60404_430_1_3879 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1375) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1375 (ec60404_430_1_3559 z m) (ec60404_430_1_3876 z m)

@[reducible] noncomputable def ec60404_430_1_3880 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1379) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1379 (ec60404_430_1_2942 z) (ec60404_430_1_3878 z m)

@[reducible] noncomputable def ec60404_430_1_3881 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1384) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1384 (ec60404_430_1_2843 z) (ec60404_430_1_3879 z m)

@[reducible] noncomputable def ec60404_430_1_3882 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1404) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1404 (ec60404_430_1_2918 z) (ec60404_430_1_3880 z m)

@[reducible] noncomputable def ec60404_430_1_3883 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1414) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1414 (ec60404_430_1_3097 z) (ec60404_430_1_3881 z m)

@[reducible] noncomputable def ec60404_430_1_3884 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1434) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1434 (ec60404_430_1_2848 z) (ec60404_430_1_3882 z m)

@[reducible] noncomputable def ec60404_430_1_3885 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1428) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1428 (ec60404_430_1_2828 z) (ec60404_430_1_3883 z m)

@[reducible] noncomputable def ec60404_430_1_3886 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1454) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1454 (ec60404_430_1_3416 m) (ec60404_430_1_3884 z m)

@[reducible] noncomputable def ec60404_430_1_3887 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1471) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1471 (ec60404_430_1_3396 m) (ec60404_430_1_3886 z m)

@[reducible] noncomputable def ec60404_430_1_3888 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1456) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1456 (ec60404_430_1_3480 m) (ec60404_430_1_3885 z m)

@[reducible] noncomputable def ec60404_430_1_3889 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1482) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1482 (ec60404_430_1_2862 z) (ec60404_430_1_3887 z m)

@[reducible] noncomputable def ec60404_430_1_3890 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1512) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1512 ec60404_430_1_100 (ec60404_430_1_3889 z m)

@[reducible] noncomputable def ec60404_430_1_3891 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1473) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1473 (ec60404_430_1_3571 z m) (ec60404_430_1_3888 z m)

@[reducible] noncomputable def ec60404_430_1_3892 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1524) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1524 (ec60404_430_1_3425 m) (ec60404_430_1_3890 z m)

@[reducible] noncomputable def ec60404_430_1_3893 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1540) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1540 ec60404_430_1_806 (ec60404_430_1_3892 z m)

@[reducible] noncomputable def ec60404_430_1_3894 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1498) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1498 (ec60404_430_1_3498 z m) (ec60404_430_1_3891 z m)

@[reducible] noncomputable def ec60404_430_1_3895 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1559) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1559 (ec60404_430_1_2831 z) (ec60404_430_1_3893 z m)

@[reducible] noncomputable def ec60404_430_1_3896 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1507) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1507 (ec60404_430_1_2831 z) (ec60404_430_1_3894 z m)

@[reducible] noncomputable def ec60404_430_1_3897 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1566) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1566 (ec60404_430_1_2808 z) (ec60404_430_1_3895 z m)

@[reducible] noncomputable def ec60404_430_1_3898 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1578) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1578 (ec60404_430_1_2803 z) (ec60404_430_1_3897 z m)

@[reducible] noncomputable def ec60404_430_1_3899 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1519) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1519 (ec60404_430_1_3534 z m) (ec60404_430_1_3896 z m)

@[reducible] noncomputable def ec60404_430_1_3900 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1587) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1587 (ec60404_430_1_3477 z m) (ec60404_430_1_3898 z m)

@[reducible] noncomputable def ec60404_430_1_3901 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1539) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1539 (ec60404_430_1_3463 z m) (ec60404_430_1_3899 z m)

@[reducible] noncomputable def ec60404_430_1_3902 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1602) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1602 (ec60404_430_1_3037 z) (ec60404_430_1_3900 z m)

@[reducible] noncomputable def ec60404_430_1_3903 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1556) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1556 (ec60404_430_1_2907 z) (ec60404_430_1_3901 z m)

@[reducible] noncomputable def ec60404_430_1_3904 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1565) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1565 (ec60404_430_1_2896 z) (ec60404_430_1_3903 z m)

@[reducible] noncomputable def ec60404_430_1_3905 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1610) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1610 (ec60404_430_1_3517 z m) (ec60404_430_1_3902 z m)

@[reducible] noncomputable def ec60404_430_1_3906 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1576) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1576 (ec60404_430_1_2893 z) (ec60404_430_1_3904 z m)

@[reducible] noncomputable def ec60404_430_1_3907 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1594) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1594 ec60404_430_1_101 (ec60404_430_1_3906 z m)

@[reducible] noncomputable def ec60404_430_1_3908 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1624) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1624 (ec60404_430_1_3462 z m) (ec60404_430_1_3905 z m)

@[reducible] noncomputable def ec60404_430_1_3909 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1599) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1599 (ec60404_430_1_2808 z) (ec60404_430_1_3907 z m)

@[reducible] noncomputable def ec60404_430_1_3910 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1616) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1616 ec60404_430_1_100 (ec60404_430_1_3909 z m)

@[reducible] noncomputable def ec60404_430_1_3911 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15692993790894962209827932092039277696054378205247018578798400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1621) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1621 (ec60404_430_1_2813 z) (ec60404_430_1_3910 z m)

@[reducible] noncomputable def ec60404_430_1_3912 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1633) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1633 (ec60404_430_1_3472 z m) (ec60404_430_1_3908 z m)

@[reducible] noncomputable def ec60404_430_1_3932 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1649) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1649 (ec60404_430_1_3545 z m) (ec60404_430_1_3912 z m)

@[reducible] noncomputable def ec60404_430_1_3934 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1670) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1670 (ec60404_430_1_3480 m) (ec60404_430_1_3932 z m)

@[reducible] noncomputable def ec60404_430_1_3935 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1678) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1678 (ec60404_430_1_3566 z m) (ec60404_430_1_3934 z m)

@[reducible] noncomputable def ec60404_825_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Compound
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

/- Begin excerpt. -/

section

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace Matrix

open OAI.NumberTheory.Transcendence

variable [CommRing R]

/-! ## Jacobi -/

section Jacobi

variable [DecidableEq m] [Fintype m] (h : l + k = Fintype.card m)

def _root_.OAI.NumberTheory.Transcendence.enumSubCompl (h : l + k = Fintype.card m)
    (I : powersetCard m k) : (Fin k ⊕ Fin l) ≃ m :=
  (Equiv.sumCongr (enumSubEquiv I)
      ((enumSubEquiv (Set.powersetCard.compl h I)).trans
        (Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_compl))).trans
    (Equiv.sumCompl (fun x => x ∈ I.val))

end Jacobi

/-! ## Compound matrix action as quotient of tensor power -/

/-! ## Graded matrices -/

end Matrix
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_Clip
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Preliminary clipping below an input exponent, paid using a bound
  on the **whole** input.
* Truncate away products with too many low terms, paying a small error.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

instance instDecidableClip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

instance instFiniteSigned (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom

/-! ### Monotonicity and composition -/

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

variable {V : Type}

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

namespace Runs

variable {D : Type} {M b : ℕ} (r : Runs D M b)

/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · rw [show r.step d = d by simp [step,hd]]
    exact r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    intro e he
    have m : r.mark e = none := by_contra fun ne => h ⟨e,he,ne⟩
    rw [show r.perm e = r.step e by simp [step,m]]
    obtain ⟨i,rfl⟩ := he
    exact ⟨i+1, iterate_succ_apply' ..⟩
  let p (e : S) : S := ⟨r.perm e, closed e.property⟩
  have sur : Surjective p := Finite.surjective_of_injective
    fun _ _ eq => Subtype.ext (r.perm.injective (congrArg Subtype.val eq))
  obtain ⟨e,he⟩ := sur ⟨_,r.orbit_self (r.step d)⟩
  have eq : r.perm e = r.step d := congrArg Subtype.val he
  have ed : e.val = d := r.perm.injective (by simpa [step,hd] using eq)
  apply r.optimal
  exact (show d ∈ S from ed ▸ e.property)

theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨i,hi⟩ := r.mem d
    cases i with
    | zero =>
      have : d = r.root d := hi
      exact (r.next_le d).trans_eq (congrArg _ this)
    | succ i => exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d

theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)

theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d

theorem distance_step (d : D) (hd : r.root d ≠ d) :
    r.distance d = r.distance (r.step d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.reaches d) ((r.distance_spec (r.step d)).trans (r.root_step d))
  · have h := r.distance_spec d
    cases e : r.distance d with
    | zero =>
      rw [e, iterate_zero_apply] at h; exact (hd h.symm).elim
    | succ i =>
      apply Nat.succ_le_succ
      exact Nat.find_min' (r.reaches (r.step d)) (by rw [r.root_step, ← h, e]; rfl)

theorem bounded (d : D) : r.distance d < M := by
  have aux (i : ℕ) : i ≤ r.distance d →
      r.distance (r.step^[i] d) + i = r.distance d := by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply']
      have := ih (by omega)
      have hn : r.root (r.step^[i] d) ≠ r.step^[i] d :=
        fun he => by have := r.distance_zero _ he; omega
      have := r.distance_step _ hn
      omega
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have hinj : Injective f := by
    intro i j e
    unfold f at e
    have hi := aux i (by omega)
    have hj := aux j (by omega)
    rw [e] at hi
    exact Fin.ext (by omega)
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp hinj)

def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨r.distance_zero d he, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]

theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  let s := r.label
  have hs := r.valid
  have mono (a c : D → Label M b)
      (ha : ∀ d, Check (r.key d) (r.mark d) (a d) (a (r.perm d)))
      (hc : ∀ d, Check (r.key d) (r.mark d) (c d) (c (r.perm d)))
      (d : D) : (c d).1 ≤ (a d).1 := by
    induction d using (measure (fun d => (a d).2.1.val)).wf.induction with
    | h d ih =>
      by_cases e : (a d).1 = r.key d
      · rw [e]; exact (hc d).le
      obtain ⟨m,k⟩ := (ha d).there e
      rw [← ((ha d).carry m).1, ← ((hc d).carry m).1]
      exact ih _ (show (a (r.perm d)).2.1.val < (a d).2.1.val by omega)
  have he (d : D) : (l d).1 = (r.label d).1 :=
    le_antisymm (mono s l hs h d) (mono l s h hs d)
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (he d) ?_
    by_cases e : (l d).1 = r.key d
    · obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (by rwa [← he])
      exact Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm)
    · obtain ⟨m,k⟩ := (h d).there e
      have k' := ((hs d).there (by rwa [← he])).2
      have eq := ih (r.perm d) (show (l (r.perm d)).2.1.val < (l d).2.1.val by omega)
      refine Prod.ext (Fin.ext (by rw [k,k',eq])) ?_
      rw [← ((h d).carry m).2, ← ((hs d).carry m).2, eq]

theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff

variable [NeZero b]

def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)

theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

/-- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Soup

variable {s : Scale} (S : Soup s)

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0

end Soup

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

set_option maxRecDepth 4000000 in
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))
    (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 700) (instOfNatNat (nat_lit 700))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 30000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat
    (nat_lit 15)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334))))))

/-! ## Casting admissibility (except sorting) as cargo -/

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

/-! ## Legal payloads -/

set_option maxRecDepth 4000000 in
def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by 
                                        exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchCrossing
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires, preserving maximum port load, up to modular and absolute
error. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the modular analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

section

noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Crossing

class NoCrossing : Prop where
  impossible : ¬ CrossingRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

/-- Bounded signal. -/
abbrev Msg (w : ℕ) := Label w × Label w

/-- Inputs on a list of boundary legs. -/
abbrev Bdy (w s : ℕ) := Fin s → Msg w

variable {w s : ℕ}

def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
def diag (i : Label w) : Signal := (i,i)

@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl

def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w

variable {d : ℕ}

/-! ## Cut compression -/

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polygon webs

A polygon is a partition function model with local state and strands
between sites (chords carry labels). This is where we will uncross
chords to straighten a patch.

We don't explicitly index local state at every site. Instead our
finite state spaces have a mix operation along every cut, analogous
to how at a cut we splice boundary inputs. Locality of endpoint
readouts, and multiplicativity of the kernel weight, are expressed
entirely via mixing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {X Y : Space} {α β : Type}

variable {N : ℕ}

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

variable {e : Edge N}

def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x

def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

/-- Web puts a strand (possibly width zero) on every edge. -/
structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d

def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x

def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e

def pull {p : Y.el → X.el} (hp : Preserves p) : Web N Y :=
  ⟨fun e => ⟨_, _, _, (W.strand e).la.pull hp, (W.strand e).lb.pull hp⟩⟩

/-- Read off the labels on all strands crossing the cut. -/
abbrev Tag (S : Slice) :=
  (p : {e : Edge N // e.cuts S}) → Label (W.d p)

variable (S : Slice)

def tag (x : X.el) : W.Tag S :=
  fun p => (W.strand p).a x

variable {S}

/-- Fat strand at width k. -/
def Fat (k a b : ℕ) : Prop :=
  ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

end Web

def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)

abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

/-- Polygon with N sites and s terminals. -/
structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

namespace Polygon

variable {w s : ℕ} (P : Polygon N w s)

open Classical in
def eval (x : Bdy w s) : ℤ :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0

structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w

def energy := P.web.cost potential

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchUncross
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uncrossing polygons

Given a polygon that fails fat-noncrossing, we extract the two
fat strands. They are on the diagonals of a square of sites.
Then, for each term of a crossing replacement, we can install
the new strands along sides of the square and update the states
and weight kernel. This gives a new polygon of strictly lower
energy. Load does not increase at any site, though weight and
state bounds might deteriorate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {N w s k : ℕ}

namespace Polygon

variable {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f

namespace Spot
variable (spt : P.Spot k)

open Classical in
def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0

def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

def resolved (t : Term k) (z : P.All.el) : ℤ :=
  t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

/-- Constraints on new strands. -/
def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2

/-! ## The new polygon -/

abbrev AuxΩ := P.Ω.prod (spt.aux t)
abbrev New := Joint w s (spt.AuxΩ t)

def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
def snd (z : (spt.New t).el) : Tuple t := z.2.2

def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)

end Spot
end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

variable {K M L H w s : ℕ}

section mask
variable {V : Type}
  (w : ℕ)

def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

abbrev z := peak + 10^10

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

namespace Sparse

variable {C : Type} {n b : ℕ}

/-- Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

end Sorted

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

/-- Group row-count bound. -/
abbrev block := s.B (10^950)
/-- Upper bound on packets per group. -/
abbrev packetLimit := s.B (10^960)
/-- Bit length budget for packet amounts. -/
abbrev amountFuel := s.B (10^220)
/-- Total volume (number of packets) budget. -/
def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

/-- Supply a fixed charge from one pid. -/
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

end Starter

/-! ## Encoding budget and profile entropy -/

/-- Bits per packet slot. -/
abbrev tape := s.B (10^230)
/-- Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-- Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}

/-- Terminals for a job of this length. -/
def terminals (n : Index s) := (n.val+1) * tape s

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

variable {M : ℕ}

section histogram
variable (w : Fin M → ℕ)

theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => ite_eq_right (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi

theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => ite_eq_left (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))

  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega

def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose

theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t

  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega

end histogram

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev port := Codec.fin 4

/-- Codec for sum labels. -/
abbrev label (M : ℕ) := (Codec.fin M).prod port

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast
variable [Numeric]

variable (s : Scale)

set_option maxRecDepth 4000000 in
def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (by rename_i ec_h0; exact (@Nat.le_trans (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000))))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_LaurentSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicity obstruction with Laurent lifts

A generalization of `Multiplicity` to lifting maps with monomial
entries of possibly negative degree. The lift of the raw target
must involve only nonnegative degrees, with a shared-label tensor
as constant coefficient. Other tensors are priced via evaluation
after lifting.

We only need monomials here. This supports lifting constructions
using catalyst labels and degeneration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

namespace LaurentLift

variable {I X : Type} (E : LaurentLift I X)

def Price (L : Layout Plane X) (T : I → ℂ) (p : ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → TP L (E.eval t T) p

end LaurentLift

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Probe
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic probe interface

In the arithmetic trace arguments of the target papers one obtains a congruence
modulo a power of two with small real error, violating a robust Euclidean tensor
price bound. We use a dual formulation.

The price bound and real lattice transference will produce a `Probe`: a small
integral linear functional on a tensor power, nonzero on the target power
but annihilating every sufficiently cheaply prepared, symmetric atom
of algebraic-integer coefficients and bounded house. Passing to the
zero locus of the corresponding polynomial equations allows arbitrary
cost-bounded families obtained by polynomial parametrization. Instead of
tracing a tensor, we can propagate the exact vanishing of the probe by
the product formula.

Here we record only the functional and elementary interface. Exponents
for size bounds are in bits per copy.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

/-- Integral separator. The atom test `cheap` will typically be a TP upper bound. -/
structure Probe (I : Type) [Fintype I]
    (target : I → ℤ) (cheap : ∀ n : ℕ, ((Fin n → I) → ℂ) → Prop) (B H : ℝ) where
  /-- Number of copies. -/
  n : ℕ
  pos : 0 < n
  /-- Coefficients of the linear functional. No symmetry required. -/
  f : (Fin n → I) → ℤ
  small (w : Fin n → I) : |(f w : ℝ)| ≤ (2 : ℝ) ^ (H * n)
  nonzero : f ⬝ᵥ (fun w => ∏ k, target (w k)) ≠ 0
  annihilate (x : (Fin n → I) → qbar)
      (sym : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), x (w ∘ σ) = x w)
      (integral : ∀ w, IsIntegral ℤ (x w))
      (house : ∀ (σ : qbar →+* ℂ) w, ‖σ (x w)‖ ≤ (2 : ℝ) ^ (B * n))
      (cheaply : ∀ (σ : qbar →+* ℂ), cheap n (σ ∘ x)) :
    (fun w => (f w : qbar)) ⬝ᵥ x = 0

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Multiplicity
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the probe; multiplicity obstruction

This assembles the arithmetic probe from two ingredients:

* A robust tensor-price lower bound forbids approximating the target
  power by (i) an integer point of the cheaply generated symmetric span,
  divided by a large power of two, plus (ii) an integer multiple of a
  much larger power of two.
* Real lattice separation, with the atom argument of `Separation`,
  dualizes this to give a small integral vanishing probe.

Symmetry is essential to control the prices of both (i) and (ii);
indeed (ii) would also have to be symmetric. Span compression
(`Symmetric`) prices the lift of any raw symmetric tensor by
charging, up to lower-order terms, the number of copies times the
single-copy expensive price; and likewise for the cheap span.

This applies even with Laurent lifts. The key is to lift the putative
raw approximation to degree-sensitive tensor coordinates, extracting
degree zero. The extracted tensors to price are then (by interpolation)
still in the span of lifts evaluated at nonzero parameters, and we apply
span compression in those lifted formats. Mesh separation itself
is thus applied to raw tensors only.

Finally, pricing split powers at low order gives high-multiplicity
vanishing in one-copy coordinates.

# Inputs

This supplies assembly nodes `Multiplicity` and `LaurentMultiplicity`, from
`RobustPrice` and `Arith.TransferLaws`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Filter

variable {I X : Type} {L : Layout Plane X}
variable {E : LaurentLift I X} {n : ℕ}

/-! ## Extracting a Laurent coefficient by span -/

namespace LaurentLift
variable (E) (n)

/-- The monomial lift on tensor powers, evaluated at t. -/
def power (t : ℂ) : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x))
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp <;> ring

def leadingSign (x : Fin n → X) : ℤ :=
  if E.grade n x = 0 then tpow E.sign n x else 0

/-- Extract constant Laurent coefficient. -/
def extract : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := E.leadingSign n x * T (E.row ∘ x)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

end LaurentLift

/-- The cheap-span test used by the probe (apart from symmetry). -/
def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)

/-- Complex subspace used for separation. -/
def cheapSpan (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) : Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}

/-! ## Mesh obstruction -/

/-! ## Low-order split powers -/

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- A routing kernel (zero-one relation) with controlled price.

The target supports are `P` (input) and `Q` (output); `r` means
confusability. The kernel sends ideal supports exactly and, at each
output, does not accept two distinct confusable inputs.
-/
structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'

/-- Existence of a routing kernel. -/
def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok

/-- Geometric amplifier with ratio `R`.

`U` is the set of input tiles and `H` the set of output copies.
We have `R` times as many tiles as output copies, each at spatial
scale `1 / R`. Thus in the price bound for the route we subtract
`w` per output copy; `ε` is our tolerance for losses. -/
structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)

attribute [instance] Amplifier.finU Amplifier.finH Amplifier.nonemptyH

/-- The geometric input. Output wires fixed as the
amplification ratio tends to infinity. -/
def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

/-- The indicator has price at most `c`. -/
def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c

namespace CanRoute

/-- Local reindexing. On the input side we can have an embedding as long
as it's onto the ideal support. -/
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))

end CanRoute

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/-- A local embedding, bijective on supports and sending bad indices
to bad indices. -/
structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f

def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩

/-- Pulling an amplifier back. -/
def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩

/-- A single triangle label. -/
structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

attribute [instance] Label.fin Label.add

namespace Label
variable (t : Label)

abbrev Index := t.A × t.A × t.A

def tensor : t.Index → ℂ := triple t.A ℂ

end Label

/-- Book of triangle labels. -/
structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

attribute [instance] Book.fin

namespace Book
variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

/-- Support subgroup of a book. -/
def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

/-- Same syndrome (same coset modulo the support). -/
def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x
def v : Plane := t.z - t.y

/-- Lattice offset. -/
def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

/-- Placement in a grid. -/
def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

open Filter

/-- All the output wires. -/
def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Final
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open _root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

variable (o : Plane)

/-! ## Pricing the protocol -/

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

/-! ## The wire length estimate -/

/-! ## Finishing -/

open Filter

end Robust.Label

open Robust

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-- A raw nonzero tensor. -/
structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0

attribute [instance] Raw.finite

variable {r s t : Raw S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩

lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)

instance instNonemptyX (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩

def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

end Raw

/-- Object (tensor up to layout isomorphism). -/
def Obj (S : Type) := Quotient (Raw.isoSetoid S)

def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩

@[elab_as_elim]
lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())

abbrev Raw.prod (r s : Raw S) : Raw S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))

instance instOneObj : One (Obj S) := ⟨(Raw.one S).obj⟩

instance instMulObj : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)

@[simp] lemma Raw.one_obj : (Raw.one S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw S) : (r.prod s).obj = r.obj * s.obj := rfl

instance instCommMonoidObj : CommMonoid (Obj S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero

lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  ext
  simp

lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm

lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

def Obj.map (f : S → S') : Obj S →* Obj S' where
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

/-! ### Bounds -/

@[simp] lemma B_zero : B 0 = 1 := pow_zero _
lemma B_pos (k : ℕ) : 0 < B k := pow_pos (by norm_num) _
lemma B_nn (k : ℕ) : 0 ≤ B k := (B_pos k).le
lemma B_mono : Monotone B := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)
lemma B_add (k l : ℕ) : B (k + l) = B k * B l := pow_add ..
lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..
lemma B_inv_mono {k l} (h : k ≤ l) : (B l)⁻¹ ≤ (B k)⁻¹ :=
  inv_anti₀ (B_pos k) (B_mono h)

lemma exists_le_B (x : ℝ) : ∃ k, x ≤ B k :=
  (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp (fun _ => le_of_lt)

lemma exists_forall_le_B {J : Type*} [Finite J] (f : J → ℝ) : ∃ k, ∀ j, f j ≤ B k := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨k, hk⟩ := exists_le_B x
  exact ⟨k, fun j => le_trans (hx (Set.mem_range_self j)) hk⟩

structure Raw.Bounded (r : Raw S) (k : ℕ) : Prop where
  card : Nat.card r.X ≤ 2 ^ k
  norm_le (x) : ‖r.val x‖ ≤ B k
  lower : ∃ x, (B k)⁻¹ ≤ ‖r.val x‖

variable {k l : ℕ}

namespace Raw

lemma Bounded.mono (h : r.Bounded k) (hkl : k ≤ l) : r.Bounded l where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hkl)
  norm_le x := (h.norm_le x).trans (B_mono hkl)
  lower := h.lower.imp fun _ hx => (B_inv_mono hkl).trans hx

lemma Bounded.iso (h : r.Bounded k) (e : r.Iso s) : s.Bounded k := by
  obtain ⟨f, _, hv⟩ := e
  refine ⟨by rw [← Nat.card_congr f]; exact h.card, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hv]
    exact h.norm_le _
  · obtain ⟨x, hx⟩ := h.lower
    exact ⟨f x, by rw [← hv]; exact hx⟩

lemma exists_bounded (r : Raw S) : ∃ k, r.Bounded k := by
  obtain ⟨x, hx⟩ := r.exists_ne
  obtain ⟨m, hm⟩ := exists_le_B ‖r.val x‖⁻¹
  obtain ⟨n, hn⟩ := exists_forall_le_B (fun y => ‖r.val y‖)
  exact ⟨Nat.card r.X + m + n,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun y => (hn y).trans (B_mono (by omega)),
    x, (B_inv_mono (show m ≤ _ by omega)).trans (by
      simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hx)) hm)⟩

lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp⟩

lemma Bounded.prod (h : r.Bounded k) (g : s.Bounded l) :
    (r.prod s).Bounded (k + l) where
  card := by
    change Nat.card (r.X × s.X) ≤ _
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h.card g.card
  norm_le x := by
    change ‖r.val x.1 * s.val x.2‖ ≤ _
    rw [norm_mul, B_add]
    exact mul_le_mul (h.norm_le _) (g.norm_le _) (norm_nonneg _) (B_nn _)
  lower := by
    obtain ⟨x, hx⟩ := h.lower
    obtain ⟨y, hy⟩ := g.lower
    refine ⟨(x, y), ?_⟩
    change _ ≤ ‖r.val x * s.val y‖
    rw [norm_mul, B_add, mul_inv]
    exact mul_le_mul hx hy (inv_nonneg.mpr (B_nn _)) (norm_nonneg _)

lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩

lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))

end Raw

variable {x y : Obj S}

namespace Obj

def Bounded (x : Obj S) (k : ℕ) : Prop :=
  Quotient.lift (fun r : Raw S => r.Bounded k) (fun _ _ e => propext
    ⟨fun h => h.iso e, fun h => h.iso (Raw.Iso.symm e)⟩) x

@[simp] lemma bounded_obj : r.obj.Bounded k ↔ r.Bounded k := Iff.rfl

lemma Bounded.mono (h : x.Bounded k) (hkl : k ≤ l) : x.Bounded l := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).mono hkl

lemma exists_bounded (x : Obj S) : ∃ k, x.Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact r.exists_bounded

lemma bounded_one : (1 : Obj S).Bounded 0 := Raw.bounded_one

lemma Bounded.mul (h : x.Bounded k) (g : y.Bounded l) : (x * y).Bounded (k + l) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact (bounded_obj.mp h).prod (bounded_obj.mp g)

lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : (x ^ n).Bounded (k * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f

end Obj

/-! ### Allowed objects -/

variable {m : Mode}

namespace Obj

def Allowed (x : Obj S) (m : Mode) : Prop :=
  Quotient.lift (fun r : Raw S => m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) (by
    rintro r s ⟨e, _, he⟩
    simp_rw [he]
    exact congrArg (fun P => m = .mod → P)
      (propext (e.surjective.forall (p := fun i => s.val i = 0 ∨ s.val i = 1)).symm)) x

lemma allowed_obj : r.obj.Allowed m ↔ (m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) := Iff.rfl

@[simp] lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simp [allowed_obj]

lemma allowed_one : (1 : Obj S).Allowed m := by
  rw [← Raw.one_obj, allowed_obj]
  exact fun _ _ => .inr rfl

lemma Allowed.mul (h : x.Allowed m) (g : y.Allowed m) : (x * y).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, allowed_obj]
  rintro hm ⟨i, j⟩
  change r.val i * s.val j = _ ∨ r.val i * s.val j = _
  rcases allowed_obj.mp h hm i with h|h <;>
    rcases allowed_obj.mp g hm j with g|g <;> simp [h, g]

lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : (x ^ n).Allowed m := by
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : (∏ i ∈ s, a i).Allowed m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h

end Obj

/-! ### Wires -/

open Classical

namespace Raw

abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)

variable (a b : S) [Finite X] [Nonempty X]

lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl

lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_pow (n : ℕ) :
    (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Fintype S]

/-- Star of wires sharing one endpoint. -/
abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)

lemma star_obj : (star a X).obj = ∏ b, (edge a b X).obj := pi_obj _

lemma star_allowed : (star a X).obj.Allowed m := by
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)

lemma star_pow (n : ℕ) :
    (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]

end Raw

/-! ### One bounded restriction -/

/-- `Realizes r L k T`: `T` in layout `L` is realized from `r` by local restriction
with all kernel entries bounded in norm by `2^k`. Cf. `Layout.Res`. -/
def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)

lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

namespace Realizes

variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}

lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]

lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h

lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩

lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩

lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩

lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm

lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp

lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)

lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _

lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm

lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _

lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)

lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp)
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [pow_succ])) (by simp [pow_succ])

lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩

/-- Compose another pure kernel, paying for its size and the intermediate dimension. -/
lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Multiplexing using wires. For each label i, push r forward by an i-dependent
local map and multiply by a scalar. Add these using one restriction, consuming only
one r (and a star of label wires). -/
lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  -- Center reads first endpoints; select only constant labels and apply the scalar.
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  -- Each site reads its label at second endpoint and applies the local function.
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, eq]

lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp)).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl

end Realizes

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

local notation "gi" => GaussianInt.toComplex

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

/-- Approximate agreement in the given mode and precision. -/
def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * gi a‖ ≤ (B p)⁻¹

lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)

lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]

lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]

section Close
variable {x y z : ℂ}

lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩

lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)

lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)

lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)

lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))

lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)

lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]

end Close

/-! ### Rounding pure tensors -/

lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]

lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega

lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := gi a / 2 ^ p
  have e : 2 ^ p * w = gi a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - gi a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)

section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}

lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)

lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩

end Round

/-! ### Simulations -/

/-- One piece is available from a supply. -/
def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T

/-- Simulate `T` from resources `A`, in mode `m` at precision `p`, with entropy budget `h`
and kernel bound parameter `k`. -/
def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩

lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩

namespace Sim

lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs

lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩

lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩

lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩

lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩

lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)

/-- A site mapping chosen independently on each supplying object. -/
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩

lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)

lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x

lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))

lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)

lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)

end Sim

/-! ### Comparisons of menus -/

open scoped Pointwise

/-- At one length (precision, entropy and kernel-bound bits are parameters). -/
def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val

namespace Play

lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq

lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)

lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)

lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)

lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩

lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩

lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩

end Play

open Filter

/-- An asymptotic comparison at precision rate p (bits per length)
and entropy budget 1/d (we will quantify over positive d). -/
def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)

/-- Exponential bound. -/
def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)

variable {a b c : ℕ → Set (Obj S)}

namespace Run

lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩

lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩

lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))

lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩

lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg

lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))

end Run

lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))

lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))

lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n * b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)

lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)

lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩

lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩

lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))

lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Trajectory
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise
open Filter

@[ext]
structure Traj (S : Type) (m : Mode) where
  atN : ℕ → Set (Obj S)
  nonempty (n) : (atN n).Nonempty
  allowed (n) : ∀ x ∈ atN n, x.Allowed m
  bound : ExpBound atN

variable {S S' S'' : Type} {m : Mode}

namespace Traj

@[simp] lemma atN_inj {x y : Traj S m} : x.atN = y.atN ↔ x = y :=
  ⟨Traj.ext, congrArg _⟩

lemma extn {x y : Traj S m} (h : ∀ n, x.atN n = y.atN n) : x = y :=
  Traj.ext (funext h)

instance instPartialOrder : PartialOrder (Traj S m) := PartialOrder.lift atN (fun _ _ => Traj.ext)

instance instSemilatticeSup : SemilatticeSup (Traj S m) where
  sup x y := {
    atN n := x.atN n ∪ y.atN n
    nonempty n := (x.nonempty n).mono Set.subset_union_left
    allowed n z hz := hz.elim (x.allowed n z) (y.allowed n z)
    bound := x.bound.union y.bound
  }
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h g n := Set.union_subset (h n) (g n)

def konst (x : Obj S) (hx : x.Allowed m) : Traj S m where
  atN _ := {x}
  nonempty _ := Set.singleton_nonempty _
  allowed := by rintro _ _ rfl; exact hx
  bound := expBound_const _

instance instOne : One (Traj S m) := ⟨konst 1 Obj.allowed_one⟩

instance instMul : Mul (Traj S m) where
  mul x y := {
    atN n := x.atN n * y.atN n
    nonempty n := (x.nonempty n).mul (y.nonempty n)
    allowed n := by
      rintro _ h
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
      exact (x.allowed n a ha).mul (y.allowed n b hb)
    bound := x.bound.mul y.bound
  }

instance instCommMonoid : CommMonoid (Traj S m) where
  one_mul x := extn fun n => one_mul (x.atN n)
  mul_one x := extn fun n => mul_one (x.atN n)
  mul_assoc x y z := extn fun n => mul_assoc (x.atN n) (y.atN n) (z.atN n)
  mul_comm x y := extn fun n => mul_comm (x.atN n) (y.atN n)

instance instSupDistrib : SupDistrib (Traj S m) where
  sup_mul _ _ _ := extn fun _ => Set.union_mul

def eval (n : ℕ) : Traj S m →* Set (Obj S) where
  toFun x := x.atN n
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp] lemma one_atN (n : ℕ) : (1 : Traj S m).atN n = 1 := rfl

@[simp] lemma mul_atN (x y : Traj S m) (n) :
    (x * y).atN n = x.atN n * y.atN n := rfl

@[simp] lemma pow_atN (x : Traj S m) (k n : ℕ) :
    (x ^ k).atN n = x.atN n ^ k := map_pow (eval n) x k

@[simp] lemma sup_atN (x y : Traj S m) (n) :
    (x ⊔ y).atN n = x.atN n ∪ y.atN n := rfl

lemma le_iff {x y : Traj S m} : x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n := Iff.rfl

def map (f : S → S') : Traj S m →* Traj S' m where
  toFun x := {
    atN n := Obj.map f '' x.atN n
    nonempty n := (x.nonempty n).image _
    allowed := by
      rintro n _ ⟨a, ha, rfl⟩
      exact (x.allowed _ a ha).map _
    bound := x.bound.map _
  }
  map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
  map_mul' _ _ := extn fun _ => Set.image_mul _

@[simp] lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl

lemma map_sup (f : S → S') (x y : Traj S m) : map f (x ⊔ y) = map f x ⊔ map f y :=
  extn fun _ => Set.image_union ..

lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]

@[simp] lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]

def sample {k : ℕ} (hk : 0 < k) : Traj S m →* Traj S m where
  toFun x := {
    atN n := x.atN (n / k)
    nonempty _ := x.nonempty _
    allowed _ := x.allowed _
    bound := x.bound.sample hk
  }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl

/-- Change mode of trajectory from modular to strict (more objects allowed). -/
def lift : Traj S .mod →* Traj S .strict where
  toFun x := {
    atN := x.atN
    nonempty := x.nonempty
    allowed := fun _ _ _ => Obj.allowed_strict _
    bound := x.bound
  }
  map_one' := rfl
  map_mul' _ _ := rfl

end Traj

/-- Transaction (simulation) preorder: arbitrarily high precision rate
and low entropy rate. -/
def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN

variable {x y z : Traj S m}

lemma Tx.of_le (h : x ≤ y) : Tx x y := fun _ _ _ => Run.of_subset h

lemma Tx.of_dvd (h : ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  fun _ _ _ => Run.of_dvd x.bound y.bound h

lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)

lemma tx_compatible [Fintype S] [Nonempty S] : Compatible (Tx (S := S) (m := m)) where
  of_le := Tx.of_le
  trans := Tx.trans
  mul_right z h p d hd := (h p d hd).mul _ z.allowed
  sup_le h g p d hd := (h p d hd).union (g p d hd)
  one_le x := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨b, hb⟩ := x.nonempty n
    exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩

lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩

/-! ### Individual objects and units -/

open Classical in
/-- Powers trajectory. Defaults to one for disallowed objects. -/
def ray (m : Mode) (a : Obj S) : Traj S m :=
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1

variable {a b : Obj S}

lemma ray_atN (ha : a.Allowed m) (n) : (ray m a).atN n = {a ^ n} := by
  rw [ray, dite_eq_left ha]

lemma ray_one : ray m (1 : Obj S) = 1 :=
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl

lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    ray m (a * b) = ray m a * ray m b :=
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]

lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    ray m (a ^ k) = ray m a ^ k :=
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]

lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]

lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]

lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm

lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h

lemma star_unit [Fintype S] (s : S) :
    IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d

section Finite
variable [Fintype S] [Nonempty S]

/-! ### Root-stable comparison -/

/-- The two directions of stability under sampling at n/k and taking kth power.
We need one direction for each side of the desired comparison. -/
structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : Tx (Traj.sample hk (x ^ k)) x

/-! ### Price extensions -/

lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : IsPrice Tx v) :
    ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s

end Finite

/-- Relocate sites; choice of where they go can depend on the object in the menu. -/
def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n

variable {f : S → S'} {u w : Traj S' m}

lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩

lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : Moves f (u ⊔ w) (x ⊔ y) := by
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩

lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩

lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩

lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : IsPrice Tx v) (f : S → S') :
    IsPrice Tx (fun x => v (Traj.map f x)) where
  mono h := hv.mono (h.map f)
  mul x y := by rw [map_mul, hv.mul]
  sup x y := by rw [Traj.map_sup, hv.sup]

/-! ### Baskets -/

structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i

namespace Basket

variable {I : Type} [Fintype I] (b : Basket S m I)

def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i

def pack (p : I → ℕ) : Obj S := ∏ i, b.letter i ^ p i

lemma pack_zero : b.pack 0 = 1 := by simp [pack]
lemma cost_zero : b.cost 0 = 0 := by simp [cost]

lemma pack_add (p q) : b.pack (p + q) = b.pack p * b.pack q := by
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma pack_scale (p : I → ℕ) (k : ℕ) :
    b.pack (fun i => p i * k) = b.pack p ^ k := by
  simp only [pack, pow_mul, Finset.prod_pow]

lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma pack_allowed (p) : (b.pack p).Allowed m :=
  Obj.allowed_prod _ fun i => (b.allowed i).pow _

lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le

lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)

lemma pack_dvd {p q} (h : p ≤ q) : b.pack p ∣ b.pack q :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}

/-- One kind of letter. -/
lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    b.letter i ^ k ∈ b.menu c := by
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]

lemma one_mem {c : ℝ} (hc : 0 ≤ c) : 1 ∈ b.menu c :=
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩

lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩

lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    x * y ∈ b.menu (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩

lemma menu_pow (c : ℝ) (k : ℕ) : b.menu c ^ k ⊆ b.menu (k * c) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy

lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)

/-- Each multiplicity is linear in the budget. -/
lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp

lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))

def traj : Traj S m where
  atN n := b.menu n
  nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
  allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
  bound := by
    obtain ⟨C, hC⟩ := b.counts_bounded
    choose k hk using fun i => (b.letter i).exists_bounded
    refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
    rintro n _ ⟨p, hp, rfl⟩
    rw [Finset.sum_mul]
    exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hC n p hp i))

lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl

def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos

/-! #### Stability -/

variable [Fintype S] [Nonempty S]

/-! #### Basket prices -/

variable {v : Traj S m → ℝ}

omit [Fintype S] [Nonempty S] in
lemma price_pack_le (hv : IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

omit [Fintype S] [Nonempty S] in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le

omit [Fintype S] [Nonempty S] in
/-- Basket price is at most a nonnegative bound on the price-to-weight ratio of
each letter.

We compare basket powers with a *finite* join of rays: at length n we round up to
multiplicities that are multiples of n; with k copies of the basket to start with,
the relative cost overhead can be made arbitrarily small. -/
lemma price_le (hv : IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)

end Basket

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_WireGeometry_LogPrice
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry interface: deriving the laws from prices -/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- Log prices at finitely many sites. Values on zero tensors don't matter. -/
structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty

class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

/-- The price of a binary wire. -/
def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)

variable {v : Traj S m → ℝ}

lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

omit [Nonempty S] in
/-- Sum labels differing by permutations or more generally layout isomorphisms.
The representative index i need not satisfy P; P may even be empty. -/
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, if_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply ite_eq_right
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]

def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos

def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b

lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)

section Strict

variable {w : Traj S .strict → ℝ}

open Classical in
def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0

omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dite_eq_left h

omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])

end Strict

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A non-tree modular price and conclusion of block obstruction

If all modular prices satisfy the tree four-point condition, basket comparison
gives a modular transaction for resolving a crossing into planar wires on a square.
This contradicts the diagonal obstruction. We check the exact interface here,
including coefficient magnitude and reality.

This completes the implication from the metric and diagonal inputs to
the block obstruction, as an assembly step at the end.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open WireGeometry Diagonal Crossing Filter

abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))

abbrev cross := pair 0 2 1 3
abbrev horiz := pair 0 1 2 3
abbrev vert := pair 1 2 0 3

lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)

def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos

abbrev boundary (u v) := (horiz u).prod (vert v)

/-! ### Real tables from a complex dyadic contraction -/

variable {u v w : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))

abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))

def amount (t : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)

end Square

open WireGeometry Diagonal

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev W (X : Type) := wire X ℂ
abbrev wl {S : Type} := @Layout.wire S

variable {X Y R R' : Type}

def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type} (P : LogPrice S)

def Charge [Finite X] (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  T ≠ 0 → P.val L T ≤ p

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

end Cut

/-! ## Splitting a moving leg

We now aim at joint convexity. Given a tensor with two movable legs,
we use the unbalanced decomposition to split the first one, relative
to a chosen pair of sites a,b. Specifically, we view that leg as
attached to an output leg by an identity wire, take a power, add a large
auxiliary wire between a and b, and apply the decomposition to this
pair of wires.

A summand has high price (for any chosen target placement). Each
summand has upper bounds when placing the output along [a,b]. After
accounting for auxiliary wire cost:

* It costs no more than the parent at the same position, since the
  replacement can be done right there.
* The plus summand costs at most the parent's cost with first leg at
  b, plus cut size excess (over the auxiliary wire size) times distance
  from b. Indeed the cut separates output (and auxiliary a) from input
  (and auxiliary b). The other summand satisfies the bound with a,b
  reversed.

Thus we get a new landscape of two-leg placement costs with **one**
of two shifted bounds. We allow affine rescaling throughout.
-/

variable {Z I : Type}
abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)

/-- f is an affine rescaling of a two-leg cost. -/
def Landscape (f : S → S → ℝ) : Prop :=
  ∃ (X Z I : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype I)
    (L : Layout S I) (T : X × Z × I → ℂ) (k b : ℝ),
    T ≠ 0 ∧ 0 < k ∧ ∀ x y, P.val (placed X Z L x y) T = k * f x y + b

variable {P} {f : S → S → ℝ}

variable (P)

/-- Bounds for the new cost g, comparing back to f.
c is the shift, including error. -/
def PullTo (a b : S) (f g : S → S → ℝ) (c : ℝ) : Prop :=
  ∀ {x : S} {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 → Between P.d a b x t → ∀ y,
    g x y ≤ f x y ∧ g x y ≤ f b y + (1-t)*c

/-- Goal of splitting, with chosen target placement x,y. -/
def SplitGoal (f : S → S → ℝ) (a b x y : S) (c ε : ℝ) : Prop :=
  ∃ g, P.Landscape g ∧ f x y ≤ g x y + ε ∧
    (P.PullTo a b f g (c+ε) ∨ P.PullTo b a f g (-c+ε))

/-! ## Coupling two moves

First split to interpolate one leg by balancing both outcomes at the
usual interpolated value. Then we start with the bound obtained by
independent moves and bootstrap it to synchronized moves. This avoids
compactness/exposure arguments about low-discrepancy tensors. In fact
any universal coupling bound bootstraps to one with both off-diagonal
masses halved: apply the bound to the landscape from another split. One
of the off-diagonal outcomes can be charged to a diagonal one (plus the
shift), and we can set the shift to equalize.
-/

open Set

end LogPrice

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Torsion_ZHat
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace ZHat
open Function Topology Filter

instance instCharZero : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end


