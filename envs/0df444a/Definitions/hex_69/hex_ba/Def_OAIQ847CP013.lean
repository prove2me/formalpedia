-- Prove2me | Definitions.hex_69.hex_ba.Def_OAIQ847CP013
-- name    : OAIQ847CP013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:21:34.57776+00:00
-- url     : https://prove2.me/theorems/69ba2174-1fc6-53fb-81d8-4c0bee4cbe3d
-- title:
--   Definitions bundle OAIQ847CP013 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1299 declarations of OpenAI's Lean: 1184 definitions, 17 inductive types or structures, 3 instances and 95 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Active.Goal`, `OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Active.jet`, `OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Active.lowObs`, `OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Harness.dress`, `OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Walk.part`, `OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Walk.score`, `OAI.NumberTheory.Transcendence.CurvePeriods.Descent.atomSet`, `OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Apt`, `OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Grade`, `OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Tame`, `OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Diagonal.Bound`, `OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Diagonal.vanish`, `OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Triple.flow`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1005`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1039`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1042`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1043`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1045`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1077`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1078`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1081`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1082`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1111`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1113`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1124`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1125`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1130`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1150`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1154`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1161`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_117`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1209`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1210`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_122`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1226`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1240`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1264`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1292`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1325`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_430_1_1333` and 1161 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_CurvePeriods_Boost_Transfer`, `Transcendence_CurvePeriods_Descent_Engine`, `Transcendence_CurvePeriods_Descent_Harness`, `Transcendence_CurvePeriods_Descent_Walk`, `Transcendence_CurvePeriods_Loop_Endpoint`, `Transcendence_CurvePeriods_Loop_Representation`, `Transcendence_CurvePeriods_Seed_Block`, `Transcendence_CurvePeriods_Seed_Interpolation`, `Transcendence_Exponential_ME_Estimates`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_GrammarSpec`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Diagonal_SeparatorBlock`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Dual_LaurentSpec`, `Transcendence_Tensor_Dual_Spec`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Price_Sums`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_AmplifyPrice`, `Transcendence_Tensor_Robust_Final`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Spec`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Tropical_Block`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_WireGeometry_Crossing`.
--
--   **Imports.** It imports the bundles `OAIQ847CP005`, `OAIQ847CP006`, `OAIQ847CP007` and `OAIQ847CP008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP019` and `OAIQ847CP020`; the statements `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy_q847` and `OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled_q847`; the proofs of `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled_q847` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy_q847`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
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
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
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
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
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
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Basic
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
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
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
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Maps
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
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Matrix
import Definitions.hex_b6.hex_9c.Def_OAIQ847CP005
import Definitions.hex_05.hex_f0.Def_OAIQ847CP006
import Definitions.hex_f3.hex_26.Def_OAIQ847CP007
import Definitions.hex_76.hex_5c.Def_OAIQ847CP008

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace Active

variable (s : Active D hi lo R p X e d G k)
include s

omit s in
def Goal (_s : Active D hi lo R p X e d G k)
    (model : InfinitePlace K × S → (I → Poly L) → Prop)
    (f : (Fin k → I) → ℤ) (j : ℕ) : Prop :=
  ∃ t Y E' j' β',
    model t (fun z => pump e (fun _ => D.Low lo t) (Y z)) ∧
    coeff β' (splitDot f j' Y E') ≠ 0 ∧
    (j' : ℝ) ≤ j + k / (m L : ℝ) ∧
    SameGrade e d β' ∧
    charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * G

omit s in
def jet (_s : Active D hi lo R p X e d G k) : Poly L →ₗ[ℂ] ℂ :=
  observe e (fun l => (X l).map (i.embedding D.star)) d

omit s in
def lowObs (_s : Active D hi lo R p X e d G k)
    (t : InfinitePlace K × S) (b : Vars L →₀ ℕ) : Poly L →ₗ[ℂ] ℂ :=
  observe e (fun _ => (D.Low lo t)⁻¹) b

end Active

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Walk
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration of loads

This is the potential descent of §i11 of paper 6. We state the impossibility
of any walk game with the following properties:

* Initial state (a monomial of bounded total mass).
* From each state, one can name a divisor (the result of stripping
  parameter dependence). It still has many heavy lanes.
* For any selection of n of those heavy lanes, there is a successor
  state, obtained from the divisor by rearranging the monomial within
  the selected lanes. It must satisfy a bias condition.
* We require these moves only within a bounded depth; with the scales
  used, that is already enough for a contradiction.

The `Walk` below uses predicates on monomials, so a state may
implicitly record additional information.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace Filter Topology
open Real (log)

variable {L : ℕ}

namespace Walk

/-! ### Strict loss under biased redistribution

A weighted log tangent inequality. Suppose before redistribution
all the numbers c+x are between exp(−δ) M and M, with x ≥ c.
The redistributed y satisfies ⟨w, y⟩ ≤ 0 for a fixed slope vector w
of strictly positive sum. We sum the inequality
`log((c+y)/M) ≤ (1+tw)(c+y)/M − 1 − log(1+tw)`.
In aggregate the linear y term costs ≤ its value for w=0;
the linear c term costs at most t/2 times the sum of w; and
the last logarithmic discount saves more than that.
-/

variable {n S : Type} [Fintype n]

/-! ### Bucket selection -/

/-! ### Potential and its bounds -/

def part (p : Pace L) (k : ℕ) (α : Mono L) (l : Lane L) : ℝ :=
  log (threshold p k + laneMass p.w α l) - log (threshold p k)

variable {p : Pace L} {k : ℕ} {α : Mono L}

def score (p : Pace L) (k : ℕ) (α : Mono L) : ℝ := ∑ l, part p k α l

end Walk

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- No discounted approximations with small ℓ¹ error and expensive
but highly divisible residual.

The archimedean tolerance shrinks exponentially in the tensor power `n`.
`Z` pays a denominator cost of `u` bits per copy but is cheaper by `g` per
copy. `D` allows overhead `h` per copy, but with divisibility by `v` bits per
copy. The hypothesis says even after paying that overhead on just enough
copies to offset the denominators, the total price would still have a
strict discount. -/
class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹

end OAI.NumberTheory.Transcendence.Tensor
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

/-! ## Wires -/

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Sums
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- Arithmetic price obstruction, assembly node. Estimates use bits. -/
class Multiplicity : Prop where
  /-- Existence of a small integral separator for cheap atoms. Price is measured
  after the lift, if any. See also `exists_sep` for identity lift. -/
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : EntryLift I X} {Y : I → ℤ} {w : ℝ}
      (hY : IsTarget L (E.act fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, TP L (E.act T) (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (fun T => TP L (E.act T)) B (w-g) a →
        Atom (fun T => TP L (E.act T)) B (w+d) b → PairVanishes f θ a b

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Engine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent engine

Assuming the input of the key obstruction and an abstract descent
engine (motivated by §i11–12), we use the arithmetic multiplicity
obstruction to select a probe and the boost to touch off a contradictory
walk.

We also include lemmas for tracking size and integrality of polynomial
constructions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial Tensor.Dual
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L} {P : Type}

/-! ## Tiny objects -/

export Whole (whole)

/-! ## Probe -/

open Shape (Fits Price Full)
variable {O : Shape}

def atomSet (L : ℕ) (O : Shape) (b c : ℝ) : Set (O.Idx → ℂ) :=
  {v | ∃ t, Atom (Price L) b c t ∧ v = (algebraMap qbar ℂ) ∘ t}

open Filter

/-! ## The abstract engine -/

open Arith NumberField

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Harness
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {next : (O.Idx → Pol L) → Prop}
  {X : I.Idx → Pol L}
  {F : J.Idx → ℂ}
  {f d : ℝ}

section
variable (F) (g : (I.prod J).Param O → P) (r : O.Idx → MvPolynomial P ℂ)

/-- The universal maker family. -/
def dress (Y : I.Idx → Pol L) (z : O.Idx) : Parametric L P :=
  map C (r z) + ∑ i, map C (weight F g z i) * C (Y i)

end

end Harness

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Representation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The polynomial representation used for the loop gate

The clock representation for a family of matrices, one per sample. We
need two universal integral polynomial matrices:

1. for one matrix per sample; for endpoint frame bounds;
2. for one primitive matrix repeated and embedded; to test the arc property.

The log-norm and degree bounds work uniformly for the two.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R S : Type} [CommSemiring R] [CommSemiring S]
variable (k : Clock I C Y)

variable {d : ℕ} {k}

/-! ## Clearing a frame -/

section FramePay
open PowerSeries

variable (k) (m : ℕ) [DecidableEq I]

def Grade (d : qbar) (n : ℕ) (z : PowerSeries qbar) : Prop :=
  ∀ j, IsIntegral ℤ (d^n * coeff j z)

end FramePay

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Endpoint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tuning at the endpoints

We will modify both endpoint jet frames from the sandwich. First lift
the endpoint series matrix by the repetition, and only retain it
exactly up to order `retain` (different at each sample). This keeps
the denominator manageable through the clock representation, while
extending the series by arbitrary integral coefficients. We tune all
higher coefficients to approximate the originals **arbitrarily well**
in one complex embedding; their conjugate sizes don't grow with the
precision, thanks to unrestricted field degree.

The resulting patch:

* costs little in denominator;
* tends to the intended jet matrix at high, as tuning improves;
* at every embedding is obtained from that jet matrix by multiplication
on either side by a correction matrix; this has controlled size, and
its blocks on clocks are filtered.

Cf. paper 6 §i26. Here we tune directly on the underlying series entries.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


open Topology MatrixApprox

variable {ι Y : Type} [Fintype ι] [Fintype Y] [DecidableEq ι] [DecidableEq Y]
variable {t : Transition ι} {h : Hol ι} {a : ι → ℕ} {b : Y → ℕ}
variable {L c n : ℕ} {p : Pace L} {q : ℝ}

open PowerSeries

omit [Fintype Y] [DecidableEq Y] in
def Tame (q : ℝ) (H : Matrix Y Y (PowerSeries qbar)) : Prop :=
  ∀ (σ : qbar →+* ℂ) x y n, ‖σ (coeff n (H x y))‖ ≤ exp (q + q * n)

structure Apt (q : ℝ) (c : ℕ) (H : Hol Y) : Prop where
  tame : Tame q H.val
  inv : Tame q (H⁻¹).val
  initial (s : ℕ) : ∃ d, Den (c * (s:ℝ) + 1) d ∧
    ∀ x y n, n < s → IsIntegral ℤ (d * coeff n (H.val x y))

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Block
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting derivative clocks

A tropical approach to extracting copy labels, for the seed's
initial-stage degeneration (P6 §i9).

A shifted divided derivative here is
`u^e ∂^[h+e]`; the argument is applied after the seed has been shown
to simulate a family of such operators. On a long clock the operator is
supported on a single diagonal. Put convex quadratic weights on the
input/output legs (one negated) so the total weight peaks near a chosen
diagonal entry. Using a few consecutive orders e, isolate that entry
from all its higher-weight competitors by a binomial identity.

Ultimately, via a degeneration to a face, this gives **blocks**:
inside a block any matrix unit can be selected. We target a tensor with three labels:
the block repeated at A,B,C; and two within-block indices (the column
sent from A to B, the row sent from B to C).

The isolation here is only used to certify degenerations.
There is no need for the choices to respect height, parametric
complexity or rationality bounds. We'll exploit these choices by
price *obstruction*, without ever storing them for later use.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Shape

/-! ## The cutting identity -/

/-! ## Blocks -/

/-! ## Simultaneous cuts -/

/-! ## Passing a triple label through a triple label

A catalyst inequality connecting three-way and two-way labels. Here
we use the term catalyst simply for a resource spent in obtaining a
clean target; it need not be restored.
-/

namespace Triple

variable (M K : Type) [Fintype M] [Fintype K]

open OAI.NumberTheory.Transcendence.Tensor (bits)

def flow {n : ℕ} (g : Fin n → ℂ) (x : (freightShape (Fin n) Unit (Fin n)).Idx) : ℂ :=
  if x.2.1 = x.2.2.1.1 then pascal (g x.2.1) x.2.2.2.2 x.1 else 0

open Filter Topology

end Triple

open OAI.NumberTheory.Transcendence.Tensor (bits )

/-! ## Block valuation -/

/-! ## Unpacking a bundle

Relating the beginning obligation for a bundle to the one for
its slow clocks. -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Interpolation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {D J : Fin m → ℕ}

def vanish (p : ℕ) (J : Fin m → ℕ) {D : Fin m → ℕ}
    (f : Monos D → ℤ) (n : ℕ) : Prop :=
  ∀ t : ℕ, t < p^m → ∀ j, (∀ i, j i < J i) →
    (p : ℤ)^n ∣ boxJet (fun _ => t) j f

/-- Crude precision loss budget. -/
def Bound (p : ℕ) (D J : Fin m → ℕ) : Prop :=
  ∀ n (f : Monos D → ℤ), vanish p J f ((∑ i, D i) + n) →
    ∀ a, (p : ℤ)^n ∣ f a

end Diagonal

/-! ## Interpolation over ℂ -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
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

@[reducible] noncomputable def ec60404_430_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164) ec60404_430_1_78

@[reducible] noncomputable def ec60404_430_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_430_1_74

@[reducible] noncomputable def ec60404_430_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec60404_430_1_61

@[reducible] noncomputable def ec60404_430_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_430_1_20

@[reducible] noncomputable def ec60404_430_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_430_1_91

@[reducible] noncomputable def ec60404_430_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335544484) ec60404_430_1_105

@[reducible] noncomputable def ec60404_430_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 373293136) ec60404_430_1_146

@[reducible] noncomputable def ec60404_430_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_430_1_129

@[reducible] noncomputable def ec60404_430_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_430_1_136

@[reducible] noncomputable def ec60404_430_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503316644) ec60404_430_1_115

@[reducible] noncomputable def ec60404_430_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_430_1_148

@[reducible] noncomputable def ec60404_430_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_430_1_109

@[reducible] noncomputable def ec60404_430_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_430_1_137

@[reducible] noncomputable def ec60404_430_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_430_1_119

@[reducible] noncomputable def ec60404_430_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777220) ec60404_430_1_165

@[reducible] noncomputable def ec60404_430_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3780) ec60404_430_1_142

@[reducible] noncomputable def ec60404_430_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_430_1_130

@[reducible] noncomputable def ec60404_430_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_430_1_151

@[reducible] noncomputable def ec60404_430_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72351784) ec60404_430_1_118

@[reducible] noncomputable def ec60404_430_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_430_1_242

@[reducible] noncomputable def ec60404_430_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 723530640) ec60404_430_1_223

@[reducible] noncomputable def ec60404_430_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_430_1_219

@[reducible] noncomputable def ec60404_430_1_849 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec60404_430_1_109 ec60404_430_1_742

@[reducible] noncomputable def ec60404_430_1_936 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_233 ec60404_430_1_837

@[reducible] noncomputable def ec60404_430_1_988 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_969

@[reducible] noncomputable def ec60404_430_1_1005 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_233 ec60404_430_1_895

@[reducible] noncomputable def ec60404_430_1_1039 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_233 ec60404_430_1_940

@[reducible] noncomputable def ec60404_430_1_1042 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_430_1_266 ec60404_430_1_908

@[reducible] noncomputable def ec60404_430_1_1043 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec60404_430_1_238 ec60404_430_1_914

@[reducible] noncomputable def ec60404_430_1_1045 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_233 ec60404_430_1_938

@[reducible] noncomputable def ec60404_430_1_1077 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_430_1_280 ec60404_430_1_951

@[reducible] noncomputable def ec60404_430_1_1078 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec60404_430_1_265 ec60404_430_1_935

@[reducible] noncomputable def ec60404_430_1_1081 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec60404_430_1_261 ec60404_430_1_944

@[reducible] noncomputable def ec60404_430_1_1082 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3780) ec60404_430_1_270 ec60404_430_1_953

@[reducible] noncomputable def ec60404_430_1_1111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2971056094284912660724285184000) ec60404_430_1_1053

@[reducible] noncomputable def ec60404_430_1_1113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_281 ec60404_430_1_1007

@[reducible] noncomputable def ec60404_430_1_1124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16777220) ec60404_430_1_267 ec60404_430_1_972

@[reducible] noncomputable def ec60404_430_1_1125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_225 ec60404_430_1_995

@[reducible] noncomputable def ec60404_430_1_1130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_225 ec60404_430_1_997

@[reducible] noncomputable def ec60404_430_1_1150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_430_1_122 ec60404_430_1_1024

@[reducible] noncomputable def ec60404_430_1_1154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_430_1_163 ec60404_430_1_1014

@[reducible] noncomputable def ec60404_430_1_1161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_430_1_159 ec60404_430_1_1029

@[reducible] noncomputable def ec60404_430_1_1209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925835019891600) ec60404_430_1_1196

@[reducible] noncomputable def ec60404_430_1_1210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1192

@[reducible] noncomputable def ec60404_430_1_1226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 373293136) ec60404_430_1_229 ec60404_430_1_1132

@[reducible] noncomputable def ec60404_430_1_1240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15833498624) ec60404_430_1_243 ec60404_430_1_1119

@[reducible] noncomputable def ec60404_430_1_1264 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_233 ec60404_430_1_1184

@[reducible] noncomputable def ec60404_430_1_1292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec60404_430_1_448 ec60404_430_1_1157

@[reducible] noncomputable def ec60404_430_1_1325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_361 ec60404_430_1_1198

@[reducible] noncomputable def ec60404_430_1_1333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_361 ec60404_430_1_1200

@[reducible] noncomputable def ec60404_430_1_1334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec60404_430_1_251 ec60404_430_1_1199

@[reducible] noncomputable def ec60404_430_1_1336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec60404_430_1_155 ec60404_430_1_1232

@[reducible] noncomputable def ec60404_430_1_1356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270216149448786028) ec60404_430_1_1319

@[reducible] noncomputable def ec60404_430_1_1363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1351

@[reducible] noncomputable def ec60404_430_1_1475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_430_1_279 ec60404_430_1_1382

@[reducible] noncomputable def ec60404_430_1_1536 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_430_1_233 ec60404_430_1_1478

@[reducible] noncomputable def ec60404_430_1_1641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1621

@[reducible] noncomputable def ec60404_430_1_1690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1678

@[reducible] noncomputable def ec60404_430_1_2945 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_233 (ec60404_430_1_2936 z)

@[reducible] noncomputable def ec60404_430_1_2971 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 576555600) ec60404_430_1_364 (ec60404_430_1_2937 z)

@[reducible] noncomputable def ec60404_430_1_2976 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 723530640) ec60404_430_1_382 (ec60404_430_1_2930 z)

@[reducible] noncomputable def ec60404_430_1_2978 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72351784) ec60404_430_1_284 (ec60404_430_1_2935 z)

@[reducible] noncomputable def ec60404_430_1_3008 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec60404_430_1_88 (ec60404_430_1_2951 z)

@[reducible] noncomputable def ec60404_430_1_3020 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_236 (ec60404_430_1_3012 z)

@[reducible] noncomputable def ec60404_430_1_3035 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_353 (ec60404_430_1_3028 z)

@[reducible] noncomputable def ec60404_430_1_3042 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_236 (ec60404_430_1_3033 z)

@[reducible] noncomputable def ec60404_430_1_3052 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503316644) ec60404_430_1_250 (ec60404_430_1_3018 z)

@[reducible] noncomputable def ec60404_430_1_3054 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 335544484) ec60404_430_1_206 (ec60404_430_1_3014 z)

@[reducible] noncomputable def ec60404_430_1_3070 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_281 (ec60404_430_1_3044 z)

@[reducible] noncomputable def ec60404_430_1_3072 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164) ec60404_430_1_117 (ec60404_430_1_3026 z)

@[reducible] noncomputable def ec60404_430_1_3073 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_370 (ec60404_430_1_3047 z)

@[reducible] noncomputable def ec60404_430_1_3103 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_281 (ec60404_430_1_3078 z)

@[reducible] noncomputable def ec60404_430_1_3104 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_281 (ec60404_430_1_3058 z)

@[reducible] noncomputable def ec60404_430_1_3105 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_281 (ec60404_430_1_3079 z)

@[reducible] noncomputable def ec60404_430_1_3116 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_353 (ec60404_430_1_3108 z)

@[reducible] noncomputable def ec60404_430_1_3130 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec60404_430_1_129 (ec60404_430_1_3119 z)

@[reducible] noncomputable def ec60404_430_1_3136 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_236 (ec60404_430_1_3132 z)

@[reducible] noncomputable def ec60404_430_1_3148 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_370 (ec60404_430_1_3145 z)

@[reducible] noncomputable def ec60404_430_1_3177 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_430_1_233 (ec60404_430_1_3167 z)

@[reducible] noncomputable def ec60404_430_1_3258 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2971056094284912660724285184000) ec60404_430_1_1111 (ec60404_430_1_3256 z)

@[reducible] noncomputable def ec60404_430_1_3711 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851670039762000) ec60404_430_1_988 (ec60404_430_1_3706 z m)

@[reducible] noncomputable def ec60404_430_1_3775 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 697704986845303179768523464784826800) ec60404_430_1_1210 (ec60404_430_1_3769 z m)

@[reducible] noncomputable def ec60404_430_1_3781 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8279279600162254836963643761093509080) ec60404_430_1_1363 (ec60404_430_1_3770 z m)

@[reducible] noncomputable def ec60404_430_1_3815 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925835019891600) ec60404_430_1_1209 (ec60404_430_1_3812 z m)

@[reducible] noncomputable def ec60404_430_1_3846 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 270216149448786028) ec60404_430_1_1356 (ec60404_430_1_3843 z m)

@[reducible] noncomputable def ec60404_430_1_3915 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15692993790894962209827932092039277696054378205247018578798400) ec60404_430_1_1641 (ec60404_430_1_3911 z m)

@[reducible] noncomputable def ec60404_430_1_3938 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17997977972627700852589071912629453675412596401713369602222192679662387200) ec60404_430_1_1690 (ec60404_430_1_3935 z m)

@[reducible] noncomputable def ec60404_430_1_5233 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_812) :=
  fun (z m : Nat) ↦ ec60404_430_1_3656 z m

@[reducible] noncomputable def ec60404_430_1_5249 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_430_1_3711 z m

@[reducible] noncomputable def ec60404_430_1_5256 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851670039762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851670039762000) ec60404_430_1_762) :=
  fun (z m : Nat) ↦ ec60404_430_1_3628 z m

@[reducible] noncomputable def ec60404_825_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25659969722222366047602140) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309384) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284705186816) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819305218248) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309484) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83597793205420036) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826133807176351748) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819416629348) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322795163848) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_79 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1007272136) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313624) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520328) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439752) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_107 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611652267614343790604) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_129 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1275605549060) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322906574948) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_135 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309284) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229288237016041919768) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364212551020393189343232) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779105068) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4326193151357485156) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4430683039651070168) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1514144000) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_193 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66012580151396) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290369243686572520636420) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_205 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19464456) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520428) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439780) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779104968) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361310084) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779109268) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860436) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313612) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_825_1_61

@[reducible] noncomputable def ec60404_825_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290369243686572520636420) ec60404_825_1_196

@[reducible] noncomputable def ec60404_825_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_825_1_48

@[reducible] noncomputable def ec60404_825_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_159

@[reducible] noncomputable def ec60404_825_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_60

@[reducible] noncomputable def ec60404_825_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_825_1_96

@[reducible] noncomputable def ec60404_825_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1007272136) ec60404_825_1_81

@[reducible] noncomputable def ec60404_825_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779105068) ec60404_825_1_165

@[reducible] noncomputable def ec60404_825_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_101

@[reducible] noncomputable def ec60404_825_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_124

@[reducible] noncomputable def ec60404_825_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_825_1_58

@[reducible] noncomputable def ec60404_825_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611652267614343790604) ec60404_825_1_116

@[reducible] noncomputable def ec60404_825_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4430683039651070168) ec60404_825_1_177

@[reducible] noncomputable def ec60404_825_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4326193151357485156) ec60404_825_1_167

@[reducible] noncomputable def ec60404_825_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_825_1_245

@[reducible] noncomputable def ec60404_825_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313612) ec60404_825_1_248

@[reducible] noncomputable def ec60404_825_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19464456) ec60404_825_1_208

@[reducible] noncomputable def ec60404_825_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_238

@[reducible] noncomputable def ec60404_825_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec60404_825_1_179

@[reducible] noncomputable def ec60404_825_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec60404_825_1_148

@[reducible] noncomputable def ec60404_825_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_155

@[reducible] noncomputable def ec60404_825_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_84

@[reducible] noncomputable def ec60404_825_1_305 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) ec60404_825_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_825_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232008) ec60404_825_1_6

@[reducible] noncomputable def ec60404_825_1_306 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309384) ec60404_825_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309384) ec60404_825_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309384) ec60404_825_1_7

@[reducible] noncomputable def ec60404_825_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_825_1_108

@[reducible] noncomputable def ec60404_825_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1514144000) ec60404_825_1_191

@[reducible] noncomputable def ec60404_825_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_825_1_142

@[reducible] noncomputable def ec60404_825_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_825_1_103

@[reducible] noncomputable def ec60404_825_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_825_1_203

@[reducible] noncomputable def ec60404_825_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_3

@[reducible] noncomputable def ec60404_825_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_825_1_123

@[reducible] noncomputable def ec60404_825_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_122

@[reducible] noncomputable def ec60404_825_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_825_1_102

@[reducible] noncomputable def ec60404_825_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_825_1_97

@[reducible] noncomputable def ec60404_825_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83597793205420036) ec60404_825_1_65

@[reducible] noncomputable def ec60404_825_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_77

@[reducible] noncomputable def ec60404_825_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_69

@[reducible] noncomputable def ec60404_825_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_825_1_59

@[reducible] noncomputable def ec60404_825_1_330 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) ec60404_825_1_49

@[reducible] noncomputable def ec60404_825_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309484) ec60404_825_1_50

@[reducible] noncomputable def ec60404_825_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_825_1_218

@[reducible] noncomputable def ec60404_825_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_62

@[reducible] noncomputable def ec60404_825_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_825_1_247

@[reducible] noncomputable def ec60404_825_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_54

@[reducible] noncomputable def ec60404_825_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) ec60404_825_1_226

@[reducible] noncomputable def ec60404_825_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_825_1_6

@[reducible] noncomputable def ec60404_825_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309384) ec60404_825_1_7

@[reducible] noncomputable def ec60404_825_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819305218248) ec60404_825_1_41

@[reducible] noncomputable def ec60404_825_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_166

@[reducible] noncomputable def ec60404_825_1_347 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_825_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_825_1_101

@[reducible] noncomputable def ec60404_825_1_348 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_825_1_93

@[reducible] noncomputable def ec60404_825_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) ec60404_825_1_170

@[reducible] noncomputable def ec60404_825_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) ec60404_825_1_198

@[reducible] noncomputable def ec60404_825_1_352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_825_1_127

@[reducible] noncomputable def ec60404_825_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_202

@[reducible] noncomputable def ec60404_825_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_825_1_144

@[reducible] noncomputable def ec60404_825_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93

@[reducible] noncomputable def ec60404_825_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) ec60404_825_1_188

@[reducible] noncomputable def ec60404_825_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_825_1_120

@[reducible] noncomputable def ec60404_825_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113

@[reducible] noncomputable def ec60404_825_1_361 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_825_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec60404_825_1_113

@[reducible] noncomputable def ec60404_825_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819416629348) ec60404_825_1_74

@[reducible] noncomputable def ec60404_825_1_364 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec60404_825_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_232) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec60404_825_1_232

@[reducible] noncomputable def ec60404_825_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779104968) ec60404_825_1_229

@[reducible] noncomputable def ec60404_825_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_825_1_100

@[reducible] noncomputable def ec60404_825_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_825_1_227

@[reducible] noncomputable def ec60404_825_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25659969722222366047602140) ec60404_825_1_4

@[reducible] noncomputable def ec60404_825_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_825_1_162

@[reducible] noncomputable def ec60404_825_1_373 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec60404_825_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_825_1_162) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec60404_825_1_162

@[reducible] noncomputable def ec60404_825_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec60404_825_1_66

@[reducible] noncomputable def ec60404_825_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_231

@[reducible] noncomputable def ec60404_825_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_244

@[reducible] noncomputable def ec60404_825_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_825_1_141

@[reducible] noncomputable def ec60404_825_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66012580151396) ec60404_825_1_195

@[reducible] noncomputable def ec60404_825_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229288237016041919768) ec60404_825_1_145

@[reducible] noncomputable def ec60404_825_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_825_1_161

@[reducible] noncomputable def ec60404_825_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_825_1_237

@[reducible] noncomputable def ec60404_825_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_187

@[reducible] noncomputable def ec60404_825_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313624) ec60404_825_1_82

@[reducible] noncomputable def ec60404_825_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439780) ec60404_825_1_219

@[reducible] noncomputable def ec60404_825_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_153

@[reducible] noncomputable def ec60404_825_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322795163848) ec60404_825_1_78

@[reducible] noncomputable def ec60404_825_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_75

@[reducible] noncomputable def ec60404_825_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_139

@[reducible] noncomputable def ec60404_825_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_232

@[reducible] noncomputable def ec60404_825_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_149

@[reducible] noncomputable def ec60404_825_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284705186816) ec60404_825_1_8

@[reducible] noncomputable def ec60404_825_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_235

@[reducible] noncomputable def ec60404_825_1_400 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_202 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_202) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_202

@[reducible] noncomputable def ec60404_825_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779109268) ec60404_825_1_241

@[reducible] noncomputable def ec60404_825_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_55

@[reducible] noncomputable def ec60404_825_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_825_1_68

@[reducible] noncomputable def ec60404_825_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1275605549060) ec60404_825_1_133

@[reducible] noncomputable def ec60404_825_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec60404_825_1_147

@[reducible] noncomputable def ec60404_825_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_164

@[reducible] noncomputable def ec60404_825_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_160

@[reducible] noncomputable def ec60404_825_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_214

@[reducible] noncomputable def ec60404_825_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_197

@[reducible] noncomputable def ec60404_825_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_825_1_243

@[reducible] noncomputable def ec60404_825_1_417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_825_1_132

@[reducible] noncomputable def ec60404_825_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_825_1_222

@[reducible] noncomputable def ec60404_825_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361310084) ec60404_825_1_239

@[reducible] noncomputable def ec60404_825_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_825_1_105

@[reducible] noncomputable def ec60404_825_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec60404_825_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec60404_825_1_186

@[reducible] noncomputable def ec60404_825_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439752) ec60404_825_1_106

@[reducible] noncomputable def ec60404_825_1_424 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec60404_825_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec60404_825_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec60404_825_1_66

@[reducible] noncomputable def ec60404_825_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322906574948) ec60404_825_1_134

@[reducible] noncomputable def ec60404_825_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_825_1_189

@[reducible] noncomputable def ec60404_825_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_204

@[reducible] noncomputable def ec60404_825_1_429 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec60404_825_1_243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_825_1_243) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec60404_825_1_243

@[reducible] noncomputable def ec60404_825_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_182

@[reducible] noncomputable def ec60404_825_1_454 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_262

@[reducible] noncomputable def ec60404_825_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_825_1_356

@[reducible] noncomputable def ec60404_825_1_507 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_353 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_353) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_353

@[reducible] noncomputable def ec60404_825_1_512 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_321

@[reducible] noncomputable def ec60404_825_1_513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19464456) ec60404_825_1_298

@[reducible] noncomputable def ec60404_825_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_353

@[reducible] noncomputable def ec60404_825_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_386

@[reducible] noncomputable def ec60404_825_1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_327

@[reducible] noncomputable def ec60404_825_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_825_1_360 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_825_1_360

@[reducible] noncomputable def ec60404_825_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) ec60404_825_1_351

@[reducible] noncomputable def ec60404_825_1_541 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) ec60404_825_1_328 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_825_1_328) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec60404_825_1_328

@[reducible] noncomputable def ec60404_825_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_428

@[reducible] noncomputable def ec60404_825_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_399

@[reducible] noncomputable def ec60404_825_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_825_1_317

@[reducible] noncomputable def ec60404_825_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_304

@[reducible] noncomputable def ec60404_825_1_555 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_825_1_296

@[reducible] noncomputable def ec60404_825_1_563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_395

@[reducible] noncomputable def ec60404_825_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356

@[reducible] noncomputable def ec60404_825_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_409

@[reducible] noncomputable def ec60404_825_1_585 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_825_1_366

@[reducible] noncomputable def ec60404_825_1_588 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec60404_825_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_395) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec60404_825_1_395

@[reducible] noncomputable def ec60404_825_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_344

@[reducible] noncomputable def ec60404_825_1_597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_333

@[reducible] noncomputable def ec60404_825_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_825_1_328

@[reducible] noncomputable def ec60404_825_1_607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_376

@[reducible] noncomputable def ec60404_825_1_609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_825_1_379

@[reducible] noncomputable def ec60404_825_1_611 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_299

@[reducible] noncomputable def ec60404_825_1_617 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec60404_825_1_372 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_825_1_372

@[reducible] noncomputable def ec60404_825_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_825_1_415

@[reducible] noncomputable def ec60404_825_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_289

@[reducible] noncomputable def ec60404_825_1_624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_825_1_323

@[reducible] noncomputable def ec60404_825_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_405

@[reducible] noncomputable def ec60404_825_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec60404_825_1_374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec60404_825_1_374

@[reducible] noncomputable def ec60404_825_1_631 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_825_1_356

@[reducible] noncomputable def ec60404_825_1_639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_410

@[reducible] noncomputable def ec60404_825_1_640 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_411

@[reducible] noncomputable def ec60404_825_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_392

@[reducible] noncomputable def ec60404_825_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec60404_825_1_301

@[reducible] noncomputable def ec60404_825_1_650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_276

@[reducible] noncomputable def ec60404_825_1_651 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_277

@[reducible] noncomputable def ec60404_825_1_653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_326

@[reducible] noncomputable def ec60404_825_1_656 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_303

@[reducible] noncomputable def ec60404_825_1_659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_825_1_335

@[reducible] noncomputable def ec60404_825_1_663 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_825_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_289) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_825_1_289

@[reducible] noncomputable def ec60404_825_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_290

@[reducible] noncomputable def ec60404_825_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_825_1_420

@[reducible] noncomputable def ec60404_825_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_377

@[reducible] noncomputable def ec60404_825_1_867 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (dk : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_260 dk)

@[reducible] noncomputable def ec60404_825_1_870 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec60404_825_1_563 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_825_1_563

@[reducible] noncomputable def ec60404_825_1_872 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_572 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_825_1_572

@[reducible] noncomputable def ec60404_825_1_881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_522

@[reducible] noncomputable def ec60404_825_1_892 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_640

@[reducible] noncomputable def ec60404_825_1_915 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_549

@[reducible] noncomputable def ec60404_825_1_919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_628

@[reducible] noncomputable def ec60404_825_1_935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_548

@[reducible] noncomputable def ec60404_825_1_942 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) ec60404_825_1_532

@[reducible] noncomputable def ec60404_825_1_944 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_681

@[reducible] noncomputable def ec60404_825_1_955 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) ec60404_825_1_599 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec60404_825_1_599

@[reducible] noncomputable def ec60404_825_1_957 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_669

@[reducible] noncomputable def ec60404_825_1_1002 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_520

@[reducible] noncomputable def ec60404_825_1_1016 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_611

@[reducible] noncomputable def ec60404_825_1_1020 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) ec60404_825_1_262 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec60404_825_1_1032 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  ec60404_825_1_37 ec60404_825_1_261 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec60404_825_1_1040 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_639

@[reducible] noncomputable def ec60404_825_1_1042 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_825_1_622 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_825_1_622

@[reducible] noncomputable def ec60404_825_1_1051 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_825_1_107 ec60404_825_1_261 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_1055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_528

@[reducible] noncomputable def ec60404_825_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_642

@[reducible] noncomputable def ec60404_825_1_1067 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_520 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_520) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_520

@[reducible] noncomputable def ec60404_825_1_1095 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_554

@[reducible] noncomputable def ec60404_825_1_1104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec60404_825_1_261 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec60404_825_1_1154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1547413243010373634656043008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1547413243010373634656043008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1547413243010373634656043008) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1547413243010373634656043008))

@[reducible] noncomputable def ec60404_825_1_1155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 217055432))

@[reducible] noncomputable def ec60404_825_1_1156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79228162514264337597839048712400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79228162514264337597839048712400) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 79228162514264337597839048712400))

@[reducible] noncomputable def ec60404_825_1_1159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2322953949492580129439780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439780) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2322953949492580129439780) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2322953949492580129439780))

@[reducible] noncomputable def ec60404_825_1_1161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860456) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488761328042330780860456))

@[reducible] noncomputable def ec60404_825_1_1167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25991124373085475039166776713451876143222645206040070062380))

@[reducible] noncomputable def ec60404_825_1_1169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49808))

@[reducible] noncomputable def ec60404_825_1_1178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2170618320))

@[reducible] noncomputable def ec60404_825_1_1186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15026633901083322906574948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322906574948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15026633901083322906574948) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15026633901083322906574948))

@[reducible] noncomputable def ec60404_825_1_1187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 576555600))

@[reducible] noncomputable def ec60404_825_1_1196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611652267614343790604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611652267614343790604) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611652267614343790604) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23611652267614343790604))

@[reducible] noncomputable def ec60404_825_1_1198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 126764939130240978693626783334500))

@[reducible] noncomputable def ec60404_825_1_1205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232008) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232008))

@[reducible] noncomputable def ec60404_825_1_1209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec60404_825_1_205 ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec60404_825_1_1210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309384) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120213071208666582361309384))

@[reducible] noncomputable def ec60404_825_1_1211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908686700))

@[reducible] noncomputable def ec60404_825_1_1215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290369243686572520636420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290369243686572520636420) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290369243686572520636420) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290369243686572520636420))

@[reducible] noncomputable def ec60404_825_1_1216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232708))

@[reducible] noncomputable def ec60404_825_1_1217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15863723372244552636210190950131452491480846273341030500))

@[reducible] noncomputable def ec60404_825_1_1218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361310084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361310084) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361310084) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120213071208666582361310084))

@[reducible] noncomputable def ec60404_825_1_1220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec60404_825_1_1221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4430683039651070168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4430683039651070168) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4430683039651070168) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4430683039651070168))

@[reducible] noncomputable def ec60404_825_1_1225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2688187304232819305218248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819305218248) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2688187304232819305218248) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2688187304232819305218248))

@[reducible] noncomputable def ec60404_825_1_1226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_915

@[reducible] noncomputable def ec60404_825_1_1240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908692400))

@[reducible] noncomputable def ec60404_825_1_1241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1007272136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1007272136) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1007272136) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1007272136))

@[reducible] noncomputable def ec60404_825_1_1245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec60404_825_1_1249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284705186816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284705186816) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284705186816) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284705186816))

@[reducible] noncomputable def ec60404_825_1_1250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 519782828153278889401740860595118685386439456865617497310800))

@[reducible] noncomputable def ec60404_825_1_1251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5131993944444473209520428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5131993944444473209520428) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5131993944444473209520428))

@[reducible] noncomputable def ec60404_825_1_1252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5131993944444473209520328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520328) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5131993944444473209520328) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5131993944444473209520328))

@[reducible] noncomputable def ec60404_825_1_1256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_944

@[reducible] noncomputable def ec60404_825_1_1259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15863723372244549113750424457584277478031118704731750400))

@[reducible] noncomputable def ec60404_825_1_1261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec60404_825_1_1262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 932238250924572772))

@[reducible] noncomputable def ec60404_825_1_1265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259911243730854750391665691610191007752227268983535304707900))

@[reducible] noncomputable def ec60404_825_1_1267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec60404_825_1_1270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5718039430217118386340327138280228384137127468629472103532800))

@[reducible] noncomputable def ec60404_825_1_1272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1547413243010373634660499460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1547413243010373634660499460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1547413243010373634660499460) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1547413243010373634660499460))

@[reducible] noncomputable def ec60404_825_1_1274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_935

@[reducible] noncomputable def ec60404_825_1_1284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15833498624))

@[reducible] noncomputable def ec60404_825_1_1286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_919

@[reducible] noncomputable def ec60404_825_1_1287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec60404_825_1_115 ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_825_1_1290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1455501378520449377738075882033013360440899799555429881584800))

@[reducible] noncomputable def ec60404_825_1_1291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec60404_825_1_1293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142610684313612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142610684313612) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142610684313612))

@[reducible] noncomputable def ec60404_825_1_1294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec60404_825_1_1295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 760590239244355679476345149849700))

@[reducible] noncomputable def ec60404_825_1_1296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1062

@[reducible] noncomputable def ec60404_825_1_1297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14224938238052))

@[reducible] noncomputable def ec60404_825_1_1298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1934281311383406679634760800))

@[reducible] noncomputable def ec60404_825_1_1300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 77973373119256425117500330140355628429667935618120210186720))

@[reducible] noncomputable def ec60404_825_1_1301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364212551020393189343232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364212551020393189343232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364212551020393189343232) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 364212551020393189343232))

@[reducible] noncomputable def ec60404_825_1_1302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29046920275541477807421306217154341438895551410976))

@[reducible] noncomputable def ec60404_825_1_1303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51982248746170950078333553426903752286445290412080134881520))

@[reducible] noncomputable def ec60404_825_1_1304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1055

@[reducible] noncomputable def ec60404_825_1_1309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_825_1_107 ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_1317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309284) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120213071208666582361309284))

@[reducible] noncomputable def ec60404_825_1_1319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 229288237016041919768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229288237016041919768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 229288237016041919768) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 229288237016041919768))

@[reducible] noncomputable def ec60404_825_1_1320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11805826133807176351748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826133807176351748) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11805826133807176351748) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11805826133807176351748))

@[reducible] noncomputable def ec60404_825_1_1321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860436) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860436) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860436) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488761328042330780860436))

@[reducible] noncomputable def ec60404_825_1_1325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83597793205420036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83597793205420036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83597793205420036) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83597793205420036))

@[reducible] noncomputable def ec60404_825_1_1327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37289530032526462980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37289530032526462980) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37289530032526462980))

@[reducible] noncomputable def ec60404_825_1_1339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_825_1_143 ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_825_1_1343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3238043798280441568690276))

@[reducible] noncomputable def ec60404_825_1_1351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1547413243010373634656043016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1547413243010373634656043016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1547413243010373634656043016) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1547413243010373634656043016))

@[reducible] noncomputable def ec60404_825_1_1353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2688187304232819416629348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819416629348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2688187304232819416629348) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2688187304232819416629348))

@[reducible] noncomputable def ec60404_825_1_1359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15026633901083322795163848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322795163848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15026633901083322795163848) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15026633901083322795163848))

@[reducible] noncomputable def ec60404_825_1_1362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1287651728))

@[reducible] noncomputable def ec60404_825_1_1369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_892

@[reducible] noncomputable def ec60404_825_1_1371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec60404_825_1_1376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779104968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779104968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779104968) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41018483035779104968))

@[reducible] noncomputable def ec60404_825_1_1377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3238043798280441457279176))

@[reducible] noncomputable def ec60404_825_1_1378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4714810696497053781609681700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4714810696497053781609681700) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4714810696497053781609681700))

@[reducible] noncomputable def ec60404_825_1_1380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1934281311383406679634762000))

@[reducible] noncomputable def ec60404_825_1_1382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_1095

@[reducible] noncomputable def ec60404_825_1_1386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_881

@[reducible] noncomputable def ec60404_825_1_1387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330803142676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330803142676) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488761328042330803142676))

@[reducible] noncomputable def ec60404_825_1_1388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2322953949492580129439752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2322953949492580129439752) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2322953949492580129439752))

@[reducible] noncomputable def ec60404_825_1_1391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 801272036522109799547076226836976873929627528015307371100902400))

@[reducible] noncomputable def ec60404_825_1_1393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1275605549060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1275605549060) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1275605549060) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1275605549060))

@[reducible] noncomputable def ec60404_825_1_1396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec60404_825_1_1398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4326193151357485156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4326193151357485156) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4326193151357485156) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4326193151357485156))

@[reducible] noncomputable def ec60404_825_1_1409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19464456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19464456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19464456) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19464456))

@[reducible] noncomputable def ec60404_825_1_1415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7457906006505291836))

@[reducible] noncomputable def ec60404_825_1_1420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66012580151396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66012580151396) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66012580151396) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66012580151396))

@[reducible] noncomputable def ec60404_825_1_1421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779105068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779105068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779105068) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41018483035779105068))

@[reducible] noncomputable def ec60404_825_1_1425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1040

@[reducible] noncomputable def ec60404_825_1_1426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066796347596))

@[reducible] noncomputable def ec60404_825_1_1428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 633825179221532739319795961036900))

@[reducible] noncomputable def ec60404_825_1_1439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232108) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232108))

@[reducible] noncomputable def ec60404_825_1_1442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_957

@[reducible] noncomputable def ec60404_825_1_1443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309484) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309484) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120213071208666582361309484))

@[reducible] noncomputable def ec60404_825_1_1454 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_1002 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1002) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_1002

@[reducible] noncomputable def ec60404_825_1_1456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec60404_825_1_1458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339817380800))

@[reducible] noncomputable def ec60404_825_1_1459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  ec60404_825_1_129 ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_825_1_1460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779109268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779109268) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779109268) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41018483035779109268))

@[reducible] noncomputable def ec60404_825_1_1463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291816) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7457906006505291816))

@[reducible] noncomputable def ec60404_825_1_1465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1514144000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1514144000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1514144000) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1514144000))

@[reducible] noncomputable def ec60404_825_1_1471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 389866865596282125587501650701778142148339678090600972290400))

@[reducible] noncomputable def ec60404_825_1_1474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1039645274238954326935580617201764066800209970325259841962084))

@[reducible] noncomputable def ec60404_825_1_1476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2428))

@[reducible] noncomputable def ec60404_825_1_1477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908690200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908690200) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908690200))

@[reducible] noncomputable def ec60404_825_1_1478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) (nat_lit 1)) :=
  ec60404_825_1_79 ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10154976884762885068082407628))

@[reducible] noncomputable def ec60404_825_1_1482 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912))

@[reducible] noncomputable def ec60404_825_1_1484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1002

@[reducible] noncomputable def ec60404_825_1_1486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25659969722222366047602140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25659969722222366047602140) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25659969722222366047602140) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25659969722222366047602140))

@[reducible] noncomputable def ec60404_825_1_1488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172))

@[reducible] noncomputable def ec60404_825_1_1489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5718039430217118386340372799752098989274548461189192482713600))

@[reducible] noncomputable def ec60404_825_1_1501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec60404_825_1_1502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (nat_lit 1) ec60404_825_1_461 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136))

@[reducible] noncomputable def ec60404_825_1_1558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1369

@[reducible] noncomputable def ec60404_825_1_1605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_825_1_107 ec60404_825_1_732 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_1620 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_825_1_468 ec60404_825_1_454

@[reducible] noncomputable def ec60404_825_1_1621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1296

@[reducible] noncomputable def ec60404_825_1_1622 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_825_1_143 ec60404_825_1_727 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_825_1_1628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_1274

@[reducible] noncomputable def ec60404_825_1_1632 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) (nat_lit 1) ec60404_825_1_732 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264))

@[reducible] noncomputable def ec60404_825_1_1634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1484

@[reducible] noncomputable def ec60404_825_1_1636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1304

@[reducible] noncomputable def ec60404_825_1_1652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1226

@[reducible] noncomputable def ec60404_825_1_1655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1386

@[reducible] noncomputable def ec60404_825_1_1676 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_1484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1484) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_1484

@[reducible] noncomputable def ec60404_825_1_1716 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_825_1_107 ec60404_825_1_844 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_1721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1442

@[reducible] noncomputable def ec60404_825_1_1753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1425

@[reducible] noncomputable def ec60404_825_1_1790 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_1628

@[reducible] noncomputable def ec60404_825_1_1795 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1753

@[reducible] noncomputable def ec60404_825_1_1803 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_1634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1634) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_1634

@[reducible] noncomputable def ec60404_825_1_1817 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1655

@[reducible] noncomputable def ec60404_825_1_1828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1636

@[reducible] noncomputable def ec60404_825_1_1837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1558

@[reducible] noncomputable def ec60404_825_1_1858 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1721

@[reducible] noncomputable def ec60404_825_1_1872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1634

@[reducible] noncomputable def ec60404_825_1_1886 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  ec60404_825_1_631 ec60404_825_1_840

@[reducible] noncomputable def ec60404_825_1_1887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1652

@[reducible] noncomputable def ec60404_825_1_1893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1621

@[reducible] noncomputable def ec60404_825_1_1917 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_825_1_421 ec60404_825_1_1459

@[reducible] noncomputable def ec60404_825_1_1924 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1858

@[reducible] noncomputable def ec60404_825_1_1934 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_1790

@[reducible] noncomputable def ec60404_825_1_1936 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1817

@[reducible] noncomputable def ec60404_825_1_1959 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1872

@[reducible] noncomputable def ec60404_825_1_1965 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_1872 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1872) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_1872

@[reducible] noncomputable def ec60404_825_1_1972 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1837

@[reducible] noncomputable def ec60404_825_1_1981 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1887

@[reducible] noncomputable def ec60404_825_1_1986 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1893

@[reducible] noncomputable def ec60404_825_1_1997 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1795

@[reducible] noncomputable def ec60404_825_1_2000 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1828

@[reducible] noncomputable def ec60404_825_1_2006 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_825_1_103) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec60404_825_1_103 ec60404_825_1_268 ec60404_825_1_1020

@[reducible] noncomputable def ec60404_825_1_2012 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_825_1_243) :=
  ec60404_825_1_429 ec60404_825_1_269 ec60404_825_1_1032

@[reducible] noncomputable def ec60404_825_1_2016 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1972

@[reducible] noncomputable def ec60404_825_1_2033 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1997

@[reducible] noncomputable def ec60404_825_1_2066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1986

@[reducible] noncomputable def ec60404_825_1_2067 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2000

@[reducible] noncomputable def ec60404_825_1_2071 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1924

@[reducible] noncomputable def ec60404_825_1_2080 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1959

@[reducible] noncomputable def ec60404_825_1_2089 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_1959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1959) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_1959

@[reducible] noncomputable def ec60404_825_1_2096 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (dk : Nat) ↦ ec60404_825_1_867 dk ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_2097 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284705186816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284705186816) ec60404_825_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284705186816) ec60404_825_1_8 ec60404_825_1_262 ec60404_825_1_1249

@[reducible] noncomputable def ec60404_825_1_2098 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_825_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) ec60404_825_1_48 ec60404_825_1_261 ec60404_825_1_1284

@[reducible] noncomputable def ec60404_825_1_2102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_825_1_143 ec60404_825_1_1786 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_825_1_2103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec60404_825_1_148) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec60404_825_1_148 ec60404_825_1_259 ec60404_825_1_1482

@[reducible] noncomputable def ec60404_825_1_2106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_825_1_245) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) ec60404_825_1_245 ec60404_825_1_271 ec60404_825_1_1476

@[reducible] noncomputable def ec60404_825_1_2107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_825_1_203) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_825_1_203 ec60404_825_1_461 ec60404_825_1_1104

@[reducible] noncomputable def ec60404_825_1_2108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_825_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec60404_825_1_105 ec60404_825_1_262 ec60404_825_1_1261

@[reducible] noncomputable def ec60404_825_1_2109 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_101) :=
  fun (dk : Nat) ↦ ec60404_825_1_347 (ec60404_825_1_260 dk) ec60404_825_1_1287

@[reducible] noncomputable def ec60404_825_1_2110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_825_1_142) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) ec60404_825_1_142 ec60404_825_1_271 ec60404_825_1_1362

@[reducible] noncomputable def ec60404_825_1_2129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2066

@[reducible] noncomputable def ec60404_825_1_2143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2067 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2067) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2067

@[reducible] noncomputable def ec60404_825_1_2147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2033

@[reducible] noncomputable def ec60404_825_1_2157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2067

@[reducible] noncomputable def ec60404_825_1_2166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2080

@[reducible] noncomputable def ec60404_825_1_2172 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_2080 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2080) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_2080

@[reducible] noncomputable def ec60404_825_1_2177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2016

@[reducible] noncomputable def ec60404_825_1_2179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2071

@[reducible] noncomputable def ec60404_825_1_2186 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (dk : Nat) ↦ ec60404_825_1_867 dk ec60404_825_1_1716

@[reducible] noncomputable def ec60404_825_1_2187 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (da : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_264 da) ec60404_825_1_1716

@[reducible] noncomputable def ec60404_825_1_2250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2157

@[reducible] noncomputable def ec60404_825_1_2255 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2157) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2157

@[reducible] noncomputable def ec60404_825_1_2265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2147

@[reducible] noncomputable def ec60404_825_1_2268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2166

@[reducible] noncomputable def ec60404_825_1_2275 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_2166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2166) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10154976884762885068082407628) ec60404_825_1_2166

@[reducible] noncomputable def ec60404_825_1_2276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2179

@[reducible] noncomputable def ec60404_825_1_2277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2129

@[reducible] noncomputable def ec60404_825_1_2295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19464456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19464456) ec60404_825_1_208) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19464456) ec60404_825_1_208 ec60404_825_1_757 ec60404_825_1_1409

@[reducible] noncomputable def ec60404_825_1_2296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  ec60404_825_1_348 ec60404_825_1_844 ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_2298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_825_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_825_1_100 ec60404_825_1_732 ec60404_825_1_1187

@[reducible] noncomputable def ec60404_825_1_2299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_825_1_141) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_825_1_141 ec60404_825_1_732 ec60404_825_1_1178

@[reducible] noncomputable def ec60404_825_1_2304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  ec60404_825_1_361 ec60404_825_1_727 ec60404_825_1_1339

@[reducible] noncomputable def ec60404_825_1_2306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_54 ec60404_825_1_732 ec60404_825_1_1502

@[reducible] noncomputable def ec60404_825_1_2310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_2268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10154976884762885068082407628) ec60404_825_1_2268

@[reducible] noncomputable def ec60404_825_1_2336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2250

@[reducible] noncomputable def ec60404_825_1_2346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec60404_825_1_316 ec60404_825_1_2006

@[reducible] noncomputable def ec60404_825_1_2370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2277

@[reducible] noncomputable def ec60404_825_1_2385 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2250 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2250) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2250

@[reducible] noncomputable def ec60404_825_1_2400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2276

@[reducible] noncomputable def ec60404_825_1_2413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec60404_825_1_2123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec60404_825_1_2476 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2336 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2336) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2336

@[reducible] noncomputable def ec60404_825_1_2501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2336

@[reducible] noncomputable def ec60404_825_1_2519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  ec60404_825_1_361 ec60404_825_1_1122 ec60404_825_1_1622

@[reducible] noncomputable def ec60404_825_1_2561 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2501 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2501) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2501

@[reducible] noncomputable def ec60404_825_1_2592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2501

@[reducible] noncomputable def ec60404_825_1_2604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_825_1_415) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec60404_825_1_415 ec60404_825_1_262 ec60404_825_1_2012

@[reducible] noncomputable def ec60404_825_1_2654 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_825_1_296) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) ec60404_825_1_296 ec60404_825_1_269 ec60404_825_1_2106

@[reducible] noncomputable def ec60404_825_1_2657 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2592

@[reducible] noncomputable def ec60404_825_1_2660 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec60404_825_1_301) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec60404_825_1_301 ec60404_825_1_255 ec60404_825_1_2103

@[reducible] noncomputable def ec60404_825_1_2668 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_825_1_317) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_825_1_317 ec60404_825_1_269 ec60404_825_1_2107

@[reducible] noncomputable def ec60404_825_1_2669 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_825_1_530 ec60404_825_1_2304

@[reducible] noncomputable def ec60404_825_1_2679 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2592 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2592) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2592

@[reducible] noncomputable def ec60404_825_1_2695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  ec60404_825_1_361 ec60404_825_1_1786 ec60404_825_1_1339

@[reducible] noncomputable def ec60404_825_1_2697 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1514144000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1514144000) ec60404_825_1_191) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1514144000) ec60404_825_1_191 ec60404_825_1_1786 ec60404_825_1_1465

@[reducible] noncomputable def ec60404_825_1_2722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_825_1_420) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec60404_825_1_420 ec60404_825_1_268 ec60404_825_1_2108

@[reducible] noncomputable def ec60404_825_1_2762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2657

@[reducible] noncomputable def ec60404_825_1_2801 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2657 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2657) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2657

@[reducible] noncomputable def ec60404_825_1_2837 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_155) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_155 ec60404_825_1_2021 ec60404_825_1_1302

@[reducible] noncomputable def ec60404_825_1_2856 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (dk : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_260 dk) ec60404_825_1_2296

@[reducible] noncomputable def ec60404_825_1_2869 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_825_1_227) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec60404_825_1_227 ec60404_825_1_268 ec60404_825_1_2413

@[reducible] noncomputable def ec60404_825_1_2876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_825_1_530 ec60404_825_1_2519

@[reducible] noncomputable def ec60404_825_1_2877 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_825_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_825_1_61 ec60404_825_1_2021 ec60404_825_1_1501

@[reducible] noncomputable def ec60404_825_1_2883 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2762) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2762

@[reducible] noncomputable def ec60404_825_1_2899 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2762

@[reducible] noncomputable def ec60404_825_1_2901 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  ec60404_825_1_348 ec60404_825_1_2021 ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_2911 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_69 ec60404_825_1_2123 ec60404_825_1_1217

@[reducible] noncomputable def ec60404_825_1_2920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_825_1_144) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec60404_825_1_144 ec60404_825_1_2123 ec60404_825_1_1456

@[reducible] noncomputable def ec60404_825_1_2928 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2899

@[reducible] noncomputable def ec60404_825_1_2932 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_825_1_189) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec60404_825_1_189 ec60404_825_1_2123 ec60404_825_1_1267

@[reducible] noncomputable def ec60404_825_1_2933 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec60404_825_1_179) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec60404_825_1_179 ec60404_825_1_2159 ec60404_825_1_1294

@[reducible] noncomputable def ec60404_825_1_2944 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 364212551020393189343232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 364212551020393189343232) ec60404_825_1_154) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 364212551020393189343232) ec60404_825_1_154 ec60404_825_1_2159 ec60404_825_1_1301

@[reducible] noncomputable def ec60404_825_1_2949 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_3 ec60404_825_1_2123 ec60404_825_1_1240

@[reducible] noncomputable def ec60404_825_1_2954 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_825_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_825_1_102 ec60404_825_1_2123 ec60404_825_1_1396

@[reducible] noncomputable def ec60404_825_1_2962 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_825_1_123) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec60404_825_1_123 ec60404_825_1_2123 ec60404_825_1_1245

@[reducible] noncomputable def ec60404_825_1_2967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_825_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec60404_825_1_120 ec60404_825_1_2123 ec60404_825_1_1220

@[reducible] noncomputable def ec60404_825_1_2972 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_825_1_530 ec60404_825_1_2695

@[reducible] noncomputable def ec60404_825_1_2976 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec60404_825_1_618 ec60404_825_1_2604

@[reducible] noncomputable def ec60404_825_1_3001 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  ec60404_825_1_348 ec60404_825_1_2123 ec60404_825_1_1605

@[reducible] noncomputable def ec60404_825_1_3014 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2928

@[reducible] noncomputable def ec60404_825_1_3026 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_825_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec60404_825_1_59 ec60404_825_1_2123 ec60404_825_1_1632

@[reducible] noncomputable def ec60404_825_1_3062 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_232) :=
  ec60404_825_1_364 ec60404_825_1_2303 ec60404_825_1_1209

@[reducible] noncomputable def ec60404_825_1_3068 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec60404_825_1_677 ec60404_825_1_2722

@[reducible] noncomputable def ec60404_825_1_3070 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3912) ec60404_825_1_643 ec60404_825_1_2660

@[reducible] noncomputable def ec60404_825_1_3074 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2428) ec60404_825_1_555 ec60404_825_1_2654

@[reducible] noncomputable def ec60404_825_1_3128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3014

@[reducible] noncomputable def ec60404_825_1_3137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  ec60404_825_1_361 ec60404_825_1_1920 ec60404_825_1_2102

@[reducible] noncomputable def ec60404_825_1_3138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_825_1_505 ec60404_825_1_2901

@[reducible] noncomputable def ec60404_825_1_3141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1514144000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1514144000) ec60404_825_1_310) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1514144000) ec60404_825_1_310 ec60404_825_1_259 ec60404_825_1_2697

@[reducible] noncomputable def ec60404_825_1_3154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec60404_825_1_370 ec60404_825_1_2869

@[reducible] noncomputable def ec60404_825_1_3186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3128

@[reducible] noncomputable def ec60404_825_1_3194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  ec60404_825_1_37 ec60404_825_1_2971 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec60404_825_1_3205 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (dk : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_1979 dk) (ec60404_825_1_2096 dk)

@[reducible] noncomputable def ec60404_825_1_3212 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_289) :=
  fun (dk : Nat) ↦ ec60404_825_1_663 (ec60404_825_1_1979 dk) (ec60404_825_1_2109 dk)

@[reducible] noncomputable def ec60404_825_1_3214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_825_1_427 ec60404_825_1_2932

@[reducible] noncomputable def ec60404_825_1_3216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_825_1_354 ec60404_825_1_2920

@[reducible] noncomputable def ec60404_825_1_3217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_825_1_553) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_825_1_553 ec60404_825_1_262 ec60404_825_1_2668

@[reducible] noncomputable def ec60404_825_1_3220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_825_1_319 ec60404_825_1_2962

@[reducible] noncomputable def ec60404_825_1_3224 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (dk : Nat) ↦ ec60404_825_1_872 (ec60404_825_1_2856 dk)

@[reducible] noncomputable def ec60404_825_1_3257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3186

@[reducible] noncomputable def ec60404_825_1_3285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  ec60404_825_1_361 ec60404_825_1_2615 ec60404_825_1_1339

@[reducible] noncomputable def ec60404_825_1_3347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_825_1_358) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec60404_825_1_358 ec60404_825_1_268 ec60404_825_1_2967

@[reducible] noncomputable def ec60404_825_1_3351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec60404_825_1_300) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec60404_825_1_300 ec60404_825_1_255 ec60404_825_1_2933

@[reducible] noncomputable def ec60404_825_1_3352 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (da : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_2025 da) (ec60404_825_1_2187 da)

@[reducible] noncomputable def ec60404_825_1_3353 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  fun (da dk : Nat) ↦ ec60404_825_1_361 (ec60404_825_1_2738 da dk) ec60404_825_1_1339

@[reducible] noncomputable def ec60404_825_1_3357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_825_1_322) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_825_1_322 ec60404_825_1_269 ec60404_825_1_2954

@[reducible] noncomputable def ec60404_825_1_3359 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (dk : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_2028 dk) (ec60404_825_1_2186 dk)

@[reducible] noncomputable def ec60404_825_1_3476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_232) :=
  ec60404_825_1_364 ec60404_825_1_2903 ec60404_825_1_1209

@[reducible] noncomputable def ec60404_825_1_3477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  ec60404_825_1_348 ec60404_825_1_2903 ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_3479 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19464456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19464456) ec60404_825_1_298) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19464456) ec60404_825_1_298 ec60404_825_1_2159 ec60404_825_1_2295

@[reducible] noncomputable def ec60404_825_1_3481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_825_1_379) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_825_1_379 ec60404_825_1_2123 ec60404_825_1_2299

@[reducible] noncomputable def ec60404_825_1_3485 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_825_1_366) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_825_1_366 ec60404_825_1_2123 ec60404_825_1_2298

@[reducible] noncomputable def ec60404_825_1_3539 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (A : Real) ↦ ec60404_825_1_143 (ec60404_825_1_3394 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_825_1_3771 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_825_1_143 ec60404_825_1_3600 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_825_1_3780 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec60404_825_1_3597 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec60404_825_1_3853 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  ec60404_825_1_193 ec60404_825_1_3683 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec60404_825_1_3870 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_825_1_108) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) ec60404_825_1_108 (ec60404_825_1_3394 A) ec60404_825_1_1155

@[reducible] noncomputable def ec60404_825_1_3892 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  fun (A : Real) ↦ ec60404_825_1_361 (ec60404_825_1_3394 A) ec60404_825_1_1339

@[reducible] noncomputable def ec60404_825_1_4087 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  ec60404_825_1_361 ec60404_825_1_3600 ec60404_825_1_1339

@[reducible] noncomputable def ec60404_825_1_4089 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_825_1_272) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_825_1_272 ec60404_825_1_2615 ec60404_825_1_2877

@[reducible] noncomputable def ec60404_825_1_4091 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  ec60404_825_1_348 ec60404_825_1_3683 ec60404_825_1_1051

@[reducible] noncomputable def ec60404_825_1_4208 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_825_1_311) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) ec60404_825_1_311 (ec60404_825_1_3394 A) ec60404_825_1_2110

@[reducible] noncomputable def ec60404_825_1_4403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_395) :=
  ec60404_825_1_588 ec60404_825_1_2303 ec60404_825_1_3476

@[reducible] noncomputable def ec60404_825_1_4408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_395) :=
  ec60404_825_1_588 ec60404_825_1_2903 ec60404_825_1_3062

@[reducible] noncomputable def ec60404_825_1_4428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  ec60404_825_1_631 ec60404_825_1_2971 ec60404_825_1_3001

@[reducible] noncomputable def ec60404_825_1_4794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_303) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_303 ec60404_825_1_3600 ec60404_825_1_2837

@[reducible] noncomputable def ec60404_825_1_4917 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_825_1_243) :=
  ec60404_825_1_429 ec60404_825_1_3549 ec60404_825_1_3194

@[reducible] noncomputable def ec60404_825_1_5328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_825_1_162) :=
  ec60404_825_1_373 ec60404_825_1_3549 ec60404_825_1_3853

@[reducible] noncomputable def ec60404_825_1_5519 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_825_1_5283 ec60404_825_1_1620

@[reducible] noncomputable def ec60404_825_1_5808 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec60404_825_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec60404_825_1_76 ec60404_825_1_4543 ec60404_825_1_3780

@[reducible] noncomputable def ec60404_825_1_6011 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  ec60404_825_1_631 ec60404_825_1_4601 ec60404_825_1_4091

@[reducible] noncomputable def ec60404_825_1_6075 :
    Nat → Real → Real :=
  fun (dk : Nat) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_825_1_2973 dk A) ec60404_825_1_5519

@[reducible] noncomputable def ec60404_825_1_6090 :
    Nat → Real → Real :=
  fun (dk : Nat) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_6075 dk A)

@[reducible] noncomputable def ec60404_825_1_6126 :
    Nat → Real → Real → Real :=
  fun (dk : Nat) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_825_1_6090 dk A)

@[reducible] noncomputable def ec60404_825_1_6159 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_825_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  fun (dk : Nat) (A : Real) ↦ ec60404_825_1_361 (ec60404_825_1_6075 dk A)

@[reducible] noncomputable def ec60404_825_1_6298 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1007272136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1007272136) ec60404_825_1_81) :=
  fun (dk : Nat) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1007272136) ec60404_825_1_81 (ec60404_825_1_6075 dk A) ec60404_825_1_1241

@[reducible] noncomputable def ec60404_825_1_6315 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  fun (dk : Nat) (A : Real) ↦ ec60404_825_1_6159 dk A ec60404_825_1_1339

@[reducible] noncomputable def ec60404_825_1_6457 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284705186816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284705186816) ec60404_825_1_398) :=
  fun (dk : Nat) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284705186816) ec60404_825_1_398 (ec60404_825_1_6075 dk A) ec60404_825_1_2097

@[reducible] noncomputable def ec60404_825_1_6463 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_825_1_274) :=
  fun (dk : Nat) (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) ec60404_825_1_274 (ec60404_825_1_6075 dk A) ec60404_825_1_2098

@[reducible] noncomputable def ec60404_825_1_8441 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1007272136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1007272136) ec60404_825_1_81) :=
  fun (dk : Nat) (A : Real) ↦ ec60404_825_1_6298 dk A

@[reducible] noncomputable def ec60404_825_1_8532 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_1959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1959) :=
  fun (z : Nat) ↦ ec60404_825_1_2089 (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8610 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8618 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309384) ec60404_825_1_7) :=
  fun (z : Nat) ↦ ec60404_825_1_306 (ec60404_825_1_8535 z) ec60404_825_1_1210

@[reducible] noncomputable def ec60404_825_1_8625 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_8578 z)

@[reducible] noncomputable def ec60404_825_1_8646 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) ec60404_825_1_2080 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2080) :=
  fun (z : Nat) ↦ ec60404_825_1_2172 (ec60404_825_1_8608 z)

@[reducible] noncomputable def ec60404_825_1_8648 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_825_1_6) :=
  fun (z : Nat) ↦ ec60404_825_1_305 (ec60404_825_1_8535 z) ec60404_825_1_1205

@[reducible] noncomputable def ec60404_825_1_8654 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z : Nat) ↦ ec60404_825_1_8610 z ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_8660 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15026633901083322906574948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322906574948) ec60404_825_1_134) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15026633901083322906574948) ec60404_825_1_134 (ec60404_825_1_8509 z) ec60404_825_1_1186

@[reducible] noncomputable def ec60404_825_1_8661 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4326193151357485156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4326193151357485156) ec60404_825_1_167) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4326193151357485156) ec60404_825_1_167 (ec60404_825_1_8489 z) ec60404_825_1_1398

@[reducible] noncomputable def ec60404_825_1_8663 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290369243686572520636420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290369243686572520636420) ec60404_825_1_196) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290369243686572520636420) ec60404_825_1_196 (ec60404_825_1_8509 z) ec60404_825_1_1215

@[reducible] noncomputable def ec60404_825_1_8667 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15026633901083322795163848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322795163848) ec60404_825_1_78) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15026633901083322795163848) ec60404_825_1_78 (ec60404_825_1_8509 z) ec60404_825_1_1359

@[reducible] noncomputable def ec60404_825_1_8675 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_825_1_161) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) ec60404_825_1_161 (ec60404_825_1_8489 z) ec60404_825_1_1262

@[reducible] noncomputable def ec60404_825_1_8676 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_825_1_218) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) ec60404_825_1_218 (ec60404_825_1_8483 z) ec60404_825_1_1377

@[reducible] noncomputable def ec60404_825_1_8680 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3128) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3128 (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8688 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_8523 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_8690 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83597793205420036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83597793205420036) ec60404_825_1_65) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83597793205420036) ec60404_825_1_65 (ec60404_825_1_8492 z) ec60404_825_1_1325

@[reducible] noncomputable def ec60404_825_1_8692 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_825_1_135 (ec60404_825_1_8535 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec60404_825_1_8693 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4430683039651070168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4430683039651070168) ec60404_825_1_177) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4430683039651070168) ec60404_825_1_177 (ec60404_825_1_8492 z) ec60404_825_1_1221

@[reducible] noncomputable def ec60404_825_1_8696 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2322953949492580129439780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439780) ec60404_825_1_219) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2322953949492580129439780) ec60404_825_1_219 (ec60404_825_1_8483 z) ec60404_825_1_1159

@[reducible] noncomputable def ec60404_825_1_8711 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309384) ec60404_825_1_7) :=
  fun (z : Nat) ↦ ec60404_825_1_306 (ec60404_825_1_8641 z) ec60404_825_1_1210

@[reducible] noncomputable def ec60404_825_1_8712 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309284) ec60404_825_1_138) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309284) ec60404_825_1_138 (ec60404_825_1_8523 z) ec60404_825_1_1317

@[reducible] noncomputable def ec60404_825_1_8713 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_235) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_235 (ec60404_825_1_8535 z) ec60404_825_1_1391

@[reducible] noncomputable def ec60404_825_1_8716 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_825_1_6) :=
  fun (z : Nat) ↦ ec60404_825_1_305 (ec60404_825_1_8641 z) ec60404_825_1_1205

@[reducible] noncomputable def ec60404_825_1_8717 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_825_1_222) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) ec60404_825_1_222 (ec60404_825_1_8535 z) ec60404_825_1_1216

@[reducible] noncomputable def ec60404_825_1_8718 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361310084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361310084) ec60404_825_1_239) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361310084) ec60404_825_1_239 (ec60404_825_1_8535 z) ec60404_825_1_1218

@[reducible] noncomputable def ec60404_825_1_8719 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_327) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_327 (ec60404_825_1_8535 z) ec60404_825_1_2911

@[reducible] noncomputable def ec60404_825_1_8723 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  fun (z : Nat) ↦ ec60404_825_1_361 (ec60404_825_1_8632 z) ec60404_825_1_3771

@[reducible] noncomputable def ec60404_825_1_8729 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_244) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_244 (ec60404_825_1_8535 z) ec60404_825_1_1303

@[reducible] noncomputable def ec60404_825_1_8733 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_202) :=
  fun (z : Nat) ↦ ec60404_825_1_400 (ec60404_825_1_8658 z) ec60404_825_1_1478

@[reducible] noncomputable def ec60404_825_1_8734 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_825_1_79 (ec60404_825_1_8575 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10154976884762885068082407628))

@[reducible] noncomputable def ec60404_825_1_8735 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216) (nat_lit 1) (ec60404_825_1_8492 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216))

@[reducible] noncomputable def ec60404_825_1_8739 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2322953949492580129439752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439752) ec60404_825_1_106) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2322953949492580129439752) ec60404_825_1_106 (ec60404_825_1_8523 z) ec60404_825_1_1388

@[reducible] noncomputable def ec60404_825_1_8741 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_101) :=
  fun (z : Nat) ↦ ec60404_825_1_347 (ec60404_825_1_8641 z) ec60404_825_1_1287

@[reducible] noncomputable def ec60404_825_1_8742 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_8641 z) ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_8756 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908690200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_55) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908690200) ec60404_825_1_55 (ec60404_825_1_8588 z) ec60404_825_1_1477

@[reducible] noncomputable def ec60404_825_1_8757 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779109268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779109268) ec60404_825_1_241) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779109268) ec60404_825_1_241 (ec60404_825_1_8603 z) ec60404_825_1_1460

@[reducible] noncomputable def ec60404_825_1_8760 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1275605549060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1275605549060) ec60404_825_1_133) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1275605549060) ec60404_825_1_133 (ec60404_825_1_8599 z) ec60404_825_1_1393

@[reducible] noncomputable def ec60404_825_1_8761 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z : Nat) ↦ ec60404_825_1_348 ec60404_825_1_840 (ec60404_825_1_8688 z)

@[reducible] noncomputable def ec60404_825_1_8763 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4714810696497053781609681700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) ec60404_825_1_198) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4714810696497053781609681700) ec60404_825_1_198 (ec60404_825_1_8588 z) ec60404_825_1_1378

@[reducible] noncomputable def ec60404_825_1_8764 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_825_1_97) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) ec60404_825_1_97 (ec60404_825_1_8588 z) ec60404_825_1_1415

@[reducible] noncomputable def ec60404_825_1_8771 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_8638 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_8773 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142610684313612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313612) ec60404_825_1_248) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142610684313612) ec60404_825_1_248 (ec60404_825_1_8601 z) ec60404_825_1_1293

@[reducible] noncomputable def ec60404_825_1_8774 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec60404_825_1_147) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec60404_825_1_147 (ec60404_825_1_8608 z) ec60404_825_1_1488

@[reducible] noncomputable def ec60404_825_1_8776 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_825_1_58) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) ec60404_825_1_58 (ec60404_825_1_8575 z) ec60404_825_1_1343

@[reducible] noncomputable def ec60404_825_1_8777 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_825_1_127) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) ec60404_825_1_127 (ec60404_825_1_8608 z) ec60404_825_1_1297

@[reducible] noncomputable def ec60404_825_1_8780 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 229288237016041919768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229288237016041919768) ec60404_825_1_145) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 229288237016041919768) ec60404_825_1_145 (ec60404_825_1_8575 z) ec60404_825_1_1319

@[reducible] noncomputable def ec60404_825_1_8781 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37289530032526462980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) ec60404_825_1_170) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37289530032526462980) ec60404_825_1_170 (ec60404_825_1_8588 z) ec60404_825_1_1327

@[reducible] noncomputable def ec60404_825_1_8785 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_825_1_115 (ec60404_825_1_8638 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_825_1_8787 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66012580151396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66012580151396) ec60404_825_1_195) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66012580151396) ec60404_825_1_195 (ec60404_825_1_8608 z) ec60404_825_1_1420

@[reducible] noncomputable def ec60404_825_1_8788 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2928 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2928) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2928 (ec60404_825_1_8641 z)

@[reducible] noncomputable def ec60404_825_1_8789 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79228162514264337597839048712400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_238) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79228162514264337597839048712400) ec60404_825_1_238 (ec60404_825_1_8601 z) ec60404_825_1_1156

@[reducible] noncomputable def ec60404_825_1_8790 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_353) :=
  fun (z : Nat) ↦ ec60404_825_1_507 ec60404_825_1_2123 (ec60404_825_1_8733 z)

@[reducible] noncomputable def ec60404_825_1_8791 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) ec60404_825_1_49) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232108) ec60404_825_1_49 (ec60404_825_1_8641 z) ec60404_825_1_1439

@[reducible] noncomputable def ec60404_825_1_8792 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) (nat_lit 1) (ec60404_825_1_8575 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49408627293097563416))

@[reducible] noncomputable def ec60404_825_1_8793 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_202) :=
  fun (z : Nat) ↦ ec60404_825_1_400 ec60404_825_1_461 (ec60404_825_1_8734 z)

@[reducible] noncomputable def ec60404_825_1_8797 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) (nat_lit 1) (ec60404_825_1_8608 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339817371800))

@[reducible] noncomputable def ec60404_825_1_8798 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_825_1_328) :=
  fun (z : Nat) ↦ ec60404_825_1_541 (ec60404_825_1_8743 z) ec60404_825_1_3026

@[reducible] noncomputable def ec60404_825_1_8799 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) (nat_lit 1) (ec60404_825_1_8575 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 134370963624192316565934917550160))

@[reducible] noncomputable def ec60404_825_1_8800 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_124) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_124 (ec60404_825_1_8615 z) ec60404_825_1_1250

@[reducible] noncomputable def ec60404_825_1_8801 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309484) ec60404_825_1_50) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309484) ec60404_825_1_50 (ec60404_825_1_8641 z) ec60404_825_1_1443

@[reducible] noncomputable def ec60404_825_1_8802 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_160) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_160 (ec60404_825_1_8615 z) ec60404_825_1_1290

@[reducible] noncomputable def ec60404_825_1_8803 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_214) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_214 (ec60404_825_1_8658 z) ec60404_825_1_1489

@[reducible] noncomputable def ec60404_825_1_8804 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_62) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_62 (ec60404_825_1_8658 z) ec60404_825_1_1295

@[reducible] noncomputable def ec60404_825_1_8806 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142610684313624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313624) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142610684313624) (nat_lit 1) (ec60404_825_1_8601 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142610684313624))

@[reducible] noncomputable def ec60404_825_1_8807 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) (ec60404_825_1_8608 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec60404_825_1_8808 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_75) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_75 (ec60404_825_1_8615 z) ec60404_825_1_1270

@[reducible] noncomputable def ec60404_825_1_8810 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1088033237653166257294547100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1088033237653166257294547100) (nat_lit 1) (ec60404_825_1_8575 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1088033237653166257294547100))

@[reducible] noncomputable def ec60404_825_1_8815 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_825_1_247) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_825_1_247 (ec60404_825_1_8673 z) ec60404_825_1_1291

@[reducible] noncomputable def ec60404_825_1_8818 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_825_1_585) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_825_1_585 (ec60404_825_1_8673 z) ec60404_825_1_3485

@[reducible] noncomputable def ec60404_825_1_8819 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19464456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19464456) ec60404_825_1_513) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19464456) ec60404_825_1_513 (ec60404_825_1_8691 z) ec60404_825_1_3479

@[reducible] noncomputable def ec60404_825_1_8822 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_825_1_609) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_825_1_609 (ec60404_825_1_8673 z) ec60404_825_1_3481

@[reducible] noncomputable def ec60404_825_1_8840 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2322953949492580129439752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439752) ec60404_825_1_422) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2322953949492580129439752) ec60404_825_1_422 ec60404_825_1_840 (ec60404_825_1_8739 z)

@[reducible] noncomputable def ec60404_825_1_8843 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec60404_825_1_66) :=
  fun (z : Nat) ↦ ec60404_825_1_424 (ec60404_825_1_8483 z) (ec60404_825_1_8692 z)

@[reducible] noncomputable def ec60404_825_1_8846 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_399) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_399 ec60404_825_1_2123 (ec60404_825_1_8713 z)

@[reducible] noncomputable def ec60404_825_1_8849 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_377) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_377 ec60404_825_1_2123 (ec60404_825_1_8729 z)

@[reducible] noncomputable def ec60404_825_1_8852 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_825_1_308) :=
  fun (A : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) ec60404_825_1_308 (ec60404_825_1_8673 z) (ec60404_825_1_3870 A)

@[reducible] noncomputable def ec60404_825_1_8868 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4714810696497053781609681700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) ec60404_825_1_351) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4714810696497053781609681700) ec60404_825_1_351 ec60404_825_1_2123 (ec60404_825_1_8763 z)

@[reducible] noncomputable def ec60404_825_1_8870 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1007272136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1007272136) ec60404_825_1_280) :=
  fun (dk : Nat) (A : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1007272136) ec60404_825_1_280 (ec60404_825_1_8673 z) (ec60404_825_1_8441 dk A)

@[reducible] noncomputable def ec60404_825_1_8877 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_825_1_68) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) ec60404_825_1_68 ec60404_825_1_461 (ec60404_825_1_8792 z)

@[reducible] noncomputable def ec60404_825_1_8878 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_8523 z) (ec60404_825_1_8742 z)

@[reducible] noncomputable def ec60404_825_1_8879 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1088033237653166257294547100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_84) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1088033237653166257294547100) ec60404_825_1_84 ec60404_825_1_461 (ec60404_825_1_8810 z)

@[reducible] noncomputable def ec60404_825_1_8881 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_8641 z) (ec60404_825_1_8654 z)

@[reducible] noncomputable def ec60404_825_1_8885 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_825_1_96) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec60404_825_1_96 ec60404_825_1_461 (ec60404_825_1_8807 z)

@[reducible] noncomputable def ec60404_825_1_8887 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_204) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_204 ec60404_825_1_461 (ec60404_825_1_8799 z)

@[reducible] noncomputable def ec60404_825_1_8888 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_392) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_392 ec60404_825_1_732 (ec60404_825_1_8808 z)

@[reducible] noncomputable def ec60404_825_1_8893 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309384) ec60404_825_1_342) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309384) ec60404_825_1_342 (ec60404_825_1_8523 z) (ec60404_825_1_8618 z)

@[reducible] noncomputable def ec60404_825_1_8895 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15026633901083322795163848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322795163848) ec60404_825_1_391) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15026633901083322795163848) ec60404_825_1_391 (ec60404_825_1_8483 z) (ec60404_825_1_8667 z)

@[reducible] noncomputable def ec60404_825_1_8897 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_290) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_290 ec60404_825_1_732 (ec60404_825_1_8800 z)

@[reducible] noncomputable def ec60404_825_1_8901 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_825_1_341) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232008) ec60404_825_1_341 (ec60404_825_1_8523 z) (ec60404_825_1_8648 z)

@[reducible] noncomputable def ec60404_825_1_8902 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_289) :=
  fun (z : Nat) ↦ ec60404_825_1_663 (ec60404_825_1_8523 z) (ec60404_825_1_8741 z)

@[reducible] noncomputable def ec60404_825_1_8903 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142610684313624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313624) ec60404_825_1_82) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142610684313624) ec60404_825_1_82 ec60404_825_1_461 (ec60404_825_1_8806 z)

@[reducible] noncomputable def ec60404_825_1_8906 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_187) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_187 (ec60404_825_1_8795 z) ec60404_825_1_1259

@[reducible] noncomputable def ec60404_825_1_8907 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_825_1_332) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) ec60404_825_1_332 (ec60404_825_1_8509 z) (ec60404_825_1_8676 z)

@[reducible] noncomputable def ec60404_825_1_8910 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_101) :=
  fun (z : Nat) ↦ ec60404_825_1_347 (ec60404_825_1_8523 z) (ec60404_825_1_8785 z)

@[reducible] noncomputable def ec60404_825_1_8923 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z : Nat) ↦ ec60404_825_1_8610 z (ec60404_825_1_8771 z)

@[reducible] noncomputable def ec60404_825_1_8939 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361310084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361310084) ec60404_825_1_419) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361310084) ec60404_825_1_419 (ec60404_825_1_8483 z) (ec60404_825_1_8718 z)

@[reducible] noncomputable def ec60404_825_1_8944 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2322953949492580129439780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2322953949492580129439780) ec60404_825_1_388) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2322953949492580129439780) ec60404_825_1_388 (ec60404_825_1_8535 z) (ec60404_825_1_8696 z)

@[reducible] noncomputable def ec60404_825_1_8954 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_825_1_335) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_825_1_335 ec60404_825_1_732 (ec60404_825_1_8815 z)

@[reducible] noncomputable def ec60404_825_1_8959 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_825_1_418) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) ec60404_825_1_418 (ec60404_825_1_8483 z) (ec60404_825_1_8717 z)

@[reducible] noncomputable def ec60404_825_1_8962 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290369243686572520636420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290369243686572520636420) ec60404_825_1_273) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290369243686572520636420) ec60404_825_1_273 (ec60404_825_1_8578 z) (ec60404_825_1_8663 z)

@[reducible] noncomputable def ec60404_825_1_8965 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83597793205420036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83597793205420036) ec60404_825_1_325) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83597793205420036) ec60404_825_1_325 (ec60404_825_1_8599 z) (ec60404_825_1_8690 z)

@[reducible] noncomputable def ec60404_825_1_8968 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z : Nat) ↦ ec60404_825_1_1886 (ec60404_825_1_8923 z)

@[reducible] noncomputable def ec60404_825_1_8969 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_825_1_382) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) ec60404_825_1_382 (ec60404_825_1_8608 z) (ec60404_825_1_8675 z)

@[reducible] noncomputable def ec60404_825_1_8970 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4430683039651070168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4430683039651070168) ec60404_825_1_294) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4430683039651070168) ec60404_825_1_294 (ec60404_825_1_8578 z) (ec60404_825_1_8693 z)

@[reducible] noncomputable def ec60404_825_1_8973 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37289530032526462980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) ec60404_825_1_350) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37289530032526462980) ec60404_825_1_350 (ec60404_825_1_8489 z) (ec60404_825_1_8781 z)

@[reducible] noncomputable def ec60404_825_1_8978 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 229288237016041919768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229288237016041919768) ec60404_825_1_381) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 229288237016041919768) ec60404_825_1_381 (ec60404_825_1_8489 z) (ec60404_825_1_8780 z)

@[reducible] noncomputable def ec60404_825_1_8980 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15026633901083322906574948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15026633901083322906574948) ec60404_825_1_426) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15026633901083322906574948) ec60404_825_1_426 (ec60404_825_1_8575 z) (ec60404_825_1_8660 z)

@[reducible] noncomputable def ec60404_825_1_8982 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4326193151357485156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4326193151357485156) ec60404_825_1_295) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4326193151357485156) ec60404_825_1_295 (ec60404_825_1_8608 z) (ec60404_825_1_8661 z)

@[reducible] noncomputable def ec60404_825_1_8983 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779109268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779109268) ec60404_825_1_404) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779109268) ec60404_825_1_404 (ec60404_825_1_8489 z) (ec60404_825_1_8757 z)

@[reducible] noncomputable def ec60404_825_1_8990 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec60404_825_1_408) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec60404_825_1_408 (ec60404_825_1_8489 z) (ec60404_825_1_8774 z)

@[reducible] noncomputable def ec60404_825_1_8992 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_825_1_291) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) ec60404_825_1_291 (ec60404_825_1_8509 z) (ec60404_825_1_8776 z)

@[reducible] noncomputable def ec60404_825_1_8997 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216) ec60404_825_1_209) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216) ec60404_825_1_209 (ec60404_825_1_8578 z) (ec60404_825_1_8735 z)

@[reducible] noncomputable def ec60404_825_1_9005 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_825_1_289) :=
  fun (z : Nat) ↦ ec60404_825_1_663 ec60404_825_1_840 (ec60404_825_1_8910 z)

@[reducible] noncomputable def ec60404_825_1_9014 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_8638 z) (ec60404_825_1_8761 z)

@[reducible] noncomputable def ec60404_825_1_9045 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) ec60404_825_1_330) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232108) ec60404_825_1_330 (ec60404_825_1_8523 z) (ec60404_825_1_8791 z)

@[reducible] noncomputable def ec60404_825_1_9046 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908690200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_405) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908690200) ec60404_825_1_405 (ec60404_825_1_8603 z) (ec60404_825_1_8756 z)

@[reducible] noncomputable def ec60404_825_1_9054 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_353) :=
  fun (z : Nat) ↦ ec60404_825_1_507 (ec60404_825_1_8615 z) (ec60404_825_1_8793 z)

@[reducible] noncomputable def ec60404_825_1_9062 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120213071208666582361309484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120213071208666582361309484) ec60404_825_1_331) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120213071208666582361309484) ec60404_825_1_331 (ec60404_825_1_8523 z) (ec60404_825_1_8801 z)

@[reducible] noncomputable def ec60404_825_1_9090 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_411) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_411 (ec60404_825_1_8587 z) (ec60404_825_1_8803 z)

@[reducible] noncomputable def ec60404_825_1_9093 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_825_1_659) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_825_1_659 ec60404_825_1_2123 (ec60404_825_1_8954 z)

@[reducible] noncomputable def ec60404_825_1_9099 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_77) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) ec60404_825_1_77 (ec60404_825_1_8601 z) (ec60404_825_1_8797 z)

@[reducible] noncomputable def ec60404_825_1_9103 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_549) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_549 (ec60404_825_1_8483 z) (ec60404_825_1_8846 z)

@[reducible] noncomputable def ec60404_825_1_9140 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66012580151396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66012580151396) ec60404_825_1_380) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66012580151396) ec60404_825_1_380 (ec60404_825_1_8673 z) (ec60404_825_1_8787 z)

@[reducible] noncomputable def ec60404_825_1_9145 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1275605549060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1275605549060) ec60404_825_1_407) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1275605549060) ec60404_825_1_407 (ec60404_825_1_8691 z) (ec60404_825_1_8760 z)

@[reducible] noncomputable def ec60404_825_1_9150 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4714810696497053781609681700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) ec60404_825_1_532) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4714810696497053781609681700) ec60404_825_1_532 (ec60404_825_1_8489 z) (ec60404_825_1_8868 z)

@[reducible] noncomputable def ec60404_825_1_9154 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_520) :=
  fun (z : Nat) ↦ ec60404_825_1_1067 (ec60404_825_1_8743 z) (ec60404_825_1_8790 z)

@[reducible] noncomputable def ec60404_825_1_9157 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_825_1_352) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) ec60404_825_1_352 (ec60404_825_1_8673 z) (ec60404_825_1_8777 z)

@[reducible] noncomputable def ec60404_825_1_9172 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_410) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_410 (ec60404_825_1_8658 z) (ec60404_825_1_8802 z)

@[reducible] noncomputable def ec60404_825_1_9187 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142610684313624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313624) ec60404_825_1_387) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142610684313624) ec60404_825_1_387 (ec60404_825_1_8489 z) (ec60404_825_1_8903 z)

@[reducible] noncomputable def ec60404_825_1_9191 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_825_1_406) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) ec60404_825_1_406 (ec60404_825_1_8489 z) (ec60404_825_1_8877 z)

@[reducible] noncomputable def ec60404_825_1_9197 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908690200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_628) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908690200) ec60404_825_1_628 ec60404_825_1_2123 (ec60404_825_1_9046 z)

@[reducible] noncomputable def ec60404_825_1_9201 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1002) :=
  fun (z : Nat) ↦ ec60404_825_1_1454 ec60404_825_1_269 (ec60404_825_1_9154 z)

@[reducible] noncomputable def ec60404_825_1_9210 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_428) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_428 (ec60404_825_1_8535 z) (ec60404_825_1_8887 z)

@[reducible] noncomputable def ec60404_825_1_9220 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_386) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_386 (ec60404_825_1_8535 z) (ec60404_825_1_8906 z)

@[reducible] noncomputable def ec60404_825_1_9229 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_640) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_640 ec60404_825_1_2123 (ec60404_825_1_9090 z)

@[reducible] noncomputable def ec60404_825_1_9234 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1088033237653166257294547100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_304) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1088033237653166257294547100) ec60404_825_1_304 (ec60404_825_1_8603 z) (ec60404_825_1_8879 z)

@[reducible] noncomputable def ec60404_825_1_9242 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_326) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) ec60404_825_1_326 ec60404_825_1_461 (ec60404_825_1_9099 z)

@[reducible] noncomputable def ec60404_825_1_9250 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_669) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_669 (ec60404_825_1_8658 z) (ec60404_825_1_8897 z)

@[reducible] noncomputable def ec60404_825_1_9254 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1484) :=
  fun (z : Nat) ↦ ec60404_825_1_1676 ec60404_825_1_271 (ec60404_825_1_9201 z)

@[reducible] noncomputable def ec60404_825_1_9256 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_642) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_642 (ec60404_825_1_8658 z) (ec60404_825_1_8888 z)

@[reducible] noncomputable def ec60404_825_1_9259 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_915) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_915 (ec60404_825_1_119 z) (ec60404_825_1_9103 z)

@[reducible] noncomputable def ec60404_825_1_9273 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_639) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_639 ec60404_825_1_2123 (ec60404_825_1_9172 z)

@[reducible] noncomputable def ec60404_825_1_9276 :
    Nat → Real → Nat → Real :=
  fun (dk : Nat) (A : Real) (z : Nat) ↦ ec60404_825_1_6126 dk A (ec60404_825_1_9221 z)

@[reducible] noncomputable def ec60404_825_1_9278 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_825_1_278) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec60404_825_1_278 (ec60404_825_1_8673 z) (ec60404_825_1_8885 z)

@[reducible] noncomputable def ec60404_825_1_9288 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_522) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_522 ec60404_825_1_2123 (ec60404_825_1_9220 z)

@[reducible] noncomputable def ec60404_825_1_9294 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_520) :=
  fun (z : Nat) ↦ ec60404_825_1_1067 (ec60404_825_1_8658 z) (ec60404_825_1_9054 z)

@[reducible] noncomputable def ec60404_825_1_9303 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  fun (A : Real) (z : Nat) ↦ ec60404_825_1_361 (ec60404_825_1_9257 A z) (ec60404_825_1_3539 A)

@[reducible] noncomputable def ec60404_825_1_9307 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1088033237653166257294547100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_554) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1088033237653166257294547100) ec60404_825_1_554 ec60404_825_1_2123 (ec60404_825_1_9234 z)

@[reducible] noncomputable def ec60404_825_1_9308 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_892) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_892 ec60404_825_1_271 (ec60404_825_1_9229 z)

@[reducible] noncomputable def ec60404_825_1_9311 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1062) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1062 ec60404_825_1_2123 (ec60404_825_1_9256 z)

@[reducible] noncomputable def ec60404_825_1_9320 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (dk : Nat) (A : Real) (z : Nat) ↦ ec60404_825_1_143 (ec60404_825_1_9276 dk A z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_825_1_9322 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_957) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_957 ec60404_825_1_2123 (ec60404_825_1_9250 z)

@[reducible] noncomputable def ec60404_825_1_9326 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908690200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_919) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908690200) ec60404_825_1_919 (ec60404_825_1_8489 z) (ec60404_825_1_9197 z)

@[reducible] noncomputable def ec60404_825_1_9329 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_548) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_548 (ec60404_825_1_8483 z) (ec60404_825_1_9210 z)

@[reducible] noncomputable def ec60404_825_1_9331 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4714810696497053781609681700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4714810696497053781609681700) ec60404_825_1_942) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4714810696497053781609681700) ec60404_825_1_942 (ec60404_825_1_8608 z) (ec60404_825_1_9150 z)

@[reducible] noncomputable def ec60404_825_1_9335 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1634) :=
  fun (z : Nat) ↦ ec60404_825_1_1803 (ec60404_825_1_8575 z) (ec60404_825_1_9254 z)

@[reducible] noncomputable def ec60404_825_1_9336 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1369) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1369 ec60404_825_1_269 (ec60404_825_1_9308 z)

@[reducible] noncomputable def ec60404_825_1_9338 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_825_1_113) :=
  fun (dk : Nat) (A : Real) (z : Nat) ↦ ec60404_825_1_6159 dk A (ec60404_825_1_9320 dk A z)

@[reducible] noncomputable def ec60404_825_1_9339 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1226) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1226 (ec60404_825_1_8489 z) (ec60404_825_1_9259 z)

@[reducible] noncomputable def ec60404_825_1_9359 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1002) :=
  fun (z : Nat) ↦ ec60404_825_1_1454 (ec60404_825_1_8587 z) (ec60404_825_1_9294 z)

@[reducible] noncomputable def ec60404_825_1_9361 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1040) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1040 (ec60404_825_1_8587 z) (ec60404_825_1_9273 z)

@[reducible] noncomputable def ec60404_825_1_9365 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_881) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_881 (ec60404_825_1_8483 z) (ec60404_825_1_9288 z)

@[reducible] noncomputable def ec60404_825_1_9367 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1088033237653166257294547100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_1095) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1088033237653166257294547100) ec60404_825_1_1095 (ec60404_825_1_8489 z) (ec60404_825_1_9307 z)

@[reducible] noncomputable def ec60404_825_1_9371 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1484) :=
  fun (z : Nat) ↦ ec60404_825_1_1676 ec60404_825_1_2123 (ec60404_825_1_9359 z)

@[reducible] noncomputable def ec60404_825_1_9376 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1634) :=
  fun (z : Nat) ↦ ec60404_825_1_1803 ec60404_825_1_271 (ec60404_825_1_9371 z)

@[reducible] noncomputable def ec60404_825_1_9378 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1296) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1296 (ec60404_825_1_8587 z) (ec60404_825_1_9311 z)

@[reducible] noncomputable def ec60404_825_1_9379 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1442) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1442 (ec60404_825_1_8587 z) (ec60404_825_1_9322 z)

@[reducible] noncomputable def ec60404_825_1_9380 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1425) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1425 ec60404_825_1_271 (ec60404_825_1_9361 z)

@[reducible] noncomputable def ec60404_825_1_9383 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908690200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908690200) ec60404_825_1_1286) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908690200) ec60404_825_1_1286 (ec60404_825_1_8608 z) (ec60404_825_1_9326 z)

@[reducible] noncomputable def ec60404_825_1_9384 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1558) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1558 (ec60404_825_1_8489 z) (ec60404_825_1_9336 z)

@[reducible] noncomputable def ec60404_825_1_9386 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1872) :=
  fun (z : Nat) ↦ ec60404_825_1_1965 (ec60404_825_1_8615 z) (ec60404_825_1_9335 z)

@[reducible] noncomputable def ec60404_825_1_9389 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1872) :=
  fun (z : Nat) ↦ ec60404_825_1_1965 ec60404_825_1_269 (ec60404_825_1_9376 z)

@[reducible] noncomputable def ec60404_825_1_9390 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_935) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_935 (ec60404_825_1_8641 z) (ec60404_825_1_9329 z)

@[reducible] noncomputable def ec60404_825_1_9391 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1386) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1386 (ec60404_825_1_8489 z) (ec60404_825_1_9365 z)

@[reducible] noncomputable def ec60404_825_1_9392 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1652) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1652 (ec60404_825_1_8608 z) (ec60404_825_1_9339 z)

@[reducible] noncomputable def ec60404_825_1_9394 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1753) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1753 ec60404_825_1_269 (ec60404_825_1_9380 z)

@[reducible] noncomputable def ec60404_825_1_9396 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1621) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1621 ec60404_825_1_271 (ec60404_825_1_9378 z)

@[reducible] noncomputable def ec60404_825_1_9401 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1721) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1721 ec60404_825_1_271 (ec60404_825_1_9379 z)

@[reducible] noncomputable def ec60404_825_1_9414 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1088033237653166257294547100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1088033237653166257294547100) ec60404_825_1_1382) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1088033237653166257294547100) ec60404_825_1_1382 (ec60404_825_1_8608 z) (ec60404_825_1_9367 z)

@[reducible] noncomputable def ec60404_825_1_9415 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1959) :=
  fun (z : Nat) ↦ ec60404_825_1_8532 z (ec60404_825_1_9389 z)

@[reducible] noncomputable def ec60404_825_1_9417 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_1959) :=
  fun (z : Nat) ↦ ec60404_825_1_8532 z (ec60404_825_1_9386 z)

@[reducible] noncomputable def ec60404_825_1_9419 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1858) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1858 ec60404_825_1_269 (ec60404_825_1_9401 z)

@[reducible] noncomputable def ec60404_825_1_9420 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1893) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1893 ec60404_825_1_269 (ec60404_825_1_9396 z)

@[reducible] noncomputable def ec60404_825_1_9422 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_1274) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_1274 (ec60404_825_1_8489 z) (ec60404_825_1_9390 z)

@[reducible] noncomputable def ec60404_825_1_9434 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1837) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1837 (ec60404_825_1_8608 z) (ec60404_825_1_9384 z)

@[reducible] noncomputable def ec60404_825_1_9443 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1795) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1795 (ec60404_825_1_8489 z) (ec60404_825_1_9394 z)

@[reducible] noncomputable def ec60404_825_1_9450 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1655) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1655 (ec60404_825_1_8608 z) (ec60404_825_1_9391 z)

@[reducible] noncomputable def ec60404_825_1_9453 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2080) :=
  fun (z : Nat) ↦ ec60404_825_1_8646 z (ec60404_825_1_9417 z)

@[reducible] noncomputable def ec60404_825_1_9454 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2080) :=
  fun (z : Nat) ↦ ec60404_825_1_8646 z (ec60404_825_1_9415 z)

@[reducible] noncomputable def ec60404_825_1_9459 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1986) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_1986 (ec60404_825_1_8489 z) (ec60404_825_1_9420 z)

@[reducible] noncomputable def ec60404_825_1_9460 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1924) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_1924 (ec60404_825_1_8489 z) (ec60404_825_1_9419 z)

@[reducible] noncomputable def ec60404_825_1_9476 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_1628) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_1628 (ec60404_825_1_8608 z) (ec60404_825_1_9422 z)

@[reducible] noncomputable def ec60404_825_1_9484 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1997) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_1997 (ec60404_825_1_8608 z) (ec60404_825_1_9443 z)

@[reducible] noncomputable def ec60404_825_1_9487 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2166) :=
  fun (z : Nat) ↦ ec60404_825_1_2275 (ec60404_825_1_8587 z) (ec60404_825_1_9453 z)

@[reducible] noncomputable def ec60404_825_1_9501 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2066) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2066 (ec60404_825_1_8608 z) (ec60404_825_1_9459 z)

@[reducible] noncomputable def ec60404_825_1_9502 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2071) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2071 (ec60404_825_1_8608 z) (ec60404_825_1_9460 z)

@[reducible] noncomputable def ec60404_825_1_9503 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10154976884762885068082407628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10154976884762885068082407628) ec60404_825_1_2166) :=
  fun (z : Nat) ↦ ec60404_825_1_2275 (ec60404_825_1_8743 z) (ec60404_825_1_9454 z)

@[reducible] noncomputable def ec60404_825_1_9511 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_1790) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_1790 (ec60404_825_1_8523 z) (ec60404_825_1_9476 z)

@[reducible] noncomputable def ec60404_825_1_9529 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134370963624192316565934917550160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134370963624192316565934917550160) ec60404_825_1_1934) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134370963624192316565934917550160) ec60404_825_1_1934 (ec60404_825_1_8509 z) (ec60404_825_1_9511 z)

@[reducible] noncomputable def ec60404_825_1_9552 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1972) :=
  fun (A : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1972 (ec60404_825_1_9257 A z) (ec60404_825_1_9434 z)

@[reducible] noncomputable def ec60404_825_1_9575 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2033) :=
  fun (A : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2033 (ec60404_825_1_9257 A z) (ec60404_825_1_9484 z)

@[reducible] noncomputable def ec60404_825_1_9579 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2179) :=
  fun (A : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2179 (ec60404_825_1_9257 A z) (ec60404_825_1_9502 z)

@[reducible] noncomputable def ec60404_825_1_9580 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2129) :=
  fun (A : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2129 (ec60404_825_1_9257 A z) (ec60404_825_1_9501 z)

@[reducible] noncomputable def ec60404_825_1_9746 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2033) :=
  fun (A : Real) (z : Nat) ↦ ec60404_825_1_9575 A z

@[reducible] noncomputable def ec60404_825_1_9753 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2179) :=
  fun (A : Real) (z : Nat) ↦ ec60404_825_1_9579 A z

@[reducible] noncomputable def ec60404_825_1_9756 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_1972) :=
  fun (A : Real) (z : Nat) ↦ ec60404_825_1_9552 A z

@[reducible] noncomputable def ec60404_825_1_9768 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2129) :=
  fun (A : Real) (z : Nat) ↦ ec60404_825_1_9580 A z

@[reducible] noncomputable def ec60404_825_1_10008 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_9835 m) ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_10037 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_9778 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_10054 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2899 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2899) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_2899 (ec60404_825_1_9851 m)

@[reducible] noncomputable def ec60404_825_1_10060 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (m : Nat) ↦ ec60404_825_1_1886 (ec60404_825_1_10008 m)

@[reducible] noncomputable def ec60404_825_1_10087 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_9832 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_10090 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_197) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_197 (ec60404_825_1_9790 m) ec60404_825_1_1380

@[reducible] noncomputable def ec60404_825_1_10092 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779105068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779105068) ec60404_825_1_165) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779105068) ec60404_825_1_165 (ec60404_825_1_9790 m) ec60404_825_1_1421

@[reducible] noncomputable def ec60404_825_1_10095 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_9844 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_10109 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_149) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_149 (ec60404_825_1_9790 m) ec60404_825_1_1458

@[reducible] noncomputable def ec60404_825_1_10119 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_182) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_182 (ec60404_825_1_9790 m) ec60404_825_1_1298

@[reducible] noncomputable def ec60404_825_1_10121 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_205 (ec60404_825_1_9844 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec60404_825_1_10139 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_825_1_237) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860456) ec60404_825_1_237 (ec60404_825_1_9844 z m) ec60404_825_1_1161

@[reducible] noncomputable def ec60404_825_1_10143 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2688187304232819416629348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819416629348) ec60404_825_1_74) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2688187304232819416629348) ec60404_825_1_74 (ec60404_825_1_9836 z m) ec60404_825_1_1353

@[reducible] noncomputable def ec60404_825_1_10146 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_825_1_129 (ec60404_825_1_9917 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_825_1_10157 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_825_1_132) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec60404_825_1_132 (ec60404_825_1_9844 z m) ec60404_825_1_1371

@[reducible] noncomputable def ec60404_825_1_10159 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_122) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_122 (ec60404_825_1_9844 z m) ec60404_825_1_1471

@[reducible] noncomputable def ec60404_825_1_10172 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_159) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_159 (ec60404_825_1_9844 z m) ec60404_825_1_1300

@[reducible] noncomputable def ec60404_825_1_10173 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_164) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_164 (ec60404_825_1_9844 z m) ec60404_825_1_1167

@[reducible] noncomputable def ec60404_825_1_10176 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25659969722222366047602140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25659969722222366047602140) ec60404_825_1_4) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25659969722222366047602140) ec60404_825_1_4 (ec60404_825_1_9844 z m) ec60404_825_1_1486

@[reducible] noncomputable def ec60404_825_1_10179 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860436) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860436) ec60404_825_1_242) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860436) ec60404_825_1_242 (ec60404_825_1_9844 z m) ec60404_825_1_1321

@[reducible] noncomputable def ec60404_825_1_10187 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2688187304232819305218248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819305218248) ec60404_825_1_41) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2688187304232819305218248) ec60404_825_1_41 (ec60404_825_1_9833 z m) ec60404_825_1_1225

@[reducible] noncomputable def ec60404_825_1_10193 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_231) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_231 (ec60404_825_1_9844 z m) ec60404_825_1_1265

@[reducible] noncomputable def ec60404_825_1_10204 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_825_1_323) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) ec60404_825_1_323 (ec60404_825_1_9790 m) (ec60404_825_1_8764 z)

@[reducible] noncomputable def ec60404_825_1_10207 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330803142676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) ec60404_825_1_226) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330803142676) ec60404_825_1_226 (ec60404_825_1_9869 z m) ec60404_825_1_1387

@[reducible] noncomputable def ec60404_825_1_10248 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2277) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2277 (ec60404_825_1_9777 m) (ec60404_825_1_9768 A z)

@[reducible] noncomputable def ec60404_825_1_10252 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_9974 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_10254 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2147) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2147 (ec60404_825_1_9777 m) (ec60404_825_1_9746 A z)

@[reducible] noncomputable def ec60404_825_1_10255 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2016) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2016 (ec60404_825_1_9777 m) (ec60404_825_1_9756 A z)

@[reducible] noncomputable def ec60404_825_1_10257 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) (ec60404_825_1_9844 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def ec60404_825_1_10273 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2276) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2276 (ec60404_825_1_9777 m) (ec60404_825_1_9753 A z)

@[reducible] noncomputable def ec60404_825_1_10276 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_681) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_681 (ec60404_825_1_9869 z m) (ec60404_825_1_8849 z)

@[reducible] noncomputable def ec60404_825_1_10282 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_193 (ec60404_825_1_10114 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec60404_825_1_10289 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_825_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z m : Nat) ↦ ec60404_825_1_631 (ec60404_825_1_10234 z m)

@[reducible] noncomputable def ec60404_825_1_10291 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686700) ec60404_825_1_89) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686700) ec60404_825_1_89 (ec60404_825_1_9965 m) ec60404_825_1_1211

@[reducible] noncomputable def ec60404_825_1_10296 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 633825179221532739319795961036900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 633825179221532739319795961036900) ec60404_825_1_151) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 633825179221532739319795961036900) ec60404_825_1_151 (ec60404_825_1_10005 m) ec60404_825_1_1428

@[reducible] noncomputable def ec60404_825_1_10303 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11805826133807176351748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11805826133807176351748) ec60404_825_1_72) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11805826133807176351748) ec60404_825_1_72 (ec60404_825_1_10019 z m) ec60404_825_1_1320

@[reducible] noncomputable def ec60404_825_1_10309 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) ec60404_825_1_188) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291816) ec60404_825_1_188 (ec60404_825_1_10009 z m) ec60404_825_1_1463

@[reducible] noncomputable def ec60404_825_1_10315 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611652267614343790604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611652267614343790604) ec60404_825_1_116) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611652267614343790604) ec60404_825_1_116 (ec60404_825_1_10019 z m) ec60404_825_1_1196

@[reducible] noncomputable def ec60404_825_1_10317 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_10069 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_10321 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_166) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_166 (ec60404_825_1_10040 z m) ec60404_825_1_1426

@[reducible] noncomputable def ec60404_825_1_10329 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779104968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779104968) ec60404_825_1_229) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779104968) ec60404_825_1_229 (ec60404_825_1_10013 z m) ec60404_825_1_1376

@[reducible] noncomputable def ec60404_825_1_10332 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_60) :=
  fun (A : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_60 (ec60404_825_1_10116 A m) ec60404_825_1_1474

@[reducible] noncomputable def ec60404_825_1_10335 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_338) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1500344357060624089572358314008743947631422429101468841706031193979355136) ec60404_825_1_338 (ec60404_825_1_10110 z m) ec60404_825_1_2306

@[reducible] noncomputable def ec60404_825_1_10336 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634760800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634760800) ec60404_825_1_430) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634760800) ec60404_825_1_430 ec60404_825_1_2123 (ec60404_825_1_10119 m)

@[reducible] noncomputable def ec60404_825_1_10337 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1887) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1887 (ec60404_825_1_10003 z m) (ec60404_825_1_9392 z)

@[reducible] noncomputable def ec60404_825_1_10340 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142610684313612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142610684313612) ec60404_825_1_297) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142610684313612) ec60404_825_1_297 (ec60404_825_1_9989 z m) (ec60404_825_1_8773 z)

@[reducible] noncomputable def ec60404_825_1_10345 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371800) ec60404_825_1_653) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371800) ec60404_825_1_653 (ec60404_825_1_9989 z m) (ec60404_825_1_9242 z)

@[reducible] noncomputable def ec60404_825_1_10350 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817380800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817380800) ec60404_825_1_397) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817380800) ec60404_825_1_397 ec60404_825_1_2123 (ec60404_825_1_10109 m)

@[reducible] noncomputable def ec60404_825_1_10351 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3014 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3014) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_3014 (ec60404_825_1_10158 z m)

@[reducible] noncomputable def ec60404_825_1_10352 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_10138 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_10359 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1817) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1817 (ec60404_825_1_10003 z m) (ec60404_825_1_9450 z)

@[reducible] noncomputable def ec60404_825_1_10361 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1934281311383406679634762000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1934281311383406679634762000) ec60404_825_1_412) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1934281311383406679634762000) ec60404_825_1_412 ec60404_825_1_2123 (ec60404_825_1_10090 m)

@[reducible] noncomputable def ec60404_825_1_10370 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79228162514264337597839048712400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_299) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79228162514264337597839048712400) ec60404_825_1_299 (ec60404_825_1_9989 z m) (ec60404_825_1_8789 z)

@[reducible] noncomputable def ec60404_825_1_10382 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779105068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779105068) ec60404_825_1_286) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779105068) ec60404_825_1_286 (ec60404_825_1_8603 z) (ec60404_825_1_10092 m)

@[reducible] noncomputable def ec60404_825_1_10383 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_139) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_139 (ec60404_825_1_10138 z m) ec60404_825_1_1169

@[reducible] noncomputable def ec60404_825_1_10389 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_153) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_153 (ec60404_825_1_10189 z m) ec60404_825_1_1198

@[reducible] noncomputable def ec60404_825_1_10395 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_376) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_376 ec60404_825_1_732 (ec60404_825_1_10193 z m)

@[reducible] noncomputable def ec60404_825_1_10403 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_107 (ec60404_825_1_10234 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_825_1_10413 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_333) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_333 (ec60404_825_1_10189 z m) (ec60404_825_1_8804 z)

@[reducible] noncomputable def ec60404_825_1_10418 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908692400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908692400) ec60404_825_1_318) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908692400) ec60404_825_1_318 (ec60404_825_1_10275 z m) ec60404_825_1_2949

@[reducible] noncomputable def ec60404_825_1_10423 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_232) :=
  fun (z m : Nat) ↦ ec60404_825_1_364 (ec60404_825_1_9833 z m) (ec60404_825_1_10121 z m)

@[reducible] noncomputable def ec60404_825_1_10431 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_9833 z m) (ec60404_825_1_10095 z m)

@[reducible] noncomputable def ec60404_825_1_10432 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_10333 z m) ec60404_825_1_1309

@[reducible] noncomputable def ec60404_825_1_10438 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_825_1_129 (ec60404_825_1_10347 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_825_1_10449 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_944) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_944 (ec60404_825_1_8483 z) (ec60404_825_1_10276 z m)

@[reducible] noncomputable def ec60404_825_1_10451 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_528) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_528 (ec60404_825_1_10275 z m) (ec60404_825_1_8719 z)

@[reducible] noncomputable def ec60404_825_1_10452 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_10035 z m) (ec60404_825_1_10037 m)

@[reducible] noncomputable def ec60404_825_1_10460 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_825_1_328) :=
  fun (z m : Nat) ↦ ec60404_825_1_541 (ec60404_825_1_10430 z m) ec60404_825_1_3026

@[reducible] noncomputable def ec60404_825_1_10462 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79228162514264337597839048712400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_611) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79228162514264337597839048712400) ec60404_825_1_611 ec60404_825_1_732 (ec60404_825_1_10370 z m)

@[reducible] noncomputable def ec60404_825_1_10467 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_344) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_344 (ec60404_825_1_8492 z) (ec60404_825_1_10321 z m)

@[reducible] noncomputable def ec60404_825_1_10468 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5131993944444473209520328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520328) ec60404_825_1_88) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5131993944444473209520328) ec60404_825_1_88 (ec60404_825_1_10333 z m) ec60404_825_1_1252

@[reducible] noncomputable def ec60404_825_1_10471 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5131993944444473209520428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5131993944444473209520428) ec60404_825_1_216) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5131993944444473209520428) ec60404_825_1_216 (ec60404_825_1_10333 z m) ec60404_825_1_1251

@[reducible] noncomputable def ec60404_825_1_10482 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_825_1_385) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860456) ec60404_825_1_385 (ec60404_825_1_9869 z m) (ec60404_825_1_10139 z m)

@[reducible] noncomputable def ec60404_825_1_10483 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec60404_825_1_10364 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec60404_825_1_10485 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_409) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_409 (ec60404_825_1_9833 z m) (ec60404_825_1_10173 z m)

@[reducible] noncomputable def ec60404_825_1_10486 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25659969722222366047602140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25659969722222366047602140) ec60404_825_1_371) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25659969722222366047602140) ec60404_825_1_371 (ec60404_825_1_9833 z m) (ec60404_825_1_10176 z m)

@[reducible] noncomputable def ec60404_825_1_10487 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_356) :=
  fun (z m : Nat) ↦ ec60404_825_1_8625 z (ec60404_825_1_10452 z m)

@[reducible] noncomputable def ec60404_825_1_10488 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_10069 m) (ec60404_825_1_10087 m)

@[reducible] noncomputable def ec60404_825_1_10490 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039645274238954326935580617201764066800209970325259841962084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_277) :=
  fun (A : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039645274238954326935580617201764066800209970325259841962084) ec60404_825_1_277 (ec60404_825_1_313 A) (ec60404_825_1_10332 A m)

@[reducible] noncomputable def ec60404_825_1_10491 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_276) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_276 (ec60404_825_1_9833 z m) (ec60404_825_1_10172 z m)

@[reducible] noncomputable def ec60404_825_1_10492 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec60404_825_1_417) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec60404_825_1_417 (ec60404_825_1_9869 z m) (ec60404_825_1_10157 z m)

@[reducible] noncomputable def ec60404_825_1_10496 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49808) ec60404_825_1_394) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49808) ec60404_825_1_394 ec60404_825_1_2159 (ec60404_825_1_10383 z m)

@[reducible] noncomputable def ec60404_825_1_10498 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626783334500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626783334500) ec60404_825_1_389) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626783334500) ec60404_825_1_389 ec60404_825_1_2123 (ec60404_825_1_10389 z m)

@[reducible] noncomputable def ec60404_825_1_10499 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2688187304232819305218248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819305218248) ec60404_825_1_343) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2688187304232819305218248) ec60404_825_1_343 (ec60404_825_1_9836 z m) (ec60404_825_1_10187 z m)

@[reducible] noncomputable def ec60404_825_1_10503 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_321) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_321 (ec60404_825_1_9833 z m) (ec60404_825_1_10159 z m)

@[reducible] noncomputable def ec60404_825_1_10511 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 801272036522109799547076226836976873929627528015307371100902400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1981) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_1981 (ec60404_825_1_9721 A z) (ec60404_825_1_10337 z m)

@[reducible] noncomputable def ec60404_825_1_10521 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_825_1_184) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec60404_825_1_184 (ec60404_825_1_9833 z m) (ec60404_825_1_10257 z m)

@[reducible] noncomputable def ec60404_825_1_10524 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113750424457584277478031118704731750400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1936) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113750424457584277478031118704731750400) ec60404_825_1_1936 (ec60404_825_1_9721 A z) (ec60404_825_1_10359 z m)

@[reducible] noncomputable def ec60404_825_1_10527 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 760590239244355679476345149849700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 760590239244355679476345149849700) ec60404_825_1_597) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 760590239244355679476345149849700) ec60404_825_1_597 ec60404_825_1_2123 (ec60404_825_1_10413 z m)

@[reducible] noncomputable def ec60404_825_1_10531 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1455501378520449377738075882033013360440899799555429881584800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2265) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_2265 (ec60404_825_1_9952 m) (ec60404_825_1_10254 A z m)

@[reducible] noncomputable def ec60404_825_1_10535 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046920275541477807421306217154341438895551410976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_656) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_656 (ec60404_825_1_10444 z m) ec60404_825_1_4794

@[reducible] noncomputable def ec60404_825_1_10538 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 519782828153278889401740860595118685386439456865617497310800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2400) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_2400 (ec60404_825_1_9952 m) (ec60404_825_1_10273 A z m)

@[reducible] noncomputable def ec60404_825_1_10539 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_9844 z m) (ec60404_825_1_10403 z m)

@[reducible] noncomputable def ec60404_825_1_10541 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340372799752098989274548461189192482713600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2177) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_2177 (ec60404_825_1_9952 m) (ec60404_825_1_10255 A z m)

@[reducible] noncomputable def ec60404_825_1_10548 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_825_1_624) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) ec60404_825_1_624 (ec60404_825_1_10009 z m) (ec60404_825_1_10204 z m)

@[reducible] noncomputable def ec60404_825_1_10550 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5718039430217118386340327138280228384137127468629472103532800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2370) :=
  fun (A : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_2370 (ec60404_825_1_9952 m) (ec60404_825_1_10248 A z m)

@[reducible] noncomputable def ec60404_825_1_10551 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2688187304232819416629348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2688187304232819416629348) ec60404_825_1_363) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2688187304232819416629348) ec60404_825_1_363 (ec60404_825_1_10003 z m) (ec60404_825_1_10143 z m)

@[reducible] noncomputable def ec60404_825_1_10552 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330803142676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) ec60404_825_1_339) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330803142676) ec60404_825_1_339 (ec60404_825_1_10014 z m) (ec60404_825_1_10207 z m)

@[reducible] noncomputable def ec60404_825_1_10553 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_825_1_93) :=
  fun (z m : Nat) ↦ ec60404_825_1_348 (ec60404_825_1_10094 z m) (ec60404_825_1_10252 z m)

@[reducible] noncomputable def ec60404_825_1_10567 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333553426903752286445290412080134881520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1256) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_1256 (ec60404_825_1_8489 z) (ec60404_825_1_10449 z m)

@[reducible] noncomputable def ec60404_825_1_10572 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_825_1_162) :=
  fun (z m : Nat) ↦ ec60404_825_1_373 (ec60404_825_1_10088 z m) (ec60404_825_1_10282 z m)

@[reducible] noncomputable def ec60404_825_1_10582 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_825_1_395) :=
  fun (z m : Nat) ↦ ec60404_825_1_588 (ec60404_825_1_9869 z m) (ec60404_825_1_10423 z m)

@[reducible] noncomputable def ec60404_825_1_10583 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210190950131452491480846273341030500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1055) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210190950131452491480846273341030500) ec60404_825_1_1055 (ec60404_825_1_8483 z) (ec60404_825_1_10451 z m)

@[reducible] noncomputable def ec60404_825_1_10584 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79228162514264337597839048712400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79228162514264337597839048712400) ec60404_825_1_1016) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79228162514264337597839048712400) ec60404_825_1_1016 ec60404_825_1_2123 (ec60404_825_1_10462 z m)

@[reducible] noncomputable def ec60404_825_1_10590 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611652267614343790604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611652267614343790604) ec60404_825_1_293) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611652267614343790604) ec60404_825_1_293 (ec60404_825_1_9974 z m) (ec60404_825_1_10315 z m)

@[reducible] noncomputable def ec60404_825_1_10591 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77973373119256425117500330140355628429667935618120210186720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_650) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_650 ec60404_825_1_2123 (ec60404_825_1_10491 z m)

@[reducible] noncomputable def ec60404_825_1_10592 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 389866865596282125587501650701778142148339678090600972290400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_512) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_512 ec60404_825_1_2123 (ec60404_825_1_10503 z m)

@[reducible] noncomputable def ec60404_825_1_10594 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347596) ec60404_825_1_595) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347596) ec60404_825_1_595 (ec60404_825_1_8599 z) (ec60404_825_1_10467 z m)

@[reducible] noncomputable def ec60404_825_1_10595 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41018483035779104968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41018483035779104968) ec60404_825_1_365) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41018483035779104968) ec60404_825_1_365 (ec60404_825_1_10003 z m) (ec60404_825_1_10329 z m)

@[reducible] noncomputable def ec60404_825_1_10603 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25991124373085475039166776713451876143222645206040070062380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_582) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_582 ec60404_825_1_2123 (ec60404_825_1_10485 z m)

@[reducible] noncomputable def ec60404_825_1_10604 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259911243730854750391665691610191007752227268983535304707900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_607) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259911243730854750391665691610191007752227268983535304707900) ec60404_825_1_607 (ec60404_825_1_9833 z m) (ec60404_825_1_10395 z m)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

variable {R : RingSh S}

instance instCoeFunPairingForallLinearMapStalkIdStalk {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}


section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

end Criterion

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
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

variable {V : Type} {G : Map V}

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d

  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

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
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_GrammarSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Grammar

end Grammar

/-- Assembly node. -/
def PatchImpliesCompression : Prop := PatchRule → HasCompression

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

/-! ### Factorization of numerical values -/

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

namespace Boundary

variable {φ : Stubs k → Stubs k} {l : ℕ}

def get (y : Boundary φ l) (i : I) (s : Fin (k i)) := y.msg ⟨i,s⟩

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)

instance instFintypeOfFinite [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

end Boundary

open Classical

end Window

/-! ### Terminal and cost statistics on assemblies -/

/-! ### Counting soups and tuples of soups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule

namespace Network

variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state

abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule

def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

open Classical in
def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub (d) (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting -/

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr

structure Joint (A : Network V) (B : Network W) (l : List (Dart V))
    (p : Dart V) (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  first : A.Good (l ++ p::r)
  second : B.Good (q::t)

namespace Joint

open Classical

variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t) : List (Dart (V ⊕ W)) :=
  l.map left ++ t.map right ++ r.map left

def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left (A.graph.flip (v,i))
  | (.inr w, i) => if (w,i) = q then left p else right (B.graph.flip (w,i))

theorem swap_left (d : Dart V) :
    J.swap (left d) = if d = p then right q else left (A.graph.flip d) := rfl

theorem swap_right (d : Dart W) :
    J.swap (right d) = if d = q then left p else right (B.graph.flip d) := rfl

theorem darts {P : Dart (V ⊕ W) → Prop}
    (h₁ : ∀ d, P (left d)) (h₂ : ∀ d, P (right d)) : ∀ d, P d
  | (.inl v,i) => h₁ (v,i)
  | (.inr w,i) => h₂ (w,i)

def graft : Network (V ⊕ W) where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    apply darts
    · intro d
      by_cases h : d = p
      · simp [h, swap_left, swap_right]
      have h' : A.graph.flip d ≠ p := by
        rw [← J.first.stub p (by simp)]
        exact fun e => h (A.graph.involutive.injective e)
      simp [swap_left, h, h']
    · intro d
      by_cases h : d = q
      · simp [h, swap_right, swap_left]
      have h' : B.graph.flip d ≠ q := by
        rw [← J.second.stub q (by simp)]
        exact fun e => h (B.graph.involutive.injective e)
      simp [swap_right, h, h']⟩

def split : J.graft.States ≃ A.States × B.States :=
  Equiv.sumPiEquivProdPi _

end Joint

/-! ## Becoming a piece -/

variable (A : Network V)

def rename (e : V ≃ W) : Network W :=
  ⟨A.graph.rename e, A.rule ∘ e.symm⟩

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

variable {w s : ℕ}

namespace Node

def legs (k : ℕ) : List (Dart Unit) := (List.ofFn port).take k

@[simp] theorem mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · rintro h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    simp only [legs, List.getElem_take, List.getElem_ofFn, port, Prod.mk.injEq,
      true_and] at e
    subst p
    simp [legs] at hi
    exact hi.1
  · intro h
    have hl : p.val < (legs k).length := by simp [legs, h, p.isLt]
    exact List.mem_iff_getElem.mpr ⟨p.val,hl,by simp only [legs, List.getElem_take, List.getElem_ofFn, Fin.eta]⟩

variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)

/-- A one-vertex network. Assign each state the signal list `f`. -/
def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }

end Node

variable {d : ℕ}

/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i

/-! ## Cut compression -/

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}

def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening

Induct on energy / strand chunk size. Each uncrossing step
calls the crossing rule at a prescribed precision, then applies the
induction at higher precision chosen to absorb both term count and
height. This yields the pre-clipping approximation by narrow pieces,
without exponent bounds.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

open Filter

namespace Polygon

open Crossing

variable {N w s k C B : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)

open Classical in
def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }

def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Public summary coordinates -/

variable (s : Scale)

/-! ## Encoding budget and profile entropy -/

variable {s}

namespace Starter

variable (A : Starter s)

set_option maxRecDepth 4000000 in
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

/-- Serialize the key again for each packet, padding with zeros. -/
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-! ## Slab inputs -/

abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess (n : Index s) := A.Field n × A.Vec

variable (n : Index s)

abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)

def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩

def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)

def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0

/-! ## Canonical formatting -/

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

/-! ## Grid compilation -/

end Starter

/-! ## The compressed stage -/

structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.costGate

def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)

def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

/-! ## Exposing the grammar executions inward of bundle value -/

abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)

def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

/-- Anchor position in every slot. -/
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Starter

variable (A : Starter s)

abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

def Anchor (t : E.Tile) := E.position t = some (first s)

/-- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

def address (t : E.Tile) := addressEmb _ (E.slot t)

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

/-! ## Checking the knitting, on padded colors -/

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

variable {V : Type} [Fintype V]

/-! ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

/-! ### Validity of an aggregate -/

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}
structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v

theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _

theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]

variable [DecidableEq I] [Fintype V]

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

variable {G : Map V} {n p : V → I}

theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩

theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => ite_eq_right (not_exists.mp hn d)
  omega

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

/-- Predicate isolating the sufficient properties of a round. -/
structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i

variable {f : I → I} {Q : ℕ}

theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi

theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [ite_eq_left hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]

theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)

theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp

theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]

theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1

theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl

theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add

  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp

theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [ite_eq_left ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [ite_eq_right ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega

theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]

  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)

theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp

theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [ite_eq_right e, add_zero]
    split <;> omega

theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [ite_eq_right hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, ite_eq_right hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le

  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega

/-! ## Iterating -/

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

namespace Parent

variable {M : ℕ}

/-- Distance and uphill port. -/
abbrev Label (M : ℕ) := Fin M × Port

def depth (c : Label M) : ℕ := c.1.val

def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)

variable {G : Map V} {root : V → Bool} {p : V → Label M}

inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)

theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl

theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e

theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩

theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)

theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)

theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)

/-- Uphill along port `i`. -/
abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2

def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2

instance instDecidableChild {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance

theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)

theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc

/-- Induct from root(s) toward leaves. -/
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by

  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i

variable {s wt : V → ℕ}

theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl

theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)

theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, ite_eq_left hc] at single
  exact single.trans (Nat.le_add_left ..)

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (ite_eq_left e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])

variable {n : V → ℕ}

theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v

theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega

theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, ite_eq_right hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, ite_eq_left hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er

  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt

/-! ## Packaging the local certificates -/

abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u

theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)

variable {t u : ℕ}

def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0

def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i

def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)

theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩

theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorBlock
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling block rules with aggregates to local tests

At a given connected partition, we wish to assign a header to each block
uniquely determined by equations involving certain totals in the block. A
vertex's contribution may depend on block names and headers at itself and
neighbors.

We compile the system into local constraints on auxiliary vertex-level
labels. Replicate headers on blocks, and use sum certificates via the
leaders in the induced maps of the blocks.

Even absent blocks have equations in the semantics; this doesn't entail
cost as there the aggregates are zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function Finset

namespace Block

variable {M : ℕ} {V A : Type}

/-- Restrict to one's block: ignore external edges (replace by stubs). -/
def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩

theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]

variable {G : Map V} {n p : V → Fin M}

theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩

section aggregate
variable {B : ℕ} (S : SumScheme M B)

def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)

def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)

theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩

variable [Fintype V]

theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i

theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

end aggregate

/-- A system of equations for the headers. -/
structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop

variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)

abbrev Label (A St : Type) := A × (St → S.alphabet)

def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)

variable {S R} {c : V → Label S A St}

theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]

theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s

variable [Fintype V]

theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dite_eq_left e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dite_eq_right e]
    exact h₀ok i

variable (S)

theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v

end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i

def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j

def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)

theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec

  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)

theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)

variable {G p Q} {f : Fin M → Fin M}

theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]

theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega

theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)

theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

open Classical in
def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

theorem totalVol (i) : total G p Q h i none = vol p i := rfl

open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl

theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]

theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl

theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [ite_eq_left]; rfl
  · exact fun _ _ e => by rw [ite_eq_right]; exact e

theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [ite_eq_right]; exact fun e => hj e.1

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl

theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))

/-! ## Local certificate -/

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_LaurentSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

class LaurentMultiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : LaurentLift I X} {Y : I → ℤ} {w : ℝ}
      (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
      (hY : IsTarget L (E.leading fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, E.Price L T (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b → PairVanishes f θ a b

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- Amplification with the minimal confusability relation. -/
def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Table
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-error bookkeeping: tables with split budgets

A table giving an exact tensor expansion carries two filtrations,
on rows and columns respectively:

* The row sums can have a small archimedean norm (we do **not**
  need this entry-by-entry in the row).
* Every entry can have a divisibility guarantee.

In powers we first discard rows of large archimedean exponent (small
in the whole row), then entries of large divisibility exponent. To
make this useful we want all the remaining entries cheap, which is
most cleanly maintained using a price bound affine in the two exponents.

`Table.discount` turns such estimates for a single block into a
`BlockDiscount`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

/-! ## Divisibility with signed exponents -/

/-! ## Table powers -/

namespace Table

variable {I J X : Type}

def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_AmplifyPrice
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying the price saving

Here we use the geometric amplifier as a black box. We deduce that,
if the block obstruction is valid, the discounted modular
approximations are impossible.

The price bound we track is affine-linear in the two error exponents of
the table. The coefficients are scaled down in the packing, so we can
allow arbitrarily large precision in the final block problem by choosing
a sufficiently large amplification ratio. Meanwhile, the number of terms
in the table-expansion for a block is controlled by taking a sufficiently
large initial tensor power (where we feed in the hypothesis).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}

namespace Table

/-! ## Surviving the push

A table survives if its row estimates are strong enough to give
row estimates after pushing through a route. We allow transforming
the table depending on the route and a modest loss on the estimates
(to be absorbed by the amplification ratio).

There will be two versions:

* ℓ¹-error with the minimal confusability relation (below)
* Frobenius error with support cosets and random transformations
  (later file)

All price and two-error bookkeeping is common.
-/

variable [Fintype I] [Fintype J]

/-- An exact expansion of the zero-one target satisfying
divisibility and the affine price bound. -/
structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β

/-- We can satisfy the row estimates after pushing, with
a loss of (#rows times output dimension). -/
def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))

/-- Survival also in products. -/
def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))

end Table

open Filter

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace Label
variable (t : Label)

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

namespace Book
variable (b : Book)

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

def cost : ℝ := ∑ i, (b.lab i).cost

/-- Representable at cost `w`. -/
def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)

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

/-- Can extract copies of `W` from an array at placements `f`. -/
def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

/-- What we need of a single grid. -/
def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Final
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v

def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z

def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)

variable (o : Plane)

def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)

def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))

def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖

/-! ## Pricing the protocol -/

def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

variable (f : Side → Plane)

def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)

/-- Auxiliary triangle budget, including halo. -/
def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A

/-! ## The wire length estimate -/

def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖

def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)

/-! ## Finishing -/

open Filter

end Robust.Label

open Robust

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

variable {v : Traj S m → ℝ}

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf

lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))

variable [Fintype S] [Nonempty S]

lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)

lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]

/-! ### Ordinary sums -/

omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩

  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _

section Strict

variable {w : Traj S .strict → ℝ}

lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]

  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i

lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc

def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _

end Strict

/-! ### The family for metric geometry -/

lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)

lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩

section Geometry
variable [PriceGeometry]

lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]

def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws

def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩

variable [MetricResults]

lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩

end Geometry

/-! ### Upper bounds from the synthetic predicate -/

lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]

variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}

/-- One wire network, possibly using sites outside the terminals.
Extend the price to all sites used, keeping the Lipschitz bound. -/
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]

theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp <;> ring)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Block
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The block obstruction

We suppose that in modular mode, prices realizing the plane are available.
Then fixed-alphabet block discounts at every precision and entropy would
give a modular transaction comparing a product of wires to a strictly
cheaper basket of wires. This contradiction establishes `BlockObstruction`.

For each requested rate, we pass through the discount's alphabet
as an intermediate supply. It is obtained by a *strict* transaction
from the cheaper basket, using our pricing of the synthetic predicate
and tropical comparison. Thus the complex tensors in the alphabet
don't have to be resources in modular mode.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter
variable {S : Type}

/-- A wire basket, at Euclidean budget P. -/
def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP

open Classical

section Budget

variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]

variable [Nonempty S] [PriceGeometry]

variable [MetricResults]

include hp in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g

end Budget

/-! ### Block simulations -/

namespace Discount

structure Model (S : Type) (W : Wires Plane) where
  p : S → Plane
  inj : Function.Injective p
  f : Plane → S
  eq : ∀ x ∈ endpoints W, p (f x) = x

variable {W : Wires Plane} (M : Model S W)

abbrev target := (Raw.wires W).map M.f

lemma layout_target : (target M).lay.map M.p = W.layout := by
  change ((W.layout).map M.f).map M.p = _
  rw [← Layout.map_comp]
  simp [Wires.layout, Layout.wire, M.eq _ (src_mem W _), M.eq _ (dst_mem W _)]

variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)

abbrev block := Raw.pi (fun _ : D.H => target M)

abbrev letter (i : {i // D.z i ≠ 0}) :=
  Raw.of (block M D).lay (D.z i) i.property

lemma letter_tp (i) :
    TP ((letter M D i).lay.map M.p) (letter M D i).val (D.price i) := by
  change TP ((Layout.pi fun _ => (target M).lay).map M.p) (D.z i) _
  rw [Layout.map_pi, layout_target]
  exact D.tp i

variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]

include M in
lemma price_nonneg (i : D.I) (hi : D.z i ≠ 0) : 0 ≤ D.price i :=
  nonneg_of_tp M.inj (letter_tp M D ⟨i, hi⟩)

variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)

def alphabet : Basket S .strict {i // D.z i ≠ 0} where
  letter i := (letter M D i).obj
  allowed _ := Obj.allowed_strict _
  weight i := (D.price i + (Fintype.card D.H)* (δ/4)) / (W.cost-δ/2)
  pos i := div_pos (add_pos_of_nonneg_of_pos (price_nonneg M D i i.property)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity))) hP

end Discount

open Discount

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

variable {X Y R R' : Type}

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

/-! ## A charge calculus (compare TP) -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end


