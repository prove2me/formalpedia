-- Prove2me | Definitions.hex_76.hex_5c.Def_OAIQ847CP008
-- name    : OAIQ847CP008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:15:09.848479+00:00
-- url     : https://prove2.me/theorems/765cf3eb-253d-5811-a220-b682eccca048
-- title:
--   Definitions bundle OAIQ847CP008 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2267 declarations of OpenAI's Lean: 2255 definitions and 12 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1009`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1011`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1019`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1020`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1021`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1025`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1028`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1031`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1037`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1038`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1041`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1047`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_109`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1095`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_110`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_113`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1150`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1237`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1238`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1239`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1265`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_129`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1294`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1398`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1424`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1437`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_144`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1456`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1476`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1523`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1528`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1575`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_175`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_178`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_194`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_196`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1961`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_202`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_206`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_212` and 2215 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean), [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP001`, `OAIQ847CP002` and `OAIQ847CP003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP013`, `OAIQ847CP014` and `OAIQ847CP015`; the statements `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9254_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9404_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9548_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9549_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9610_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3640_q847` and `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3709_q847`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_af.hex_47.Def_OAIQ847CP001
import Definitions.hex_96.hex_79.Def_OAIQ847CP002
import Definitions.hex_6a.hex_1d.Def_OAIQ847CP003

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_430_1_126 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec60404_430_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec60404_430_1_64

@[reducible] noncomputable def ec60404_430_1_132 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec60404_430_1_64

@[reducible] noncomputable def ec60404_430_1_147 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 → Nat → Prop :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_430_1_64

@[reducible] noncomputable def ec60404_430_1_152 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec60404_430_1_64

@[reducible] noncomputable def ec60404_430_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_294 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_301 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_305 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_314 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_317 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_318 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_320 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 125829120) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_328 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_332 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14413824) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_335 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_337 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3145728) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_341 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18087936) ec60404_430_1_182

@[reducible] noncomputable def ec60404_430_1_366 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_430_1_320

@[reducible] noncomputable def ec60404_430_1_437 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_430_1_302

@[reducible] noncomputable def ec60404_430_1_456 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  ec60404_430_1_132 ec60404_430_1_152

@[reducible] noncomputable def ec60404_430_1_692 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  ec60404_430_1_456 ec60404_430_1_152

@[reducible] noncomputable def ec60404_430_1_799 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_430_1_749

@[reducible] noncomputable def ec60404_430_1_987 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  ec60404_430_1_132 ec60404_430_1_692 ec60404_430_1_692

@[reducible] noncomputable def ec60404_430_1_1501 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  ec60404_430_1_132 ec60404_430_1_987 ec60404_430_1_987

@[reducible] noncomputable def ec60404_430_1_2012 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  ec60404_430_1_132 ec60404_430_1_1501 ec60404_430_1_1501

@[reducible] noncomputable def ec60404_430_1_2411 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_430_1_64 :=
  ec60404_430_1_132 ec60404_430_1_2012 ec60404_430_1_2012

@[reducible] noncomputable def ec60404_430_1_3398 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_430_1_3377 z m)

@[reducible] noncomputable def ec60404_430_1_3408 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ ec60404_430_1_574 (ec60404_430_1_3398 z m)

@[reducible] noncomputable def ec60404_430_1_3414 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_66 (ec60404_430_1_3398 z m)

@[reducible] noncomputable def ec60404_430_1_3442 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_430_1_2875 z (ec60404_430_1_3414 z m)

@[reducible] noncomputable def ec60404_430_1_3448 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec60404_430_1_3410 m)

@[reducible] noncomputable def ec60404_430_1_3521 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec60404_430_1_3450 z m)

@[reducible] noncomputable def ec60404_430_1_3578 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec60404_430_1_3509 z m)

@[reducible] noncomputable def ec60404_430_1_3588 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_430_1_3578 z m)

@[reducible] noncomputable def ec60404_825_1_38 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false A

@[reducible] noncomputable def ec60404_825_1_253 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_259 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_267 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_269 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_271 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_825_1_313 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_38 A)

@[reducible] noncomputable def ec60404_825_1_314 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec60404_825_1_171

@[reducible] noncomputable def ec60404_825_1_375 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 → Nat → Prop :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_825_1_171

@[reducible] noncomputable def ec60404_825_1_384 :
    Nat → Real → Real :=
  fun (dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_260 dk)

@[reducible] noncomputable def ec60404_825_1_393 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec60404_825_1_171

@[reducible] noncomputable def ec60404_825_1_413 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec60404_825_1_171 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec60404_825_1_171

@[reducible] noncomputable def ec60404_825_1_448 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_825_1_271

@[reducible] noncomputable def ec60404_825_1_449 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec60404_825_1_269

@[reducible] noncomputable def ec60404_825_1_450 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_271

@[reducible] noncomputable def ec60404_825_1_459 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_825_1_269

@[reducible] noncomputable def ec60404_825_1_465 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec60404_825_1_261

@[reducible] noncomputable def ec60404_825_1_468 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_261

@[reducible] noncomputable def ec60404_825_1_471 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_825_1_255

@[reducible] noncomputable def ec60404_825_1_472 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_267

@[reducible] noncomputable def ec60404_825_1_476 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec60404_825_1_268

@[reducible] noncomputable def ec60404_825_1_480 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_825_1_269

@[reducible] noncomputable def ec60404_825_1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec60404_825_1_268

@[reducible] noncomputable def ec60404_825_1_485 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_825_1_270

@[reducible] noncomputable def ec60404_825_1_486 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_259

@[reducible] noncomputable def ec60404_825_1_489 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec60404_825_1_255

@[reducible] noncomputable def ec60404_825_1_490 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec60404_825_1_255

@[reducible] noncomputable def ec60404_825_1_491 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_825_1_259

@[reducible] noncomputable def ec60404_825_1_492 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec60404_825_1_268

@[reducible] noncomputable def ec60404_825_1_538 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_825_1_313 A)

@[reducible] noncomputable def ec60404_825_1_613 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_313 A)

@[reducible] noncomputable def ec60404_825_1_646 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_683 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 318900273152) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_685 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 386853310752593408664010752) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_691 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_693 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_696 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6476087596560882914557977) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_704 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_709 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5902913066903585947648) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_710 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 386853310752593408664010751) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_720 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_727 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_731 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6476087596560882914557952) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_732 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_734 :
    Real → Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_825_1_613 A)

@[reducible] noncomputable def ec60404_825_1_736 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 122190332010582695215104) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_742 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10254620758944776192) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_747 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30053267802166645590327321) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_749 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54263808) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_752 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1864476501626322944) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_753 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 207) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_757 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_760 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1107670759912767488) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_761 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 233059562703290368) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_767 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3756658475270830698790912) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_770 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1282998486111118302380032) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_772 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 72592310921643129044992) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_776 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12352156823274389504) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_778 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_785 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 672046826058204826304512) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_801 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_802 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16503117185024) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_804 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9007130534215680) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_806 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14413824) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_810 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1282998486111118302380057) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_811 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_812 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 137437904896) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_813 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_823 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_825 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_829 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1081548287811518464) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_830 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20899448300240896) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_831 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 251817984) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_833 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3556206706688) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_837 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4866048) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_839 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_846 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 57322059254010478592) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_847 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 809510949570110364319744) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_848 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30053267802166645590327296) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_851 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45035652671078400) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_852 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2951456533451792973824) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_855 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_857 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 580738487373145032359936) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_869 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_825_1_727

@[reducible] noncomputable def ec60404_825_1_982 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_825_1_844

@[reducible] noncomputable def ec60404_825_1_1120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_758

@[reducible] noncomputable def ec60404_825_1_1121 :
    Real → Real → Real :=
  fun (A : Real) ↦ ec60404_825_1_575 (ec60404_825_1_38 A)

@[reducible] noncomputable def ec60404_825_1_1122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_727

@[reducible] noncomputable def ec60404_825_1_1136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_706

@[reducible] noncomputable def ec60404_825_1_1138 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  ec60404_825_1_393 ec60404_825_1_314

@[reducible] noncomputable def ec60404_825_1_1149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_840

@[reducible] noncomputable def ec60404_825_1_1183 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec60404_825_1_727 (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_1370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_825_1_485 ec60404_825_1_259

@[reducible] noncomputable def ec60404_825_1_1412 :
    Nat → Real :=
  fun (dk : Nat) ↦ ec60404_825_1_384 dk ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_1719 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec60404_825_1_1122 (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_1766 :
    Real → Real :=
  fun (A : Real) ↦ ec60404_825_1_734 A ec60404_825_1_450

@[reducible] noncomputable def ec60404_825_1_1767 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_1530 da dk)

@[reducible] noncomputable def ec60404_825_1_1786 :
    Real :=
  ec60404_825_1_869 ec60404_825_1_486

@[reducible] noncomputable def ec60404_825_1_1806 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  ec60404_825_1_1138 ec60404_825_1_314

@[reducible] noncomputable def ec60404_825_1_1907 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_1767 da dk)

@[reducible] noncomputable def ec60404_825_1_1909 :
    Real → Real :=
  fun (A : Real) ↦ ec60404_825_1_1121 A ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_1919 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_825_1_1183 (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_1920 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_1786

@[reducible] noncomputable def ec60404_825_1_1992 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_1891 da dk)

@[reducible] noncomputable def ec60404_825_1_2003 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec60404_825_1_1786 (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_2008 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_825_1_1719 (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_2017 :
    Nat → Real :=
  fun (dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_1979 dk)

@[reducible] noncomputable def ec60404_825_1_2099 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec60404_825_1_1920 (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_2123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_2021

@[reducible] noncomputable def ec60404_825_1_2150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_825_1_2021

@[reducible] noncomputable def ec60404_825_1_2159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec60404_825_1_2021

@[reducible] noncomputable def ec60404_825_1_2161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_2021

@[reducible] noncomputable def ec60404_825_1_2171 :
    Nat → Real :=
  fun (dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_2017 dk)

@[reducible] noncomputable def ec60404_825_1_2190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_825_1_2159

@[reducible] noncomputable def ec60404_825_1_2201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2216 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_825_1_2003 (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_2231 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2244 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2247 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_825_1_1907 da dk) ec60404_825_1_472

@[reducible] noncomputable def ec60404_825_1_2252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_825_1_2159

@[reducible] noncomputable def ec60404_825_1_2264 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2271 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2272 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec60404_825_1_2159

@[reducible] noncomputable def ec60404_825_1_2297 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_825_1_2193

@[reducible] noncomputable def ec60404_825_1_2300 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_825_1_2193

@[reducible] noncomputable def ec60404_825_1_2375 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_2193

@[reducible] noncomputable def ec60404_825_1_2384 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_825_1_2193

@[reducible] noncomputable def ec60404_825_1_2404 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_825_1_2303

@[reducible] noncomputable def ec60404_825_1_2407 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_825_1_2099 (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_2416 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_825_1_2303

@[reducible] noncomputable def ec60404_825_1_2528 :
    Real → Real :=
  ec60404_825_1_575 ec60404_825_1_2123

@[reducible] noncomputable def ec60404_825_1_2549 :
    Nat → Real → Real :=
  fun (dk : Nat) (A : Real) ↦ ec60404_825_1_734 A (ec60404_825_1_2171 dk)

@[reducible] noncomputable def ec60404_825_1_2615 :
    Real :=
  ec60404_825_1_869 ec60404_825_1_2161

@[reducible] noncomputable def ec60404_825_1_2729 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_825_1_461 ec60404_825_1_2404

@[reducible] noncomputable def ec60404_825_1_2738 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_869 (ec60404_825_1_2247 da dk)

@[reducible] noncomputable def ec60404_825_1_2739 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_825_1_757 ec60404_825_1_2194

@[reducible] noncomputable def ec60404_825_1_2743 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_825_1_732 ec60404_825_1_2206

@[reducible] noncomputable def ec60404_825_1_2780 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_825_1_2615 (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_2809 :
    Real :=
  ec60404_825_1_869 ec60404_825_1_2375

@[reducible] noncomputable def ec60404_825_1_2822 :
    Real :=
  ec60404_825_1_2528 ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_2838 :
    Nat → Nat → Real → Prop :=
  fun (da dk : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec60404_825_1_2738 da dk) (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_2865 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  ec60404_825_1_393 ec60404_825_1_1806 ec60404_825_1_1806

@[reducible] noncomputable def ec60404_825_1_2971 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_2903

@[reducible] noncomputable def ec60404_825_1_2973 :
    Nat → Real → Real :=
  fun (dk : Nat) (A : Real) ↦ ec60404_825_1_869 (ec60404_825_1_2549 dk A)

@[reducible] noncomputable def ec60404_825_1_2985 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_825_1_2780 (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_2991 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_825_1_2903

@[reducible] noncomputable def ec60404_825_1_3069 :
    Nat → Nat → Nat → Prop :=
  fun (da dk i : Nat) ↦ ec60404_825_1_2838 da dk (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_3329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_825_1_2161 ec60404_825_1_2375

@[reducible] noncomputable def ec60404_825_1_3343 :
    Real :=
  ec60404_825_1_2300 ec60404_825_1_2271

@[reducible] noncomputable def ec60404_825_1_3394 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_825_1_2809 (ec60404_825_1_1766 A)

@[reducible] noncomputable def ec60404_825_1_3444 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_3394 A)

@[reducible] noncomputable def ec60404_825_1_3457 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_3394 A)

@[reducible] noncomputable def ec60404_825_1_3482 :
    Real → Real → Prop :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_825_1_3394 A) (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_3484 :
    Real → Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_825_1_3444 A)

@[reducible] noncomputable def ec60404_825_1_3549 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_3501

@[reducible] noncomputable def ec60404_825_1_3600 :
    Real :=
  ec60404_825_1_869 ec60404_825_1_3329

@[reducible] noncomputable def ec60404_825_1_3645 :
    Real → Nat → Prop :=
  fun (A : Real) (i : Nat) ↦ ec60404_825_1_3482 A (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_3683 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_3597

@[reducible] noncomputable def ec60404_825_1_3693 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_3600

@[reducible] noncomputable def ec60404_825_1_3718 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_825_1_3600 (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_3748 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_825_1_3693

@[reducible] noncomputable def ec60404_825_1_3864 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_825_1_3718 (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_4174 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  ec60404_825_1_393 ec60404_825_1_2865 ec60404_825_1_2865

@[reducible] noncomputable def ec60404_825_1_4601 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_4543

@[reducible] noncomputable def ec60404_825_1_4661 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_4601

@[reducible] noncomputable def ec60404_825_1_4711 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_825_1_4661

@[reducible] noncomputable def ec60404_825_1_4780 :
    Real → Real :=
  ec60404_825_1_575 ec60404_825_1_4601

@[reducible] noncomputable def ec60404_825_1_4910 :
    Real :=
  ec60404_825_1_4780 ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_5283 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_825_1_2375 ec60404_825_1_4711

@[reducible] noncomputable def ec60404_825_1_5819 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  ec60404_825_1_393 ec60404_825_1_4174 ec60404_825_1_4174

@[reducible] noncomputable def ec60404_825_1_7236 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_825_1_171 :=
  ec60404_825_1_393 ec60404_825_1_5819 ec60404_825_1_5819

@[reducible] noncomputable def ec60404_825_1_8444 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_1767 da dk

@[reducible] noncomputable def ec60404_825_1_8451 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_1992 da dk

@[reducible] noncomputable def ec60404_825_1_8452 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_2738 da dk

@[reducible] noncomputable def ec60404_825_1_8470 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_1907 da dk

@[reducible] noncomputable def ec60404_825_1_8489 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_119 z)

@[reducible] noncomputable def ec60404_825_1_8492 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_119 z)

@[reducible] noncomputable def ec60404_825_1_8508 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_825_1_119 z)

@[reducible] noncomputable def ec60404_825_1_8525 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8531 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_2528 (ec60404_825_1_8487 z)

@[reducible] noncomputable def ec60404_825_1_8534 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8492 z)

@[reducible] noncomputable def ec60404_825_1_8548 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8483 z)

@[reducible] noncomputable def ec60404_825_1_8549 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8551 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8509 z)

@[reducible] noncomputable def ec60404_825_1_8552 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_4780 (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8553 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ ec60404_825_1_575 (ec60404_825_1_8531 z)

@[reducible] noncomputable def ec60404_825_1_8558 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8487 z)

@[reducible] noncomputable def ec60404_825_1_8559 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54) (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8560 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8483 z)

@[reducible] noncomputable def ec60404_825_1_8561 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 44) (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8562 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_8483 z)

@[reducible] noncomputable def ec60404_825_1_8569 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8525 z ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_8572 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8488 z)

@[reducible] noncomputable def ec60404_825_1_8575 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8509 z)

@[reducible] noncomputable def ec60404_825_1_8576 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8525 z ec60404_825_1_2244

@[reducible] noncomputable def ec60404_825_1_8578 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8509 z)

@[reducible] noncomputable def ec60404_825_1_8579 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8506 z)

@[reducible] noncomputable def ec60404_825_1_8580 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_825_1_8503 z)

@[reducible] noncomputable def ec60404_825_1_8581 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8534 z ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_8584 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_825_1_8506 z)

@[reducible] noncomputable def ec60404_825_1_8587 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8483 z)

@[reducible] noncomputable def ec60404_825_1_8588 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8503 z)

@[reducible] noncomputable def ec60404_825_1_8590 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53) (ec60404_825_1_8492 z)

@[reducible] noncomputable def ec60404_825_1_8592 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8594 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8595 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8488 z)

@[reducible] noncomputable def ec60404_825_1_8596 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53) (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8597 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8485 z)

@[reducible] noncomputable def ec60404_825_1_8598 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8599 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8492 z)

@[reducible] noncomputable def ec60404_825_1_8600 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_8483 z)

@[reducible] noncomputable def ec60404_825_1_8601 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8485 z)

@[reducible] noncomputable def ec60404_825_1_8602 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8509 z) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_8603 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8506 z)

@[reducible] noncomputable def ec60404_825_1_8605 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 44) (ec60404_825_1_8492 z)

@[reducible] noncomputable def ec60404_825_1_8606 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8502 z)

@[reducible] noncomputable def ec60404_825_1_8607 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8608 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8489 z)

@[reducible] noncomputable def ec60404_825_1_8611 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8503 z)

@[reducible] noncomputable def ec60404_825_1_8614 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8615 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8619 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8531 z)

@[reducible] noncomputable def ec60404_825_1_8623 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8608 z)

@[reducible] noncomputable def ec60404_825_1_8627 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8549 z ec60404_825_1_840

@[reducible] noncomputable def ec60404_825_1_8628 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8535 z)

@[reducible] noncomputable def ec60404_825_1_8629 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8601 z)

@[reducible] noncomputable def ec60404_825_1_8632 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_3748 (ec60404_825_1_8562 z)

@[reducible] noncomputable def ec60404_825_1_8633 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8535 z)

@[reducible] noncomputable def ec60404_825_1_8636 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8549 z ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_8637 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_2528 (ec60404_825_1_8566 z)

@[reducible] noncomputable def ec60404_825_1_8639 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8640 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8541 z)

@[reducible] noncomputable def ec60404_825_1_8647 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8597 z)

@[reducible] noncomputable def ec60404_825_1_8649 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8587 z)

@[reducible] noncomputable def ec60404_825_1_8650 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8542 z)

@[reducible] noncomputable def ec60404_825_1_8651 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_825_1_8523 z)

@[reducible] noncomputable def ec60404_825_1_8656 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_825_1_8606 z)

@[reducible] noncomputable def ec60404_825_1_8658 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8535 z)

@[reducible] noncomputable def ec60404_825_1_8664 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8588 z) ec60404_825_1_2244

@[reducible] noncomputable def ec60404_825_1_8665 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8575 z)

@[reducible] noncomputable def ec60404_825_1_8668 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8603 z)

@[reducible] noncomputable def ec60404_825_1_8670 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_8552 z)

@[reducible] noncomputable def ec60404_825_1_8673 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8608 z)

@[reducible] noncomputable def ec60404_825_1_8674 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8603 z) ec60404_825_1_2244

@[reducible] noncomputable def ec60404_825_1_8677 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8599 z) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_8679 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_825_1_8588 z)

@[reducible] noncomputable def ec60404_825_1_8681 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8649 z ec60404_825_1_271

@[reducible] noncomputable def ec60404_825_1_8682 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_8575 z)

@[reducible] noncomputable def ec60404_825_1_8683 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8623 z ec60404_825_1_2201

@[reducible] noncomputable def ec60404_825_1_8686 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_8599 z)

@[reducible] noncomputable def ec60404_825_1_8687 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8608 z)

@[reducible] noncomputable def ec60404_825_1_8689 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8658 z)

@[reducible] noncomputable def ec60404_825_1_8691 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8599 z)

@[reducible] noncomputable def ec60404_825_1_8694 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8623 z ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_8695 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_8608 z)

@[reducible] noncomputable def ec60404_825_1_8724 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_825_1_8641 z)

@[reducible] noncomputable def ec60404_825_1_8726 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_8638 z)

@[reducible] noncomputable def ec60404_825_1_8727 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8615 z) ec60404_825_1_2271

@[reducible] noncomputable def ec60404_825_1_8728 :
    Nat → Nat → Real :=
  fun (dk z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8659 dk z)

@[reducible] noncomputable def ec60404_825_1_8730 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8641 z)

@[reducible] noncomputable def ec60404_825_1_8743 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8641 z)

@[reducible] noncomputable def ec60404_825_1_8747 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_8641 z)

@[reducible] noncomputable def ec60404_825_1_8758 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_8691 z)

@[reducible] noncomputable def ec60404_825_1_8765 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ ec60404_825_1_575 (ec60404_825_1_8743 z)

@[reducible] noncomputable def ec60404_825_1_8772 :
    Nat → Real → Prop :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_825_1_8632 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_8779 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_8673 z)

@[reducible] noncomputable def ec60404_825_1_8786 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_8673 z)

@[reducible] noncomputable def ec60404_825_1_8795 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8743 z)

@[reducible] noncomputable def ec60404_825_1_8809 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8765 z ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_8833 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8795 z)

@[reducible] noncomputable def ec60404_825_1_8847 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_8795 z)

@[reducible] noncomputable def ec60404_825_1_8855 :
    Nat → Nat → Prop :=
  fun (z i : Nat) ↦ ec60404_825_1_8772 z (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_8862 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8814 z) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_8864 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8814 z)

@[reducible] noncomputable def ec60404_825_1_8866 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_825_1_8814 z)

@[reducible] noncomputable def ec60404_825_1_8869 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_825_1_8814 z)

@[reducible] noncomputable def ec60404_825_1_8872 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8765 z (ec60404_825_1_8483 z)

@[reducible] noncomputable def ec60404_825_1_8883 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8765 z (ec60404_825_1_8535 z)

@[reducible] noncomputable def ec60404_825_1_8890 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8554 z (ec60404_825_1_8743 z)

@[reducible] noncomputable def ec60404_825_1_8927 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8872 z) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_8935 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_8872 z)

@[reducible] noncomputable def ec60404_825_1_8950 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_8872 z)

@[reducible] noncomputable def ec60404_825_1_8957 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_8864 z)

@[reducible] noncomputable def ec60404_825_1_8976 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8554 z (ec60404_825_1_8809 z)

@[reducible] noncomputable def ec60404_825_1_8995 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_825_1_8833 z (ec60404_825_1_8587 z)

@[reducible] noncomputable def ec60404_825_1_9023 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_8935 z)

@[reducible] noncomputable def ec60404_825_1_9205 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_825_1_8747 z) (ec60404_825_1_8847 z)

@[reducible] noncomputable def ec60404_825_1_9221 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_825_1_8869 z) (ec60404_825_1_8670 z)

@[reducible] noncomputable def ec60404_825_1_9257 :
    Real → Nat → Real :=
  fun (A : Real) (z : Nat) ↦ ec60404_825_1_3484 A (ec60404_825_1_9205 z)

@[reducible] noncomputable def ec60404_825_1_9309 :
    Real → Nat → Real → Prop :=
  fun (A : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_825_1_9257 A z) (nat_lit 3)

@[reducible] noncomputable def ec60404_825_1_9332 :
    Real → Nat → Nat → Prop :=
  fun (A : Real) (z i : Nat) ↦ ec60404_825_1_9309 A z (ec60404_825_1_119 i)

@[reducible] noncomputable def ec60404_825_1_9721 :
    Real → Nat → Real :=
  fun (A : Real) (z : Nat) ↦ ec60404_825_1_9257 A z

@[reducible] noncomputable def ec60404_825_1_9739 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_8444 da dk

@[reducible] noncomputable def ec60404_825_1_9740 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_8451 da dk

@[reducible] noncomputable def ec60404_825_1_9743 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_8452 da dk

@[reducible] noncomputable def ec60404_825_1_9750 :
    Nat → Nat → Real :=
  fun (dk z : Nat) ↦ ec60404_825_1_8728 dk z

@[reducible] noncomputable def ec60404_825_1_9765 :
    Nat → Nat → Real :=
  fun (da dk : Nat) ↦ ec60404_825_1_8470 da dk

@[reducible] noncomputable def ec60404_825_1_9777 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_119 m)

@[reducible] noncomputable def ec60404_825_1_9778 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_2101 m)

@[reducible] noncomputable def ec60404_825_1_9781 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_1121 A (ec60404_825_1_2101 m)

@[reducible] noncomputable def ec60404_825_1_9790 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_2101 m)

@[reducible] noncomputable def ec60404_825_1_9806 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_9718 m ec60404_825_1_1120

@[reducible] noncomputable def ec60404_825_1_9812 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_825_1_9734 z m)

@[reducible] noncomputable def ec60404_825_1_9818 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec60404_825_1_119 m)

@[reducible] noncomputable def ec60404_825_1_9820 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_119 m)

@[reducible] noncomputable def ec60404_825_1_9828 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9777 m)

@[reducible] noncomputable def ec60404_825_1_9832 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9755 m)

@[reducible] noncomputable def ec60404_825_1_9834 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9778 m)

@[reducible] noncomputable def ec60404_825_1_9839 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_9817 m ec60404_825_1_1136

@[reducible] noncomputable def ec60404_825_1_9846 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9730 m)

@[reducible] noncomputable def ec60404_825_1_9850 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_119 (ec60404_825_1_9812 z m)

@[reducible] noncomputable def ec60404_825_1_9851 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9755 m)

@[reducible] noncomputable def ec60404_825_1_9853 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec60404_825_1_9755 m)

@[reducible] noncomputable def ec60404_825_1_9854 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9790 m)

@[reducible] noncomputable def ec60404_825_1_9858 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9755 m) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_9864 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_2528 (ec60404_825_1_9807 m)

@[reducible] noncomputable def ec60404_825_1_9878 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_9817 m (ec60404_825_1_1909 A)

@[reducible] noncomputable def ec60404_825_1_9883 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9806 m) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_9885 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_9828 m ec60404_825_1_2193

@[reducible] noncomputable def ec60404_825_1_9897 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_9817 m (ec60404_825_1_38 A)

@[reducible] noncomputable def ec60404_825_1_9906 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9851 m)

@[reducible] noncomputable def ec60404_825_1_9907 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_825_1_9844 z m)

@[reducible] noncomputable def ec60404_825_1_9921 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9781 A m)

@[reducible] noncomputable def ec60404_825_1_9925 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9810 A m)

@[reducible] noncomputable def ec60404_825_1_9927 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9773 z m)

@[reducible] noncomputable def ec60404_825_1_9928 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_9828 m ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_9931 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec60404_825_1_9806 m)

@[reducible] noncomputable def ec60404_825_1_9942 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_575 (ec60404_825_1_9850 z m)

@[reducible] noncomputable def ec60404_825_1_9948 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_4780 (ec60404_825_1_9835 m)

@[reducible] noncomputable def ec60404_825_1_9952 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9777 m)

@[reducible] noncomputable def ec60404_825_1_9954 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9806 m)

@[reducible] noncomputable def ec60404_825_1_9961 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_2528 (ec60404_825_1_9862 m)

@[reducible] noncomputable def ec60404_825_1_9964 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_825_1_9869 z m)

@[reducible] noncomputable def ec60404_825_1_9965 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9863 m)

@[reducible] noncomputable def ec60404_825_1_9967 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9834 m (ec60404_825_1_8579 z)

@[reducible] noncomputable def ec60404_825_1_9968 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_9869 z m)

@[reducible] noncomputable def ec60404_825_1_9970 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8765 z (ec60404_825_1_9844 z m)

@[reducible] noncomputable def ec60404_825_1_9971 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9836 z m)

@[reducible] noncomputable def ec60404_825_1_9974 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8589 z (ec60404_825_1_9850 z m)

@[reducible] noncomputable def ec60404_825_1_9978 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9834 m (ec60404_825_1_8578 z)

@[reducible] noncomputable def ec60404_825_1_9979 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9854 m (ec60404_825_1_8603 z)

@[reducible] noncomputable def ec60404_825_1_9980 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9942 z m ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_9981 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9854 m (ec60404_825_1_8588 z)

@[reducible] noncomputable def ec60404_825_1_9983 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9850 z m)

@[reducible] noncomputable def ec60404_825_1_9989 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9850 z m)

@[reducible] noncomputable def ec60404_825_1_9990 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_825_1_9836 z m)

@[reducible] noncomputable def ec60404_825_1_9992 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_9851 m)

@[reducible] noncomputable def ec60404_825_1_9996 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_9833 z m)

@[reducible] noncomputable def ec60404_825_1_9997 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9863 m)

@[reducible] noncomputable def ec60404_825_1_9998 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_825_1_9844 z m)

@[reducible] noncomputable def ec60404_825_1_9999 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ Real.exp (ec60404_825_1_2302 dk (OAI.NumberTheory.Transcendence.Exponential.ME.Param.budget (ec60404_825_1_9734 z m)))

@[reducible] noncomputable def ec60404_825_1_10002 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_825_1_9869 z m)

@[reducible] noncomputable def ec60404_825_1_10003 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9836 z m)

@[reducible] noncomputable def ec60404_825_1_10004 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9839 m)

@[reducible] noncomputable def ec60404_825_1_10005 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9835 m)

@[reducible] noncomputable def ec60404_825_1_10006 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_825_1_9844 z m)

@[reducible] noncomputable def ec60404_825_1_10007 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_825_1_9869 z m)

@[reducible] noncomputable def ec60404_825_1_10009 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9848 z m)

@[reducible] noncomputable def ec60404_825_1_10012 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_4780 (ec60404_825_1_9917 m)

@[reducible] noncomputable def ec60404_825_1_10013 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9847 z m)

@[reducible] noncomputable def ec60404_825_1_10014 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9869 z m)

@[reducible] noncomputable def ec60404_825_1_10015 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8765 z (ec60404_825_1_9836 z m)

@[reducible] noncomputable def ec60404_825_1_10016 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8477 z (ec60404_825_1_9850 z m)

@[reducible] noncomputable def ec60404_825_1_10018 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec60404_825_1_9839 m)

@[reducible] noncomputable def ec60404_825_1_10019 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8520 z (ec60404_825_1_9850 z m)

@[reducible] noncomputable def ec60404_825_1_10020 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_9839 m)

@[reducible] noncomputable def ec60404_825_1_10021 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9847 z m)

@[reducible] noncomputable def ec60404_825_1_10022 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9844 z m)

@[reducible] noncomputable def ec60404_825_1_10025 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8765 z (ec60404_825_1_9833 z m)

@[reducible] noncomputable def ec60404_825_1_10027 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_9836 z m)

@[reducible] noncomputable def ec60404_825_1_10031 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9833 z m)

@[reducible] noncomputable def ec60404_825_1_10032 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_9906 m ec60404_825_1_2193

@[reducible] noncomputable def ec60404_825_1_10033 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_4780 (ec60404_825_1_9919 m)

@[reducible] noncomputable def ec60404_825_1_10035 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9837 z m)

@[reducible] noncomputable def ec60404_825_1_10039 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9848 z m)

@[reducible] noncomputable def ec60404_825_1_10040 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9869 z m)

@[reducible] noncomputable def ec60404_825_1_10044 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9942 z m (ec60404_825_1_8616 z)

@[reducible] noncomputable def ec60404_825_1_10045 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9917 m)

@[reducible] noncomputable def ec60404_825_1_10049 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ Real.exp (ec60404_825_1_10016 z m)

@[reducible] noncomputable def ec60404_825_1_10053 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_9952 m)

@[reducible] noncomputable def ec60404_825_1_10055 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10003 z m)

@[reducible] noncomputable def ec60404_825_1_10058 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_4780 (ec60404_825_1_10010 m)

@[reducible] noncomputable def ec60404_825_1_10062 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_9954 m)

@[reducible] noncomputable def ec60404_825_1_10063 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9970 z m)

@[reducible] noncomputable def ec60404_825_1_10068 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9952 m)

@[reducible] noncomputable def ec60404_825_1_10069 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9917 m)

@[reducible] noncomputable def ec60404_825_1_10071 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_2528 (ec60404_825_1_9969 z m)

@[reducible] noncomputable def ec60404_825_1_10073 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_825_1_9993 z m)

@[reducible] noncomputable def ec60404_825_1_10074 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_825_1_10036 z m)

@[reducible] noncomputable def ec60404_825_1_10080 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ Real.exp (ec60404_825_1_9974 z m)

@[reducible] noncomputable def ec60404_825_1_10082 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9948 m)

@[reducible] noncomputable def ec60404_825_1_10084 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10014 z m)

@[reducible] noncomputable def ec60404_825_1_10094 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9942 z m (ec60404_825_1_8485 z)

@[reducible] noncomputable def ec60404_825_1_10100 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ Real.exp (ec60404_825_1_10019 z m)

@[reducible] noncomputable def ec60404_825_1_10102 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_9897 A m)

@[reducible] noncomputable def ec60404_825_1_10103 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec60404_825_1_9948 m)

@[reducible] noncomputable def ec60404_825_1_10108 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9952 m) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_10112 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8553 z (ec60404_825_1_9917 m)

@[reducible] noncomputable def ec60404_825_1_10116 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9897 A m)

@[reducible] noncomputable def ec60404_825_1_10122 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9942 z m (ec60404_825_1_8564 z)

@[reducible] noncomputable def ec60404_825_1_10133 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9971 z m) ec60404_825_1_2252

@[reducible] noncomputable def ec60404_825_1_10136 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10016 z m)

@[reducible] noncomputable def ec60404_825_1_10137 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10004 m) ec60404_825_1_2192

@[reducible] noncomputable def ec60404_825_1_10138 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9991 z m)

@[reducible] noncomputable def ec60404_825_1_10140 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10023 z m)

@[reducible] noncomputable def ec60404_825_1_10141 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10084 z m ec60404_825_1_2271

@[reducible] noncomputable def ec60404_825_1_10142 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10019 z m)

@[reducible] noncomputable def ec60404_825_1_10144 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10015 z m)

@[reducible] noncomputable def ec60404_825_1_10145 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10016 z m)

@[reducible] noncomputable def ec60404_825_1_10147 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10034 z m)

@[reducible] noncomputable def ec60404_825_1_10148 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10025 z m)

@[reducible] noncomputable def ec60404_825_1_10151 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8833 z (ec60404_825_1_10022 z m)

@[reducible] noncomputable def ec60404_825_1_10152 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9969 z m)

@[reducible] noncomputable def ec60404_825_1_10153 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9991 z m)

@[reducible] noncomputable def ec60404_825_1_10158 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9993 z m)

@[reducible] noncomputable def ec60404_825_1_10163 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10125 z m ec60404_825_1_1136

@[reducible] noncomputable def ec60404_825_1_10164 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10063 z m ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_10166 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10055 z m ec60404_825_1_2271

@[reducible] noncomputable def ec60404_825_1_10167 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_825_1_10014 z m)

@[reducible] noncomputable def ec60404_825_1_10168 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10084 z m ec60404_825_1_2192

@[reducible] noncomputable def ec60404_825_1_10171 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_10003 z m)

@[reducible] noncomputable def ec60404_825_1_10174 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10019 z m) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_10175 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec60404_825_1_9993 z m)

@[reducible] noncomputable def ec60404_825_1_10178 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_825_1_10009 z m)

@[reducible] noncomputable def ec60404_825_1_10181 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_9828 m (ec60404_825_1_9790 m)

@[reducible] noncomputable def ec60404_825_1_10183 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10055 z m ec60404_825_1_2209

@[reducible] noncomputable def ec60404_825_1_10185 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10012 m)

@[reducible] noncomputable def ec60404_825_1_10186 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_825_1_10019 z m)

@[reducible] noncomputable def ec60404_825_1_10188 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_9974 z m)

@[reducible] noncomputable def ec60404_825_1_10189 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10036 z m)

@[reducible] noncomputable def ec60404_825_1_10195 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10084 z m ec60404_825_1_2209

@[reducible] noncomputable def ec60404_825_1_10196 :
    Real → Nat → Real → Real :=
  fun (A : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10116 A m)

@[reducible] noncomputable def ec60404_825_1_10201 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_10013 z m)

@[reducible] noncomputable def ec60404_825_1_10202 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_825_1_9970 z m)

@[reducible] noncomputable def ec60404_825_1_10208 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8629 z (ec60404_825_1_9989 z m)

@[reducible] noncomputable def ec60404_825_1_10211 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_2528 (ec60404_825_1_10091 z m)

@[reducible] noncomputable def ec60404_825_1_10215 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_10015 z m)

@[reducible] noncomputable def ec60404_825_1_10216 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9984 z m)

@[reducible] noncomputable def ec60404_825_1_10217 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9970 z m)

@[reducible] noncomputable def ec60404_825_1_10218 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_9987 z m)

@[reducible] noncomputable def ec60404_825_1_10219 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec60404_825_1_10012 m)

@[reducible] noncomputable def ec60404_825_1_10227 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8525 z (ec60404_825_1_10045 m)

@[reducible] noncomputable def ec60404_825_1_10232 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10083 z m)

@[reducible] noncomputable def ec60404_825_1_10233 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10050 z m)

@[reducible] noncomputable def ec60404_825_1_10236 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_8629 z (ec60404_825_1_10045 m)

@[reducible] noncomputable def ec60404_825_1_10240 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_10196 A m ec60404_825_1_2192

@[reducible] noncomputable def ec60404_825_1_10242 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10049 z m)

@[reducible] noncomputable def ec60404_825_1_10243 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10112 z m)

@[reducible] noncomputable def ec60404_825_1_10244 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10072 z m)

@[reducible] noncomputable def ec60404_825_1_10246 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10107 z m)

@[reducible] noncomputable def ec60404_825_1_10247 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_2528 (ec60404_825_1_10156 z m)

@[reducible] noncomputable def ec60404_825_1_10251 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_825_1_10094 z m)

@[reducible] noncomputable def ec60404_825_1_10259 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_10068 m)

@[reducible] noncomputable def ec60404_825_1_10260 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10080 z m)

@[reducible] noncomputable def ec60404_825_1_10263 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10100 z m)

@[reducible] noncomputable def ec60404_825_1_10265 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10088 z m)

@[reducible] noncomputable def ec60404_825_1_10267 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_825_1_10101 z m)

@[reducible] noncomputable def ec60404_825_1_10268 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10110 z m)

@[reducible] noncomputable def ec60404_825_1_10269 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10033 m) (ec60404_825_1_8552 z)

@[reducible] noncomputable def ec60404_825_1_10271 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_825_1_9828 m (ec60404_825_1_9851 m)

@[reducible] noncomputable def ec60404_825_1_10275 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10052 z m)

@[reducible] noncomputable def ec60404_825_1_10283 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec60404_825_1_10163 z m)

@[reducible] noncomputable def ec60404_825_1_10285 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10185 m) ec60404_825_1_2190

@[reducible] noncomputable def ec60404_825_1_10293 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9844 z m) (ec60404_825_1_9833 z m)

@[reducible] noncomputable def ec60404_825_1_10295 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_825_1_10234 z m)

@[reducible] noncomputable def ec60404_825_1_10298 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_575 (ec60404_825_1_119 (ec60404_825_1_110 (ec60404_825_1_9734 z m))) (ec60404_825_1_9850 z m)

@[reducible] noncomputable def ec60404_825_1_10300 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10163 z m)

@[reducible] noncomputable def ec60404_825_1_10304 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10144 z m) ec60404_825_1_2192

@[reducible] noncomputable def ec60404_825_1_10305 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10158 z m) ec60404_825_1_2203

@[reducible] noncomputable def ec60404_825_1_10307 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10264 z m ec60404_825_1_4910

@[reducible] noncomputable def ec60404_825_1_10313 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10169 dk z m)

@[reducible] noncomputable def ec60404_825_1_10314 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_8578 z) (ec60404_825_1_10069 m)

@[reducible] noncomputable def ec60404_825_1_10323 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10194 z m)

@[reducible] noncomputable def ec60404_825_1_10324 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_10217 z m)

@[reducible] noncomputable def ec60404_825_1_10328 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_10142 z m)

@[reducible] noncomputable def ec60404_825_1_10338 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10234 z m)

@[reducible] noncomputable def ec60404_825_1_10341 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_10234 z m)

@[reducible] noncomputable def ec60404_825_1_10343 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10226 z m)

@[reducible] noncomputable def ec60404_825_1_10346 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10225 z m)

@[reducible] noncomputable def ec60404_825_1_10349 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10234 z m)

@[reducible] noncomputable def ec60404_825_1_10363 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10256 dk z m)

@[reducible] noncomputable def ec60404_825_1_10365 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10234 z m) ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_10381 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10286 z m (ec60404_825_1_8809 z)

@[reducible] noncomputable def ec60404_825_1_10385 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10308 dk z m)

@[reducible] noncomputable def ec60404_825_1_10388 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10300 z m) ec60404_825_1_2203

@[reducible] noncomputable def ec60404_825_1_10391 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_825_1_10333 z m)

@[reducible] noncomputable def ec60404_825_1_10400 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10319 z m)

@[reducible] noncomputable def ec60404_825_1_10401 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10264 z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_825_1_4527)

@[reducible] noncomputable def ec60404_825_1_10406 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10286 z m (ec60404_825_1_8743 z)

@[reducible] noncomputable def ec60404_825_1_10415 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10364 z m)

@[reducible] noncomputable def ec60404_825_1_10416 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10364 z m)

@[reducible] noncomputable def ec60404_825_1_10420 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10347 z m)

@[reducible] noncomputable def ec60404_825_1_10422 :
    Nat → Nat → Nat → Real → Real :=
  fun (dk z m : Nat) ↦ ec60404_825_1_575 (ec60404_825_1_10385 dk z m)

@[reducible] noncomputable def ec60404_825_1_10424 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10367 z m)

@[reducible] noncomputable def ec60404_825_1_10425 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10342 dk z m)

@[reducible] noncomputable def ec60404_825_1_10426 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_825_1_10333 z m)

@[reducible] noncomputable def ec60404_825_1_10427 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10338 z m) ec60404_825_1_2271

@[reducible] noncomputable def ec60404_825_1_10430 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10333 z m)

@[reducible] noncomputable def ec60404_825_1_10439 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10397 z m)

@[reducible] noncomputable def ec60404_825_1_10440 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10397 z m)

@[reducible] noncomputable def ec60404_825_1_10442 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_10385 dk z m)

@[reducible] noncomputable def ec60404_825_1_10444 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10387 z m)

@[reducible] noncomputable def ec60404_825_1_10445 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10392 z m)

@[reducible] noncomputable def ec60404_825_1_10447 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ ec60404_825_1_10422 dk z m ec60404_825_1_461

@[reducible] noncomputable def ec60404_825_1_10450 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10063 z m (ec60404_825_1_10025 z m)

@[reducible] noncomputable def ec60404_825_1_10455 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10384 z m)

@[reducible] noncomputable def ec60404_825_1_10456 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ ec60404_825_1_8554 z (ec60404_825_1_10385 dk z m)

@[reducible] noncomputable def ec60404_825_1_10461 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10406 z m) (ec60404_825_1_8743 z)

@[reducible] noncomputable def ec60404_825_1_10465 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10430 z m) ec60404_825_1_801

@[reducible] noncomputable def ec60404_825_1_10466 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10434 dk z m)

@[reducible] noncomputable def ec60404_825_1_10469 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ ec60404_825_1_10422 dk z m (ec60404_825_1_8535 z)

@[reducible] noncomputable def ec60404_825_1_10476 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ ec60404_825_1_10422 dk z m (ec60404_825_1_8631 z)

@[reducible] noncomputable def ec60404_825_1_10479 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10430 z m)

@[reducible] noncomputable def ec60404_825_1_10493 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ ec60404_825_1_8554 z (ec60404_825_1_10447 dk z m)

@[reducible] noncomputable def ec60404_825_1_10494 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10441 z m)

@[reducible] noncomputable def ec60404_825_1_10500 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10456 dk z m)

@[reducible] noncomputable def ec60404_825_1_10501 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10035 z m) (ec60404_825_1_10138 z m)

@[reducible] noncomputable def ec60404_825_1_10505 :
    Nat → Nat → Nat → Real → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10466 dk z m)

@[reducible] noncomputable def ec60404_825_1_10507 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec60404_825_1_10456 dk z m)

@[reducible] noncomputable def ec60404_825_1_10518 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_825_1_10479 z m)

@[reducible] noncomputable def ec60404_825_1_10526 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9817 m (ec60404_825_1_10430 z m)

@[reducible] noncomputable def ec60404_825_1_10534 :
    Nat → Nat → Nat → Real :=
  fun (dk z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10500 dk z m) ec60404_825_1_2201

@[reducible] noncomputable def ec60404_825_1_10575 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_825_1_10526 z m)

@[reducible] noncomputable def ec60404_825_1_10588 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10526 z m)

@[reducible] noncomputable def ec60404_825_1_10597 :
    Nat → Real → Nat → Nat → Real :=
  fun (dk : Nat) (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10542 dk A z m)

@[reducible] noncomputable def ec60404_825_1_10617 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10588 z m) ec60404_825_1_2192

@[reducible] noncomputable def ec60404_825_1_10620 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10568 z m)

@[reducible] noncomputable def ec60404_825_1_10632 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9906 m (ec60404_825_1_10479 z m)

@[reducible] noncomputable def ec60404_825_1_10705 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10669 z m)

@[reducible] noncomputable def ec60404_825_1_10710 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10668 z m)

@[reducible] noncomputable def ec60404_825_1_10715 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_825_1_10667 z m)

@[reducible] noncomputable def ec60404_825_1_10819 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10783 z m)

@[reducible] noncomputable def ec60404_825_1_10840 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10494 z m) (ec60404_825_1_10400 z m)

@[reducible] noncomputable def ec60404_825_1_10867 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10845 z m)

@[reducible] noncomputable def ec60404_825_1_10893 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_9846 m) (ec60404_825_1_10819 z m)

@[reducible] noncomputable def ec60404_825_1_10925 :
    Real → Nat → Nat → Real :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10903 A z m)

@[reducible] noncomputable def ec60404_825_1_10940 :
    Real → Nat → Nat → Real :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_825_1_10867 z m) (ec60404_825_1_9925 A m)

@[reducible] noncomputable def ec60404_825_1_10952 :
    Real → Nat → Nat → Real :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_825_1_10939 A z m)

@[reducible] noncomputable def ec60404_825_1_10966 :
    Real → Nat → Nat → Real :=
  fun (A : Real) (z m : Nat) ↦ ec60404_825_1_9906 m (ec60404_825_1_10925 A z m)

@[reducible] noncomputable def ec60404_825_1_17029 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10039 z m

@[reducible] noncomputable def ec60404_825_1_17051 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9971 z m

@[reducible] noncomputable def ec60404_825_1_17064 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10040 z m

@[reducible] noncomputable def ec60404_825_1_17073 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9990 z m

@[reducible] noncomputable def ec60404_825_1_17076 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ ec60404_825_1_10295 z m

@[reducible] noncomputable def ec60404_825_1_17182 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10430 z m

@[reducible] noncomputable def ec60404_825_1_17183 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10009 z m

@[reducible] noncomputable def ec60404_825_1_17186 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_10240 A m

@[reducible] noncomputable def ec60404_825_1_17187 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9964 z m

@[reducible] noncomputable def ec60404_825_1_17195 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_10102 A m

@[reducible] noncomputable def ec60404_825_1_17197 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9907 z m

@[reducible] noncomputable def ec60404_825_1_17206 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10632 z m

@[reducible] noncomputable def ec60404_825_1_17208 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10031 z m

@[reducible] noncomputable def ec60404_825_1_17209 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ ec60404_825_1_10073 z m

@[reducible] noncomputable def ec60404_825_1_17210 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10006 z m

@[reducible] noncomputable def ec60404_825_1_17219 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10158 z m

@[reducible] noncomputable def ec60404_825_1_17225 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9970 z m

@[reducible] noncomputable def ec60404_825_1_17230 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10365 z m

@[reducible] noncomputable def ec60404_825_1_17234 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10013 z m

@[reducible] noncomputable def ec60404_825_1_17240 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10215 z m

@[reducible] noncomputable def ec60404_825_1_17248 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10227 z m

@[reducible] noncomputable def ec60404_825_1_17251 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10526 z m

@[reducible] noncomputable def ec60404_825_1_17257 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10141 z m

@[reducible] noncomputable def ec60404_825_1_17259 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10338 z m

@[reducible] noncomputable def ec60404_825_1_17260 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10479 z m

@[reducible] noncomputable def ec60404_825_1_17280 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10168 z m

@[reducible] noncomputable def ec60404_825_1_17287 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10588 z m

@[reducible] noncomputable def ec60404_825_1_17297 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10195 z m

@[reducible] noncomputable def ec60404_825_1_17300 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10002 z m

@[reducible] noncomputable def ec60404_825_1_17315 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_10116 A m

@[reducible] noncomputable def ec60404_825_1_17321 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_9897 A m

@[reducible] noncomputable def ec60404_825_1_17327 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10275 z m

@[reducible] noncomputable def ec60404_825_1_17335 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10014 z m

@[reducible] noncomputable def ec60404_825_1_17341 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10003 z m

@[reducible] noncomputable def ec60404_825_1_17347 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9979 z m

@[reducible] noncomputable def ec60404_825_1_17544 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_17327 z m

@[reducible] noncomputable def ec60404_825_1_17545 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_17186 A m

@[reducible] noncomputable def ec60404_825_1_17546 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_17195 A m

@[reducible] noncomputable def ec60404_825_1_17547 :
    Real → Nat → Real :=
  fun (A : Real) (m : Nat) ↦ ec60404_825_1_17315 A m

@[reducible] noncomputable def ec60404_825_1_17548 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_17219 z m

@[reducible] noncomputable def ec60404_825_1_17664 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10080 z m

@[reducible] noncomputable def ec60404_825_1_17665 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10142 z m

@[reducible] noncomputable def ec60404_825_1_17675 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9974 z m

@[reducible] noncomputable def ec60404_825_1_17690 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10019 z m

@[reducible] noncomputable def ec60404_825_1_17693 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10260 z m

@[reducible] noncomputable def ec60404_825_1_17703 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9989 z m

@[reducible] noncomputable def ec60404_825_1_17707 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10100 z m

@[reducible] noncomputable def ec60404_825_1_17711 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10136 z m

@[reducible] noncomputable def ec60404_825_1_17722 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10208 z m

@[reducible] noncomputable def ec60404_825_1_17727 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10016 z m

@[reducible] noncomputable def ec60404_825_1_17824 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10080 z m

@[reducible] noncomputable def ec60404_825_1_17825 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10142 z m

@[reducible] noncomputable def ec60404_825_1_17833 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9974 z m

@[reducible] noncomputable def ec60404_825_1_17847 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10019 z m

@[reducible] noncomputable def ec60404_825_1_17850 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10260 z m

@[reducible] noncomputable def ec60404_825_1_17860 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9989 z m

@[reducible] noncomputable def ec60404_825_1_17867 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10136 z m

@[reducible] noncomputable def ec60404_825_1_17877 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10208 z m

@[reducible] noncomputable def ec60404_825_1_17881 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10016 z m

@[reducible] noncomputable def ec60404_825_1_17962 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10142 z m

@[reducible] noncomputable def ec60404_825_1_17967 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9974 z m

@[reducible] noncomputable def ec60404_825_1_17981 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10019 z m

@[reducible] noncomputable def ec60404_825_1_17984 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10260 z m

@[reducible] noncomputable def ec60404_825_1_17988 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10080 z m

@[reducible] noncomputable def ec60404_825_1_17997 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_9989 z m

@[reducible] noncomputable def ec60404_825_1_18004 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10136 z m

@[reducible] noncomputable def ec60404_825_1_18013 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10208 z m

@[reducible] noncomputable def ec60404_825_1_18018 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_825_1_10016 z m

@[reducible] noncomputable def ec60404_2604_1_8 :
    Real → Real :=
  fun (a0 : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false a0

@[reducible] noncomputable def ec60404_2604_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_110 :
    Real → Real → Real :=
  fun (a0 : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_8 a0)

@[reducible] noncomputable def ec60404_2604_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_129 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec60404_2604_1_49

@[reducible] noncomputable def ec60404_2604_1_144 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec60404_2604_1_49 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec60404_2604_1_49

@[reducible] noncomputable def ec60404_2604_1_175 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 → Nat → Prop :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_2604_1_49

@[reducible] noncomputable def ec60404_2604_1_178 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec60404_2604_1_49

@[reducible] noncomputable def ec60404_2604_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_2604_1_109

@[reducible] noncomputable def ec60404_2604_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_2604_1_109

@[reducible] noncomputable def ec60404_2604_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_2604_1_113

@[reducible] noncomputable def ec60404_2604_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_2604_1_109

@[reducible] noncomputable def ec60404_2604_1_212 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_2604_1_113

@[reducible] noncomputable def ec60404_2604_1_218 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_2604_1_113

@[reducible] noncomputable def ec60404_2604_1_226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_2604_1_113

@[reducible] noncomputable def ec60404_2604_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_2604_1_113

@[reducible] noncomputable def ec60404_2604_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_322 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_326 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6407306843957534620385280207) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_327 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_335 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_340 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_344 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64073068439575346203852800) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_349 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3556206706688) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_352 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_354 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 233059562703290368) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_356 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_360 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12352156823274389504) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_362 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6476087596560882914557952) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_364 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 207) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6476087596560882914557977) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_377 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_380 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54263808) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_383 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 809510949570110364319744) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_387 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_2604_1_342

@[reducible] noncomputable def ec60404_2604_1_469 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_2604_1_329

@[reducible] noncomputable def ec60404_2604_1_521 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  ec60404_2604_1_178 ec60404_2604_1_129

@[reducible] noncomputable def ec60404_2604_1_522 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_2604_1_325

@[reducible] noncomputable def ec60404_2604_1_536 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_2604_1_342 (nat_lit 3)

@[reducible] noncomputable def ec60404_2604_1_837 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  ec60404_2604_1_521 ec60404_2604_1_129

@[reducible] noncomputable def ec60404_2604_1_857 :
    Real :=
  ec60404_2604_1_387 ec60404_2604_1_228

@[reducible] noncomputable def ec60404_2604_1_871 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_2604_1_536 (ec60404_2604_1_94 i)

@[reducible] noncomputable def ec60404_2604_1_894 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_2604_1_857

@[reducible] noncomputable def ec60404_2604_1_901 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_2604_1_857

@[reducible] noncomputable def ec60404_2604_1_909 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) ec60404_2604_1_857

@[reducible] noncomputable def ec60404_2604_1_918 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_2604_1_894

@[reducible] noncomputable def ec60404_2604_1_921 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_2604_1_857 (nat_lit 3)

@[reducible] noncomputable def ec60404_2604_1_989 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_2604_1_943

@[reducible] noncomputable def ec60404_2604_1_1009 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1011 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1019 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1020 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1021 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1025 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1028 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1031 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_2604_1_921 (ec60404_2604_1_94 i)

@[reducible] noncomputable def ec60404_2604_1_1037 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1038 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1041 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_2604_1_1020

@[reducible] noncomputable def ec60404_2604_1_1047 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_2604_1_1020

@[reducible] noncomputable def ec60404_2604_1_1095 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_2604_1_1020

@[reducible] noncomputable def ec60404_2604_1_1150 :
    Real → Real :=
  ec60404_2604_1_246 ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_1237 :
    Real :=
  ec60404_2604_1_469 ec60404_2604_1_1019

@[reducible] noncomputable def ec60404_2604_1_1238 :
    Real :=
  ec60404_2604_1_469 ec60404_2604_1_1038

@[reducible] noncomputable def ec60404_2604_1_1239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_2604_1_1095 ec60404_2604_1_228

@[reducible] noncomputable def ec60404_2604_1_1265 :
    Real :=
  ec60404_2604_1_1150 ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_1294 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  ec60404_2604_1_178 ec60404_2604_1_837 ec60404_2604_1_837

@[reducible] noncomputable def ec60404_2604_1_1398 :
    Real :=
  ec60404_2604_1_387 ec60404_2604_1_1239

@[reducible] noncomputable def ec60404_2604_1_1424 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) ec60404_2604_1_1398

@[reducible] noncomputable def ec60404_2604_1_1437 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_2604_1_1398

@[reducible] noncomputable def ec60404_2604_1_1456 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_2604_1_1398 (nat_lit 3)

@[reducible] noncomputable def ec60404_2604_1_1476 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_2604_1_1437

@[reducible] noncomputable def ec60404_2604_1_1523 :
    Real :=
  ec60404_2604_1_1041 ec60404_2604_1_1025

@[reducible] noncomputable def ec60404_2604_1_1528 :
    Real :=
  ec60404_2604_1_1041 ec60404_2604_1_1038

@[reducible] noncomputable def ec60404_2604_1_1575 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_2604_1_1456 (ec60404_2604_1_94 i)

@[reducible] noncomputable def ec60404_2604_1_1961 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  ec60404_2604_1_178 ec60404_2604_1_1294 ec60404_2604_1_1294

@[reducible] noncomputable def ec60404_2604_1_2578 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  ec60404_2604_1_178 ec60404_2604_1_1961 ec60404_2604_1_1961

@[reducible] noncomputable def ec60404_2604_1_3037 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_2604_1_49 :=
  ec60404_2604_1_178 ec60404_2604_1_2578 ec60404_2604_1_2578

@[reducible] noncomputable def ec60404_2604_1_3370 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_94 z)

@[reducible] noncomputable def ec60404_2604_1_3385 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_1150 (ec60404_2604_1_3368 z)

@[reducible] noncomputable def ec60404_2604_1_3390 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_1150 (ec60404_2604_1_3365 z)

@[reducible] noncomputable def ec60404_2604_1_3400 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 44) (ec60404_2604_1_3370 z)

@[reducible] noncomputable def ec60404_2604_1_3403 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3366 z)

@[reducible] noncomputable def ec60404_2604_1_3404 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_1150 (ec60404_2604_1_3387 z)

@[reducible] noncomputable def ec60404_2604_1_3405 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3370 z)

@[reducible] noncomputable def ec60404_2604_1_3409 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3365 z)

@[reducible] noncomputable def ec60404_2604_1_3411 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3368 z)

@[reducible] noncomputable def ec60404_2604_1_3412 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53) (ec60404_2604_1_3370 z)

@[reducible] noncomputable def ec60404_2604_1_3414 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3370 z) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_3415 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3368 z) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_3416 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3370 z)

@[reducible] noncomputable def ec60404_2604_1_3417 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 43) (ec60404_2604_1_3370 z)

@[reducible] noncomputable def ec60404_2604_1_3421 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3377 z)

@[reducible] noncomputable def ec60404_2604_1_3422 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_2604_1_3365 z)

@[reducible] noncomputable def ec60404_2604_1_3425 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_2604_1_3366 z)

@[reducible] noncomputable def ec60404_2604_1_3429 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3393 z)

@[reducible] noncomputable def ec60404_2604_1_3433 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3390 z)

@[reducible] noncomputable def ec60404_2604_1_3434 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3397 z)

@[reducible] noncomputable def ec60404_2604_1_3435 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_1041 (ec60404_2604_1_3411 z)

@[reducible] noncomputable def ec60404_2604_1_3437 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3397 z) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_3439 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_2604_1_3397 z)

@[reducible] noncomputable def ec60404_2604_1_3440 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3390 z) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_3441 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_2604_1_3390 z)

@[reducible] noncomputable def ec60404_2604_1_3445 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3393 z) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_3449 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3403 z)

@[reducible] noncomputable def ec60404_2604_1_3450 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_3410 z ec60404_2604_1_989

@[reducible] noncomputable def ec60404_2604_1_3452 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3387 z)

@[reducible] noncomputable def ec60404_2604_1_3453 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3385 z)

@[reducible] noncomputable def ec60404_2604_1_3456 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_2604_1_3397 z)

@[reducible] noncomputable def ec60404_2604_1_3458 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_110 a0 (ec60404_2604_1_3411 z)

@[reducible] noncomputable def ec60404_2604_1_3459 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_1150 (ec60404_2604_1_3436 z)

@[reducible] noncomputable def ec60404_2604_1_3460 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3411 z)

@[reducible] noncomputable def ec60404_2604_1_3466 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_2604_1_3420 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3467 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3419 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3471 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3420 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3472 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_3449 z ec60404_2604_1_1021

@[reducible] noncomputable def ec60404_2604_1_3475 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3434 z)

@[reducible] noncomputable def ec60404_2604_1_3476 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3420 a0 z) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_3477 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3419 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3479 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_3411 z)

@[reducible] noncomputable def ec60404_2604_1_3481 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3420 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3482 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_3416 z)

@[reducible] noncomputable def ec60404_2604_1_3485 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3416 z)

@[reducible] noncomputable def ec60404_2604_1_3488 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_918 (ec60404_2604_1_3439 z)

@[reducible] noncomputable def ec60404_2604_1_3489 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3416 z)

@[reducible] noncomputable def ec60404_2604_1_3494 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3431 a0 z) a0

@[reducible] noncomputable def ec60404_2604_1_3496 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3444 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3500 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_2604_1_3429 z)

@[reducible] noncomputable def ec60404_2604_1_3506 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_3433 z)

@[reducible] noncomputable def ec60404_2604_1_3510 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_2604_1_3448 z)

@[reducible] noncomputable def ec60404_2604_1_3511 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3448 z)

@[reducible] noncomputable def ec60404_2604_1_3513 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3431 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3515 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_2604_1_3448 z)

@[reducible] noncomputable def ec60404_2604_1_3516 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_2604_1_3452 z)

@[reducible] noncomputable def ec60404_2604_1_3518 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_3434 z)

@[reducible] noncomputable def ec60404_2604_1_3534 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3485 z)

@[reducible] noncomputable def ec60404_2604_1_3539 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3467 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3540 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_246 (ec60404_2604_1_3511 z)

@[reducible] noncomputable def ec60404_2604_1_3543 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_3481 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3554 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3508 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3561 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_2604_1_3511 z)

@[reducible] noncomputable def ec60404_2604_1_3562 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_3540 z ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_3569 :
    Nat → Real → Prop :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_2604_1_3488 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_2604_1_3578 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_2604_1_3508 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3588 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_2604_1_3538 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3590 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3538 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3598 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_3538 a0 z) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_3599 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_2604_1_3538 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3609 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_3554 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3610 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_2604_1_3554 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3618 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_3590 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3621 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_3540 z (ec60404_2604_1_3373 z)

@[reducible] noncomputable def ec60404_2604_1_3623 :
    Nat → Nat → Prop :=
  fun (z i : Nat) ↦ ec60404_2604_1_3569 z (ec60404_2604_1_94 i)

@[reducible] noncomputable def ec60404_2604_1_3636 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_2604_1_3609 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3640 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_2604_1_3621 z)

@[reducible] noncomputable def ec60404_2604_1_3651 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_3540 z (ec60404_2604_1_3423 z)

@[reducible] noncomputable def ec60404_2604_1_3652 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_2604_1_3621 z)

@[reducible] noncomputable def ec60404_2604_1_3819 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_2604_1_3515 z) (ec60404_2604_1_3652 z)

@[reducible] noncomputable def ec60404_2604_1_3836 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_2604_1_1476 (ec60404_2604_1_3819 z)

@[reducible] noncomputable def ec60404_2604_1_3839 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_2604_1_3588 a0 z) (ec60404_2604_1_3636 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3847 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_918 (ec60404_2604_1_3839 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3862 :
    Nat → Real → Prop :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_2604_1_3836 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_2604_1_3877 :
    Real → Nat → Real → Prop :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_2604_1_3847 a0 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_2604_1_3884 :
    Nat → Nat → Prop :=
  fun (z i : Nat) ↦ ec60404_2604_1_3862 z (ec60404_2604_1_94 i)

@[reducible] noncomputable def ec60404_2604_1_3887 :
    Real → Nat → Nat → Prop :=
  fun (a0 : Real) (z i : Nat) ↦ ec60404_2604_1_3877 a0 z (ec60404_2604_1_94 i)

@[reducible] noncomputable def ec60404_2604_1_4028 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3590 a0 z

@[reducible] noncomputable def ec60404_2604_1_4030 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3467 a0 z

@[reducible] noncomputable def ec60404_2604_1_4033 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3554 a0 z

@[reducible] noncomputable def ec60404_2604_1_4040 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3458 a0 z

@[reducible] noncomputable def ec60404_2604_1_4046 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3598 a0 z

@[reducible] noncomputable def ec60404_2604_1_4048 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3599 a0 z

@[reducible] noncomputable def ec60404_2604_1_4050 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3494 a0 z

@[reducible] noncomputable def ec60404_2604_1_4053 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3481 a0 z

@[reducible] noncomputable def ec60404_2604_1_4055 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3476 a0 z

@[reducible] noncomputable def ec60404_2604_1_4057 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3609 a0 z

@[reducible] noncomputable def ec60404_2604_1_4059 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3847 a0 z

@[reducible] noncomputable def ec60404_2604_1_4061 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3466 a0 z

@[reducible] noncomputable def ec60404_2604_1_4062 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3543 a0 z

@[reducible] noncomputable def ec60404_2604_1_4065 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_3618 a0 z

@[reducible] noncomputable def ec60404_2604_1_4080 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_964 m)

@[reducible] noncomputable def ec60404_2604_1_4081 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_2604_1_4032 z m)

@[reducible] noncomputable def ec60404_2604_1_4088 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_94 m)

@[reducible] noncomputable def ec60404_2604_1_4090 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_2604_1_4034 m ec60404_2604_1_522

@[reducible] noncomputable def ec60404_2604_1_4092 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.precision (ec60404_2604_1_4032 z m)

@[reducible] noncomputable def ec60404_2604_1_4110 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4037 m) ec60404_2604_1_208

@[reducible] noncomputable def ec60404_2604_1_4113 :
    Nat → Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_711 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_2604_1_4032 z m))

@[reducible] noncomputable def ec60404_2604_1_4114 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4037 m)

@[reducible] noncomputable def ec60404_2604_1_4117 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4088 m)

@[reducible] noncomputable def ec60404_2604_1_4125 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4090 m)

@[reducible] noncomputable def ec60404_2604_1_4131 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4088 m)

@[reducible] noncomputable def ec60404_2604_1_4141 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4113 z m ec60404_2604_1_120

@[reducible] noncomputable def ec60404_2604_1_4143 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4090 m) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_4145 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4099 m (ec60404_2604_1_3651 z)

@[reducible] noncomputable def ec60404_2604_1_4146 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_2604_1_4117 m ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_4147 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_2604_1_4117 m ec60404_2604_1_1020

@[reducible] noncomputable def ec60404_2604_1_4153 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_3540 z (ec60404_2604_1_4111 z m)

@[reducible] noncomputable def ec60404_2604_1_4158 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4123 z m)

@[reducible] noncomputable def ec60404_2604_1_4161 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4117 m (ec60404_2604_1_3403 z)

@[reducible] noncomputable def ec60404_2604_1_4162 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4107 m)

@[reducible] noncomputable def ec60404_2604_1_4164 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4118 z m)

@[reducible] noncomputable def ec60404_2604_1_4166 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4119 m)

@[reducible] noncomputable def ec60404_2604_1_4167 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4109 z m)

@[reducible] noncomputable def ec60404_2604_1_4168 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4104 z m)

@[reducible] noncomputable def ec60404_2604_1_4169 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_2604_1_4118 z m)

@[reducible] noncomputable def ec60404_2604_1_4171 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4080 m) (ec60404_2604_1_3421 z)

@[reducible] noncomputable def ec60404_2604_1_4176 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4158 z m)

@[reducible] noncomputable def ec60404_2604_1_4178 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_2604_1_4160 z m)

@[reducible] noncomputable def ec60404_2604_1_4180 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4138 z m)

@[reducible] noncomputable def ec60404_2604_1_4181 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_4131 m)

@[reducible] noncomputable def ec60404_2604_1_4182 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4142 m)

@[reducible] noncomputable def ec60404_2604_1_4183 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4131 m) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_4185 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_4125 m)

@[reducible] noncomputable def ec60404_2604_1_4186 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4131 m)

@[reducible] noncomputable def ec60404_2604_1_4188 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4140 z m)

@[reducible] noncomputable def ec60404_2604_1_4191 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4148 z m (ec60404_2604_1_3562 z)

@[reducible] noncomputable def ec60404_2604_1_4192 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4162 m)

@[reducible] noncomputable def ec60404_2604_1_4193 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4148 z m (ec60404_2604_1_3511 z)

@[reducible] noncomputable def ec60404_2604_1_4200 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_2604_1_4160 z m)

@[reducible] noncomputable def ec60404_2604_1_4202 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4158 z m)

@[reducible] noncomputable def ec60404_2604_1_4204 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4162 m)

@[reducible] noncomputable def ec60404_2604_1_4206 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_4130 z m (ec60404_2604_1_4033 a0 z)

@[reducible] noncomputable def ec60404_2604_1_4207 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4159 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4209 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4164 z m) ec60404_2604_1_1028

@[reducible] noncomputable def ec60404_2604_1_4211 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_2604_1_4162 m)

@[reducible] noncomputable def ec60404_2604_1_4215 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_2604_1_4117 m (ec60404_2604_1_4080 m)

@[reducible] noncomputable def ec60404_2604_1_4224 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_3449 z (ec60404_2604_1_4182 m)

@[reducible] noncomputable def ec60404_2604_1_4225 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4192 m (ec60404_2604_1_3621 z)

@[reducible] noncomputable def ec60404_2604_1_4229 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_4186 m)

@[reducible] noncomputable def ec60404_2604_1_4232 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4179 z m)

@[reducible] noncomputable def ec60404_2604_1_4233 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4179 z m) ec60404_2604_1_377

@[reducible] noncomputable def ec60404_2604_1_4238 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4184 m)

@[reducible] noncomputable def ec60404_2604_1_4241 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_4176 z m (ec60404_2604_1_4057 a0 z)

@[reducible] noncomputable def ec60404_2604_1_4242 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4204 m) ec60404_2604_1_1038

@[reducible] noncomputable def ec60404_2604_1_4247 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4205 z m)

@[reducible] noncomputable def ec60404_2604_1_4248 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4216 z m)

@[reducible] noncomputable def ec60404_2604_1_4249 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_2604_1_4099 m (ec60404_2604_1_4162 m)

@[reducible] noncomputable def ec60404_2604_1_4253 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4206 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4254 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_2604_1_4206 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4255 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_2604_1_4205 z m)

@[reducible] noncomputable def ec60404_2604_1_4269 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4228 z m)

@[reducible] noncomputable def ec60404_2604_1_4270 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_2604_1_4232 z m)

@[reducible] noncomputable def ec60404_2604_1_4277 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4243 z m)

@[reducible] noncomputable def ec60404_2604_1_4279 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4253 a0 z m) ec60404_2604_1_1028

@[reducible] noncomputable def ec60404_2604_1_4280 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4247 z m) ec60404_2604_1_1021

@[reducible] noncomputable def ec60404_2604_1_4283 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec60404_2604_1_4248 z m)

@[reducible] noncomputable def ec60404_2604_1_4285 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4262 z m)

@[reducible] noncomputable def ec60404_2604_1_4286 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4258 z m)

@[reducible] noncomputable def ec60404_2604_1_4287 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_3475 z (ec60404_2604_1_4247 z m)

@[reducible] noncomputable def ec60404_2604_1_4288 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4130 z m (ec60404_2604_1_4158 z m)

@[reducible] noncomputable def ec60404_2604_1_4290 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4252 z m)

@[reducible] noncomputable def ec60404_2604_1_4291 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_2604_1_4248 z m)

@[reducible] noncomputable def ec60404_2604_1_4297 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_2604_1_4288 z m)

@[reducible] noncomputable def ec60404_2604_1_4301 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4288 z m)

@[reducible] noncomputable def ec60404_2604_1_4302 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4292 z m)

@[reducible] noncomputable def ec60404_2604_1_4324 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4176 z m (ec60404_2604_1_4202 z m)

@[reducible] noncomputable def ec60404_2604_1_4335 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_2604_1_4249 m) (ec60404_2604_1_4153 z m)

@[reducible] noncomputable def ec60404_2604_1_4347 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4341 z m)

@[reducible] noncomputable def ec60404_2604_1_4363 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4354 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4374 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4361 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4376 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_2604_1_4370 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4382 :
    Real → Nat → Nat → Real :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_2604_1_4379 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_6727 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4335 z m

@[reducible] noncomputable def ec60404_2604_1_6729 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4225 z m

@[reducible] noncomputable def ec60404_2604_1_6730 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4145 z m

@[reducible] noncomputable def ec60404_2604_1_6739 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4153 z m

@[reducible] noncomputable def ec60404_2604_1_6740 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4285 z m

@[reducible] noncomputable def ec60404_2604_1_6744 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_2604_1_4167 z m

@[reducible] noncomputable def ec60404_3596_1_116 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c

@[reducible] noncomputable def ec60404_3596_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_205 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_213 :
    Real → Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_116 c)

@[reducible] noncomputable def ec60404_3596_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec60404_3596_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_218 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_241 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec60404_3596_1_136 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec60404_3596_1_136

@[reducible] noncomputable def ec60404_3596_1_261 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec60404_3596_1_136

@[reducible] noncomputable def ec60404_3596_1_272 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 → Nat → Prop :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_3596_1_136

@[reducible] noncomputable def ec60404_3596_1_295 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_352 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec60404_3596_1_136

@[reducible] noncomputable def ec60404_3596_1_396 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec60404_3596_1_206

@[reducible] noncomputable def ec60404_3596_1_397 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_218

@[reducible] noncomputable def ec60404_3596_1_413 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_205

@[reducible] noncomputable def ec60404_3596_1_416 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec60404_3596_1_205

@[reducible] noncomputable def ec60404_3596_1_422 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec60404_3596_1_216

@[reducible] noncomputable def ec60404_3596_1_423 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_431 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_210 c)

@[reducible] noncomputable def ec60404_3596_1_433 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec60404_3596_1_216

@[reducible] noncomputable def ec60404_3596_1_435 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_3596_1_218

@[reducible] noncomputable def ec60404_3596_1_439 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_204

@[reducible] noncomputable def ec60404_3596_1_443 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_445 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec60404_3596_1_216

@[reducible] noncomputable def ec60404_3596_1_451 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_452 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_516 :
    Real → Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_431 c)

@[reducible] noncomputable def ec60404_3596_1_519 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_431 c)

@[reducible] noncomputable def ec60404_3596_1_652 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_659 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1864476501626322944) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_660 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 24178516392292583473151993) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_662 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 483) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_664 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_665 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 328051607556389851249099407353) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_667 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2149919015282737111759478592634880) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_671 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_678 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 809510949570110364319744) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_681 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2113493141853063398203397401726407409664) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_683 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_431 c)

@[reducible] noncomputable def ec60404_3596_1_686 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128146136879150692407705600) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_689 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_692 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10749759742942245236409575963131904) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_697 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 118887) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_698 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 207) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_699 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_702 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 233059562703290368) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_704 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500567028131698381422592) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_705 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12352156823274389504) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_706 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32805160755656999385978372096) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_712 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14413824) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_714 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_715 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 122190332010582695215109) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_719 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_720 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_722 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32806369681458599754083598336) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_725 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 704496214107100101538525832659325222912) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_726 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64073068439575346203852800) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_727 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6476087596560882914557977) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_737 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_743 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 122190332010582695215104) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_745 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18014261068431360) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_749 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3556206706688) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_750 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54263808) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_758 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10749595076407782645730489374900224) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_760 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4299917258726807905243101292134400) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_767 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32249346036576284762625082423803904) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_768 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_771 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_772 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6476087596560882914557952) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_773 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32805160755638985124909940736) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_776 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7284208959488) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_778 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_779 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9007130534215680) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_781 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10749759126390077232948697397755897) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_784 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 137437904896) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_787 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7638046693904089088) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_789 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10749759102211560840656113924603904) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_800 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2149998243444070793483622699499520) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_802 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_805 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4835703278458516694630400) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_904 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_725

@[reducible] noncomputable def ec60404_3596_1_906 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_662

@[reducible] noncomputable def ec60404_3596_1_964 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_768

@[reducible] noncomputable def ec60404_3596_1_994 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_3596_1_771

@[reducible] noncomputable def ec60404_3596_1_1054 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_3596_1_519 c)

@[reducible] noncomputable def ec60404_3596_1_1103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_689

@[reducible] noncomputable def ec60404_3596_1_1132 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_699

@[reducible] noncomputable def ec60404_3596_1_1156 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  ec60404_3596_1_352 ec60404_3596_1_261

@[reducible] noncomputable def ec60404_3596_1_1170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_783

@[reducible] noncomputable def ec60404_3596_1_1304 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec60404_3596_1_771 (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_1437 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_423 ec60404_3596_1_206

@[reducible] noncomputable def ec60404_3596_1_1937 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  ec60404_3596_1_1156 ec60404_3596_1_261

@[reducible] noncomputable def ec60404_3596_1_1938 :
    Real :=
  ec60404_3596_1_994 ec60404_3596_1_439

@[reducible] noncomputable def ec60404_3596_1_2030 :
    Real :=
  ec60404_3596_1_994 ec60404_3596_1_397

@[reducible] noncomputable def ec60404_3596_1_2049 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_3596_1_1304 (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_2083 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_2030

@[reducible] noncomputable def ec60404_3596_1_2086 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_1938

@[reducible] noncomputable def ec60404_3596_1_2102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) ec60404_3596_1_2030

@[reducible] noncomputable def ec60404_3596_1_2171 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_3596_1_2086

@[reducible] noncomputable def ec60404_3596_1_2180 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec60404_3596_1_1938 (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_2181 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_3596_1_2030 (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_2183 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_3596_1_2083

@[reducible] noncomputable def ec60404_3596_1_2275 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec60404_3596_1_2219

@[reducible] noncomputable def ec60404_3596_1_2278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_3596_1_2219

@[reducible] noncomputable def ec60404_3596_1_2280 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_2219

@[reducible] noncomputable def ec60404_3596_1_2309 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_2219

@[reducible] noncomputable def ec60404_3596_1_2325 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2326 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2334 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2337 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2354 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2356 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_3596_1_2181 (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_2357 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2358 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2368 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2376 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_3596_1_2180 (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_2382 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2383 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2388 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2428 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_3596_1_2382

@[reducible] noncomputable def ec60404_3596_1_2454 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_2398

@[reducible] noncomputable def ec60404_3596_1_2496 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_3596_1_2398

@[reducible] noncomputable def ec60404_3596_1_2595 :
    Real → Real :=
  ec60404_3596_1_596 ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2670 :
    Real :=
  ec60404_3596_1_994 ec60404_3596_1_2309

@[reducible] noncomputable def ec60404_3596_1_2674 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_3596_1_2309 (ec60404_3596_1_683 c)

@[reducible] noncomputable def ec60404_3596_1_2758 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_2670

@[reducible] noncomputable def ec60404_3596_1_2759 :
    Real :=
  ec60404_3596_1_1132 ec60404_3596_1_2368

@[reducible] noncomputable def ec60404_3596_1_2771 :
    Real :=
  ec60404_3596_1_1132 ec60404_3596_1_2383

@[reducible] noncomputable def ec60404_3596_1_2775 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_414 ec60404_3596_1_2454

@[reducible] noncomputable def ec60404_3596_1_2792 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_3596_1_2758

@[reducible] noncomputable def ec60404_3596_1_2826 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_3596_1_2670 (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_2889 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  ec60404_3596_1_352 ec60404_3596_1_1937 ec60404_3596_1_1937

@[reducible] noncomputable def ec60404_3596_1_2932 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_2870

@[reducible] noncomputable def ec60404_3596_1_2988 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_2919

@[reducible] noncomputable def ec60404_3596_1_3000 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_3596_1_2919

@[reducible] noncomputable def ec60404_3596_1_3003 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_3596_1_2826 (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_3010 :
    Real → Real :=
  fun (c : Real) ↦ ec60404_3596_1_994 (ec60404_3596_1_2674 c)

@[reducible] noncomputable def ec60404_3596_1_3042 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_2988

@[reducible] noncomputable def ec60404_3596_1_3061 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_3596_1_2988

@[reducible] noncomputable def ec60404_3596_1_3063 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_2988

@[reducible] noncomputable def ec60404_3596_1_3078 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_3596_1_2988

@[reducible] noncomputable def ec60404_3596_1_3098 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_3010 c)

@[reducible] noncomputable def ec60404_3596_1_3105 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_3596_1_3010 c)

@[reducible] noncomputable def ec60404_3596_1_3127 :
    Real → Real → Prop :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_3596_1_3010 c) (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_3138 :
    Real → Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_3596_1_3098 c)

@[reducible] noncomputable def ec60404_3596_1_3278 :
    Real → Nat → Prop :=
  fun (c : Real) (i : Nat) ↦ ec60404_3596_1_3127 c (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_3310 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_2382 ec60404_3596_1_2354

@[reducible] noncomputable def ec60404_3596_1_3521 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_3451

@[reducible] noncomputable def ec60404_3596_1_3533 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_3596_1_3521

@[reducible] noncomputable def ec60404_3596_1_3582 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_3596_1_3521

@[reducible] noncomputable def ec60404_3596_1_3602 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_3534

@[reducible] noncomputable def ec60404_3596_1_3645 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_3596_1_3602

@[reducible] noncomputable def ec60404_3596_1_3650 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_3596_1_3602

@[reducible] noncomputable def ec60404_3596_1_3695 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_2988 ec60404_3596_1_2354

@[reducible] noncomputable def ec60404_3596_1_3704 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_3602 ec60404_3596_1_205

@[reducible] noncomputable def ec60404_3596_1_3735 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_3063 ec60404_3596_1_2354

@[reducible] noncomputable def ec60404_3596_1_3786 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_3650 ec60404_3596_1_443

@[reducible] noncomputable def ec60404_3596_1_3927 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  ec60404_3596_1_352 ec60404_3596_1_2889 ec60404_3596_1_2889

@[reducible] noncomputable def ec60404_3596_1_4145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_4106

@[reducible] noncomputable def ec60404_3596_1_4164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_4133

@[reducible] noncomputable def ec60404_3596_1_4226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec60404_3596_1_4164

@[reducible] noncomputable def ec60404_3596_1_4231 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_3596_1_4164

@[reducible] noncomputable def ec60404_3596_1_4233 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_3596_1_4164

@[reducible] noncomputable def ec60404_3596_1_4267 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_3596_1_4231

@[reducible] noncomputable def ec60404_3596_1_4281 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_3596_1_4231

@[reducible] noncomputable def ec60404_3596_1_4282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_3596_1_4231

@[reducible] noncomputable def ec60404_3596_1_4325 :
    Real → Real :=
  ec60404_3596_1_596 ec60404_3596_1_4164

@[reducible] noncomputable def ec60404_3596_1_4412 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_3596_1_4282 ec60404_3596_1_413

@[reducible] noncomputable def ec60404_3596_1_4446 :
    Real :=
  ec60404_3596_1_4325 ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_4567 :
    Real :=
  ec60404_3596_1_994 ec60404_3596_1_4412

@[reducible] noncomputable def ec60404_3596_1_4626 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_3596_1_4567 (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_4700 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_3596_1_4626 (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_5125 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  ec60404_3596_1_352 ec60404_3596_1_3927 ec60404_3596_1_3927

@[reducible] noncomputable def ec60404_3596_1_5878 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_3596_1_136 :=
  ec60404_3596_1_352 ec60404_3596_1_5125 ec60404_3596_1_5125

@[reducible] noncomputable def ec60404_3596_1_6575 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_92 z)

@[reducible] noncomputable def ec60404_3596_1_6579 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_92 z)

@[reducible] noncomputable def ec60404_3596_1_6585 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (V z)

@[reducible] noncomputable def ec60404_3596_1_6589 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_3596_1_92 z)

@[reducible] noncomputable def ec60404_3596_1_6597 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_92 z) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6603 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6636 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_6576 z)

@[reducible] noncomputable def ec60404_3596_1_6639 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_6578 z)

@[reducible] noncomputable def ec60404_3596_1_6641 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_3596_1_6572 z)

@[reducible] noncomputable def ec60404_3596_1_6642 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_3596_1_6578 z)

@[reducible] noncomputable def ec60404_3596_1_6644 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6571 z)

@[reducible] noncomputable def ec60404_3596_1_6646 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6572 z)

@[reducible] noncomputable def ec60404_3596_1_6647 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6618 z ec60404_3596_1_3602

@[reducible] noncomputable def ec60404_3596_1_6648 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_6579 z)

@[reducible] noncomputable def ec60404_3596_1_6651 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6567 z)

@[reducible] noncomputable def ec60404_3596_1_6652 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_3596_1_6567 z)

@[reducible] noncomputable def ec60404_3596_1_6654 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6658 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6659 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_3596_1_6568 z)

@[reducible] noncomputable def ec60404_3596_1_6662 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6618 z ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_6664 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_6576 z)

@[reducible] noncomputable def ec60404_3596_1_6665 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6666 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6592 z)

@[reducible] noncomputable def ec60404_3596_1_6669 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6618 z ec60404_3596_1_3521

@[reducible] noncomputable def ec60404_3596_1_6670 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6618 z ec60404_3596_1_2988

@[reducible] noncomputable def ec60404_3596_1_6674 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 43) (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6675 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_6621 z)

@[reducible] noncomputable def ec60404_3596_1_6677 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6576 z) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6678 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53) (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6679 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6682 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6578 z)

@[reducible] noncomputable def ec60404_3596_1_6683 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_6570 z)

@[reducible] noncomputable def ec60404_3596_1_6684 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6576 z)

@[reducible] noncomputable def ec60404_3596_1_6686 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6576 z)

@[reducible] noncomputable def ec60404_3596_1_6687 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6567 z)

@[reducible] noncomputable def ec60404_3596_1_6688 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6603 z ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6691 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6593 z)

@[reducible] noncomputable def ec60404_3596_1_6695 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6696 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6578 z)

@[reducible] noncomputable def ec60404_3596_1_6697 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6698 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_6632 z)

@[reducible] noncomputable def ec60404_3596_1_6699 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6603 z ec60404_3596_1_2358

@[reducible] noncomputable def ec60404_3596_1_6702 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6568 z)

@[reducible] noncomputable def ec60404_3596_1_6703 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_3596_1_6571 z)

@[reducible] noncomputable def ec60404_3596_1_6706 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6632 z)

@[reducible] noncomputable def ec60404_3596_1_6709 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_6669 z)

@[reducible] noncomputable def ec60404_3596_1_6711 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec60404_3596_1_6636 z)

@[reducible] noncomputable def ec60404_3596_1_6721 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6621 z)

@[reducible] noncomputable def ec60404_3596_1_6722 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_6670 z)

@[reducible] noncomputable def ec60404_3596_1_6725 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6621 z) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_6736 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_3596_1_6639 z)

@[reducible] noncomputable def ec60404_3596_1_6738 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_6653 z)

@[reducible] noncomputable def ec60404_3596_1_6741 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_6668 c z)

@[reducible] noncomputable def ec60404_3596_1_6748 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_6660 c z)

@[reducible] noncomputable def ec60404_3596_1_6751 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6686 z)

@[reducible] noncomputable def ec60404_3596_1_6754 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6702 z)

@[reducible] noncomputable def ec60404_3596_1_6755 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6644 z)

@[reducible] noncomputable def ec60404_3596_1_6767 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6660 c z)

@[reducible] noncomputable def ec60404_3596_1_6769 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6686 z)

@[reducible] noncomputable def ec60404_3596_1_6770 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6646 z) ec60404_3596_1_2358

@[reducible] noncomputable def ec60404_3596_1_6771 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6686 z)

@[reducible] noncomputable def ec60404_3596_1_6772 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6686 z)

@[reducible] noncomputable def ec60404_3596_1_6774 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6662 z)

@[reducible] noncomputable def ec60404_3596_1_6775 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6751 z ec60404_3596_1_451

@[reducible] noncomputable def ec60404_3596_1_6776 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_213 c (ec60404_3596_1_6691 z)

@[reducible] noncomputable def ec60404_3596_1_6777 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6675 z)

@[reducible] noncomputable def ec60404_3596_1_6778 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_6691 z)

@[reducible] noncomputable def ec60404_3596_1_6779 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6754 z ec60404_3596_1_2358

@[reducible] noncomputable def ec60404_3596_1_6781 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_3596_1_6675 z)

@[reducible] noncomputable def ec60404_3596_1_6784 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6654 z)

@[reducible] noncomputable def ec60404_3596_1_6786 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_6751 z ec60404_3596_1_3063

@[reducible] noncomputable def ec60404_3596_1_6789 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6662 z) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6794 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_6648 z)

@[reducible] noncomputable def ec60404_3596_1_6796 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec60404_3596_1_6670 z)

@[reducible] noncomputable def ec60404_3596_1_6797 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_516 c (ec60404_3596_1_6687 z)

@[reducible] noncomputable def ec60404_3596_1_6804 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6668 c z)

@[reducible] noncomputable def ec60404_3596_1_6811 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6654 z) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6813 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6654 z)

@[reducible] noncomputable def ec60404_3596_1_6814 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec60404_3596_1_6647 z)

@[reducible] noncomputable def ec60404_3596_1_6815 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6654 z)

@[reducible] noncomputable def ec60404_3596_1_6817 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_3596_1_6668 c z)

@[reducible] noncomputable def ec60404_3596_1_6819 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_3138 c (ec60404_3596_1_6651 z)

@[reducible] noncomputable def ec60404_3596_1_6821 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6660 c z) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6822 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6670 z)

@[reducible] noncomputable def ec60404_3596_1_6823 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6643 c z)

@[reducible] noncomputable def ec60404_3596_1_6826 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (ec60404_3596_1_6662 z)

@[reducible] noncomputable def ec60404_3596_1_6833 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6759 V z)

@[reducible] noncomputable def ec60404_3596_1_6837 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6759 V z)

@[reducible] noncomputable def ec60404_3596_1_6838 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6719 z)

@[reducible] noncomputable def ec60404_3596_1_6842 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6719 z)

@[reducible] noncomputable def ec60404_3596_1_6849 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6722 z) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6855 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6759 V z) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_6856 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6742 c z)

@[reducible] noncomputable def ec60404_3596_1_6860 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_3596_1_6719 z)

@[reducible] noncomputable def ec60404_3596_1_6863 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6719 z)

@[reducible] noncomputable def ec60404_3596_1_6867 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_3596_1_6759 V z)

@[reducible] noncomputable def ec60404_3596_1_6876 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec60404_3596_1_6804 c z)

@[reducible] noncomputable def ec60404_3596_1_6880 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec60404_3596_1_6813 z)

@[reducible] noncomputable def ec60404_3596_1_6887 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6767 c z)

@[reducible] noncomputable def ec60404_3596_1_6888 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6774 z)

@[reducible] noncomputable def ec60404_3596_1_6900 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_2171 (ec60404_3596_1_6842 z)

@[reducible] noncomputable def ec60404_3596_1_6903 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6822 z)

@[reducible] noncomputable def ec60404_3596_1_6908 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6813 z)

@[reducible] noncomputable def ec60404_3596_1_6913 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6854 z)

@[reducible] noncomputable def ec60404_3596_1_6914 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_6833 V z)

@[reducible] noncomputable def ec60404_3596_1_6916 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_3596_1_6856 c z)

@[reducible] noncomputable def ec60404_3596_1_6919 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6859 c z)

@[reducible] noncomputable def ec60404_3596_1_6928 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6856 c z) ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_6930 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6866 c z)

@[reducible] noncomputable def ec60404_3596_1_6934 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6854 z)

@[reducible] noncomputable def ec60404_3596_1_6937 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6838 z)

@[reducible] noncomputable def ec60404_3596_1_6946 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6934 z)

@[reducible] noncomputable def ec60404_3596_1_6948 :
    Real → Nat → Real → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_596 (ec60404_3596_1_6930 c z)

@[reducible] noncomputable def ec60404_3596_1_6960 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_2792 (ec60404_3596_1_6913 z)

@[reducible] noncomputable def ec60404_3596_1_6975 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6901 a0 z)

@[reducible] noncomputable def ec60404_3596_1_6981 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_6930 c z)

@[reducible] noncomputable def ec60404_3596_1_6993 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6682 z) (ec60404_3596_1_6686 z)

@[reducible] noncomputable def ec60404_3596_1_6998 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6948 c z ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_6999 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_6930 c z)

@[reducible] noncomputable def ec60404_3596_1_7009 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_6937 z)

@[reducible] noncomputable def ec60404_3596_1_7029 :
    Real → Nat → Real → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6999 c z)

@[reducible] noncomputable def ec60404_3596_1_7052 :
    Nat → Real → Prop :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_3596_1_6960 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_7055 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7029 c z ec60404_3596_1_2354

@[reducible] noncomputable def ec60404_3596_1_7072 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_6999 c z)

@[reducible] noncomputable def ec60404_3596_1_7094 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6948 c z (ec60404_3596_1_6592 z)

@[reducible] noncomputable def ec60404_3596_1_7109 :
    Real → Nat → Real → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_596 (ec60404_3596_1_7094 c z)

@[reducible] noncomputable def ec60404_3596_1_7111 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6814 z) (ec60404_3596_1_6826 z)

@[reducible] noncomputable def ec60404_3596_1_7118 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_7094 c z)

@[reducible] noncomputable def ec60404_3596_1_7133 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6948 c z (ec60404_3596_1_6649 z)

@[reducible] noncomputable def ec60404_3596_1_7136 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_3596_1_7094 c z)

@[reducible] noncomputable def ec60404_3596_1_7137 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_7094 c z)

@[reducible] noncomputable def ec60404_3596_1_7142 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_3596_1_6837 V z) (ec60404_3596_1_6777 z)

@[reducible] noncomputable def ec60404_3596_1_7147 :
    Nat → Nat → Prop :=
  fun (z i : Nat) ↦ ec60404_3596_1_7052 z (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_7164 :
    Real → Nat → Real → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_7137 c z)

@[reducible] noncomputable def ec60404_3596_1_7196 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_7137 c z)

@[reducible] noncomputable def ec60404_3596_1_7273 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_6703 z) (ec60404_3596_1_7094 c z)

@[reducible] noncomputable def ec60404_3596_1_7275 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_3596_1_6585 V z) (ec60404_3596_1_7142 V z)

@[reducible] noncomputable def ec60404_3596_1_7276 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_3596_1_6975 a0 z) (ec60404_3596_1_6900 z)

@[reducible] noncomputable def ec60404_3596_1_7280 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_3596_1_6842 z) (ec60404_3596_1_7009 z)

@[reducible] noncomputable def ec60404_3596_1_7297 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_3596_1_2183 (ec60404_3596_1_7280 z)

@[reducible] noncomputable def ec60404_3596_1_7335 :
    (Nat → Real) → Nat → Real → Prop :=
  fun (V : Nat → Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_3596_1_7275 V z) (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_7344 :
    Real → Nat → Real → Prop :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec60404_3596_1_7276 a0 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_7369 :
    Nat → Real → Prop :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_3596_1_7297 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_7370 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_3596_1_6769 z) (ec60404_3596_1_7136 c z)

@[reducible] noncomputable def ec60404_3596_1_7403 :
    Real → Nat → Nat → Prop :=
  fun (a0 : Real) (z i : Nat) ↦ ec60404_3596_1_7344 a0 z (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_7408 :
    (Nat → Real) → Nat → Nat → Prop :=
  fun (V : Nat → Real) (z i : Nat) ↦ ec60404_3596_1_7335 V z (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_7425 :
    Nat → Nat → Prop :=
  fun (z i : Nat) ↦ ec60404_3596_1_7369 z (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_7451 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_3596_1_6819 c z) (ec60404_3596_1_7370 c z)

@[reducible] noncomputable def ec60404_3596_1_7476 :
    Real → Nat → Real → Prop :=
  fun (c : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_3596_1_7451 c z) (nat_lit 3)

@[reducible] noncomputable def ec60404_3596_1_7505 :
    Real → Nat → Nat → Prop :=
  fun (c : Real) (z i : Nat) ↦ ec60404_3596_1_7476 c z (ec60404_3596_1_92 i)

@[reducible] noncomputable def ec60404_3596_1_7870 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6856 c z

@[reducible] noncomputable def ec60404_3596_1_7875 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6919 c z

@[reducible] noncomputable def ec60404_3596_1_7876 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ ec60404_3596_1_6833 V z

@[reducible] noncomputable def ec60404_3596_1_7878 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7055 c z

@[reducible] noncomputable def ec60404_3596_1_7881 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6999 c z

@[reducible] noncomputable def ec60404_3596_1_7899 :
    Real → Nat → Real → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7109 c z

@[reducible] noncomputable def ec60404_3596_1_7904 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7133 c z

@[reducible] noncomputable def ec60404_3596_1_7906 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7094 c z

@[reducible] noncomputable def ec60404_3596_1_7909 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6797 c z

@[reducible] noncomputable def ec60404_3596_1_7913 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6998 c z

@[reducible] noncomputable def ec60404_3596_1_7915 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6930 c z

@[reducible] noncomputable def ec60404_3596_1_7926 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7118 c z

@[reducible] noncomputable def ec60404_3596_1_7933 :
    Real → Nat → Real → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6948 c z

@[reducible] noncomputable def ec60404_3596_1_7934 :
    Real → Nat → Real :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_3596_1_7276 a0 z

@[reducible] noncomputable def ec60404_3596_1_7937 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7451 c z

@[reducible] noncomputable def ec60404_3596_1_7947 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7273 c z

@[reducible] noncomputable def ec60404_3596_1_7952 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_6804 c z

@[reducible] noncomputable def ec60404_3596_1_7953 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7137 c z

@[reducible] noncomputable def ec60404_3596_1_7956 :
    (Nat → Real) → Nat → Real :=
  fun (V : Nat → Real) (z : Nat) ↦ ec60404_3596_1_7275 V z

@[reducible] noncomputable def ec60404_3596_1_7963 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_2249 m)

@[reducible] noncomputable def ec60404_3596_1_7972 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_2249 m)

@[reducible] noncomputable def ec60404_3596_1_7979 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec60404_3596_1_92 m)

@[reducible] noncomputable def ec60404_3596_1_7988 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_92 m)

@[reducible] noncomputable def ec60404_3596_1_7996 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_7877 m ec60404_3596_1_1170

@[reducible] noncomputable def ec60404_3596_1_8002 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_3596_1_7895 z m)

@[reducible] noncomputable def ec60404_3596_1_8014 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_92 m)

@[reducible] noncomputable def ec60404_3596_1_8027 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_7924 m)

@[reducible] noncomputable def ec60404_3596_1_8029 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_7924 m)

@[reducible] noncomputable def ec60404_3596_1_8038 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_2595 (ec60404_3596_1_7990 m)

@[reducible] noncomputable def ec60404_3596_1_8042 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_7988 m)

@[reducible] noncomputable def ec60404_3596_1_8060 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_8042 m ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_8061 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8027 m)

@[reducible] noncomputable def ec60404_3596_1_8064 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_6603 z (ec60404_3596_1_7988 m)

@[reducible] noncomputable def ec60404_3596_1_8067 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_1080 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_3596_1_7895 z m)) ec60404_3596_1_2219

@[reducible] noncomputable def ec60404_3596_1_8078 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_7988 m)

@[reducible] noncomputable def ec60404_3596_1_8079 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_8014 m)

@[reducible] noncomputable def ec60404_3596_1_8080 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec60404_3596_1_7996 m)

@[reducible] noncomputable def ec60404_3596_1_8086 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_7996 m) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_8090 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8007 z m)

@[reducible] noncomputable def ec60404_3596_1_8092 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_7996 m)

@[reducible] noncomputable def ec60404_3596_1_8094 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_8042 m ec60404_3596_1_2382

@[reducible] noncomputable def ec60404_3596_1_8095 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_7963 m)

@[reducible] noncomputable def ec60404_3596_1_8107 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_7996 m)

@[reducible] noncomputable def ec60404_3596_1_8108 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_8022 m)

@[reducible] noncomputable def ec60404_3596_1_8113 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_7963 m) (ec60404_3596_1_6691 z)

@[reducible] noncomputable def ec60404_3596_1_8114 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_8046 z m)

@[reducible] noncomputable def ec60404_3596_1_8116 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_8068 m)

@[reducible] noncomputable def ec60404_3596_1_8120 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8049 z m) ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_8128 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8022 m)

@[reducible] noncomputable def ec60404_3596_1_8129 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8054 z m)

@[reducible] noncomputable def ec60404_3596_1_8131 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_8083 m)

@[reducible] noncomputable def ec60404_3596_1_8134 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8049 z m)

@[reducible] noncomputable def ec60404_3596_1_8135 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_4325 (ec60404_3596_1_8089 m)

@[reducible] noncomputable def ec60404_3596_1_8136 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8040 z m)

@[reducible] noncomputable def ec60404_3596_1_8141 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8037 m)

@[reducible] noncomputable def ec60404_3596_1_8147 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8040 z m)

@[reducible] noncomputable def ec60404_3596_1_8148 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8049 z m)

@[reducible] noncomputable def ec60404_3596_1_8160 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8148 z m)

@[reducible] noncomputable def ec60404_3596_1_8164 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8083 m)

@[reducible] noncomputable def ec60404_3596_1_8165 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_8092 m)

@[reducible] noncomputable def ec60404_3596_1_8168 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8141 m)

@[reducible] noncomputable def ec60404_3596_1_8173 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8072 z m)

@[reducible] noncomputable def ec60404_3596_1_8174 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_8079 m)

@[reducible] noncomputable def ec60404_3596_1_8175 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_4267 (ec60404_3596_1_8128 m)

@[reducible] noncomputable def ec60404_3596_1_8177 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8078 m)

@[reducible] noncomputable def ec60404_3596_1_8188 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_3596_1_8145 z m)

@[reducible] noncomputable def ec60404_3596_1_8190 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec60404_3596_1_8108 m)

@[reducible] noncomputable def ec60404_3596_1_8194 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec60404_3596_1_8102 z m)

@[reducible] noncomputable def ec60404_3596_1_8195 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_8110 z m)

@[reducible] noncomputable def ec60404_3596_1_8196 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_596 (ec60404_3596_1_8049 z m) (ec60404_3596_1_6838 z)

@[reducible] noncomputable def ec60404_3596_1_8204 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec60404_3596_1_8092 m)

@[reducible] noncomputable def ec60404_3596_1_8209 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8078 m) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_8211 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_8078 m)

@[reducible] noncomputable def ec60404_3596_1_8221 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8108 m)

@[reducible] noncomputable def ec60404_3596_1_8238 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_3596_1_8152 z m)

@[reducible] noncomputable def ec60404_3596_1_8242 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8152 z m) ec60404_3596_1_778

@[reducible] noncomputable def ec60404_3596_1_8243 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8131 m)

@[reducible] noncomputable def ec60404_3596_1_8247 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8129 z m)

@[reducible] noncomputable def ec60404_3596_1_8255 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8117 z m)

@[reducible] noncomputable def ec60404_3596_1_8260 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8112 z m)

@[reducible] noncomputable def ec60404_3596_1_8263 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8124 z m)

@[reducible] noncomputable def ec60404_3596_1_8264 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8149 z m)

@[reducible] noncomputable def ec60404_3596_1_8265 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_3596_1_8110 z m)

@[reducible] noncomputable def ec60404_3596_1_8267 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_7899 c z (ec60404_3596_1_8083 m)

@[reducible] noncomputable def ec60404_3596_1_8269 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_8042 m (ec60404_3596_1_7963 m)

@[reducible] noncomputable def ec60404_3596_1_8271 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8130 z m)

@[reducible] noncomputable def ec60404_3596_1_8273 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_3596_1_8152 z m)

@[reducible] noncomputable def ec60404_3596_1_8277 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_3596_1_8145 z m)

@[reducible] noncomputable def ec60404_3596_1_8279 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8152 z m)

@[reducible] noncomputable def ec60404_3596_1_8283 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8106 m (ec60404_3596_1_7904 c z)

@[reducible] noncomputable def ec60404_3596_1_8285 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8112 z m)

@[reducible] noncomputable def ec60404_3596_1_8286 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8133 z m)

@[reducible] noncomputable def ec60404_3596_1_8288 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8145 z m)

@[reducible] noncomputable def ec60404_3596_1_8290 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8141 m)

@[reducible] noncomputable def ec60404_3596_1_8292 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8147 z m)

@[reducible] noncomputable def ec60404_3596_1_8301 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8164 m)

@[reducible] noncomputable def ec60404_3596_1_8302 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8198 z m)

@[reducible] noncomputable def ec60404_3596_1_8305 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8220 z m)

@[reducible] noncomputable def ec60404_3596_1_8306 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_6754 z (ec60404_3596_1_8164 m)

@[reducible] noncomputable def ec60404_3596_1_8308 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8168 m (ec60404_3596_1_6646 z)

@[reducible] noncomputable def ec60404_3596_1_8309 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_3596_1_8042 m (ec60404_3596_1_8027 m)

@[reducible] noncomputable def ec60404_3596_1_8311 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8215 z m)

@[reducible] noncomputable def ec60404_3596_1_8313 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_3596_1_8220 z m)

@[reducible] noncomputable def ec60404_3596_1_8314 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8135 m) (ec60404_3596_1_6675 z)

@[reducible] noncomputable def ec60404_3596_1_8317 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8170 z m)

@[reducible] noncomputable def ec60404_3596_1_8321 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_6946 z (ec60404_3596_1_8164 m)

@[reducible] noncomputable def ec60404_3596_1_8323 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8279 z m)

@[reducible] noncomputable def ec60404_3596_1_8324 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_7933 c z (ec60404_3596_1_8124 z m)

@[reducible] noncomputable def ec60404_3596_1_8325 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_8177 m)

@[reducible] noncomputable def ec60404_3596_1_8327 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8183 z m)

@[reducible] noncomputable def ec60404_3596_1_8328 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_6755 z (ec60404_3596_1_8164 m)

@[reducible] noncomputable def ec60404_3596_1_8331 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8167 z m)

@[reducible] noncomputable def ec60404_3596_1_8332 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8197 z m)

@[reducible] noncomputable def ec60404_3596_1_8333 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8200 z m)

@[reducible] noncomputable def ec60404_3596_1_8335 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_3596_1_8196 z m)

@[reducible] noncomputable def ec60404_3596_1_8342 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8196 z m)

@[reducible] noncomputable def ec60404_3596_1_8343 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_6603 z (ec60404_3596_1_8164 m)

@[reducible] noncomputable def ec60404_3596_1_8346 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8202 z m (ec60404_3596_1_7913 c z)

@[reducible] noncomputable def ec60404_3596_1_8348 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_3596_1_8279 z m)

@[reducible] noncomputable def ec60404_3596_1_8349 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_3596_1_8239 c z m)

@[reducible] noncomputable def ec60404_3596_1_8350 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8259 z m)

@[reducible] noncomputable def ec60404_3596_1_8353 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8302 z m)

@[reducible] noncomputable def ec60404_3596_1_8354 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8323 z m ec60404_3596_1_2325

@[reducible] noncomputable def ec60404_3596_1_8355 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8254 z m)

@[reducible] noncomputable def ec60404_3596_1_8358 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8257 z m)

@[reducible] noncomputable def ec60404_3596_1_8359 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8267 c z m)

@[reducible] noncomputable def ec60404_3596_1_8360 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8299 z m ec60404_3596_1_4446

@[reducible] noncomputable def ec60404_3596_1_8362 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8256 z m)

@[reducible] noncomputable def ec60404_3596_1_8364 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8090 z m) (ec60404_3596_1_7963 m)

@[reducible] noncomputable def ec60404_3596_1_8365 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8285 z m)

@[reducible] noncomputable def ec60404_3596_1_8371 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8299 z m ec60404_3596_1_4145

@[reducible] noncomputable def ec60404_3596_1_8373 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8239 c z m)

@[reducible] noncomputable def ec60404_3596_1_8378 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8202 z m (ec60404_3596_1_7875 c z)

@[reducible] noncomputable def ec60404_3596_1_8386 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8355 z m)

@[reducible] noncomputable def ec60404_3596_1_8392 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_3596_1_8378 c z m)

@[reducible] noncomputable def ec60404_3596_1_8396 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8305 z m) ec60404_3596_1_2325

@[reducible] noncomputable def ec60404_3596_1_8399 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8317 z m)

@[reducible] noncomputable def ec60404_3596_1_8402 :
    Real → Nat → Nat → Real → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8373 c z m)

@[reducible] noncomputable def ec60404_3596_1_8404 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8342 z m) ec60404_3596_1_2325

@[reducible] noncomputable def ec60404_3596_1_8407 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8334 z m)

@[reducible] noncomputable def ec60404_3596_1_8412 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8359 c z m)

@[reducible] noncomputable def ec60404_3596_1_8413 :
    Real → Nat → Nat → Real → Prop :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_3596_1_8392 c z m)

@[reducible] noncomputable def ec60404_3596_1_8414 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8355 z m)

@[reducible] noncomputable def ec60404_3596_1_8415 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8001 m (ec60404_3596_1_8285 z m)

@[reducible] noncomputable def ec60404_3596_1_8416 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8377 z m)

@[reducible] noncomputable def ec60404_3596_1_8428 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_3596_1_8356 z m)

@[reducible] noncomputable def ec60404_3596_1_8429 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8402 c z m ec60404_3596_1_2358

@[reducible] noncomputable def ec60404_3596_1_8430 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8350 z m)

@[reducible] noncomputable def ec60404_3596_1_8436 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8356 z m)

@[reducible] noncomputable def ec60404_3596_1_8437 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8378 c z m)

@[reducible] noncomputable def ec60404_3596_1_8438 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8255 z m) (ec60404_3596_1_7881 c z)

@[reducible] noncomputable def ec60404_3596_1_8443 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8362 z m) ec60404_3596_1_214

@[reducible] noncomputable def ec60404_3596_1_8444 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8378 c z m)

@[reducible] noncomputable def ec60404_3596_1_8459 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8403 z m)

@[reducible] noncomputable def ec60404_3596_1_8477 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8415 z m)

@[reducible] noncomputable def ec60404_3596_1_8488 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec60404_3596_1_8444 c z m)

@[reducible] noncomputable def ec60404_3596_1_8491 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8424 z m)

@[reducible] noncomputable def ec60404_3596_1_8499 :
    (Nat → Real) → Nat → Nat → Real :=
  fun (V : Nat → Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8447 V z m)

@[reducible] noncomputable def ec60404_3596_1_8586 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8553 z m)

@[reducible] noncomputable def ec60404_3596_1_8606 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_3596_1_8265 z m) (ec60404_3596_1_8324 c z m)

@[reducible] noncomputable def ec60404_3596_1_8796 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8731 z m)

@[reducible] noncomputable def ec60404_3596_1_8868 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_3596_1_8855 z m)

@[reducible] noncomputable def ec60404_3596_1_11981 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8279 z m

@[reducible] noncomputable def ec60404_3596_1_11986 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8090 z m

@[reducible] noncomputable def ec60404_3596_1_11988 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8264 z m

@[reducible] noncomputable def ec60404_3596_1_12051 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8327 z m

@[reducible] noncomputable def ec60404_3596_1_12054 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8120 z m

@[reducible] noncomputable def ec60404_3596_1_12065 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8354 z m

@[reducible] noncomputable def ec60404_3596_1_12066 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8333 z m

@[reducible] noncomputable def ec60404_3596_1_12074 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8306 z m

@[reducible] noncomputable def ec60404_3596_1_12075 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8148 z m

@[reducible] noncomputable def ec60404_3596_1_12086 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8288 z m

@[reducible] noncomputable def ec60404_3596_1_12090 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8285 z m

@[reducible] noncomputable def ec60404_3596_1_12096 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8477 z m

@[reducible] noncomputable def ec60404_3596_1_12103 :
    Nat → Nat → Real → Prop :=
  fun (z m : Nat) ↦ ec60404_3596_1_8188 z m

@[reducible] noncomputable def ec60404_3596_1_12104 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8335 z m

@[reducible] noncomputable def ec60404_3596_1_12126 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8279 z m

@[reducible] noncomputable def ec60404_3596_1_12137 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8238 z m

@[reducible] noncomputable def ec60404_3596_1_12150 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8342 z m

@[reducible] noncomputable def ec60404_3596_1_12160 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8365 z m

@[reducible] noncomputable def ec60404_3596_1_12165 :
    Nat → Nat → Real → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8160 z m

@[reducible] noncomputable def ec60404_3596_1_12229 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8279 z m

@[reducible] noncomputable def ec60404_3596_1_12233 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8264 z m

@[reducible] noncomputable def ec60404_3596_1_12234 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8305 z m

@[reducible] noncomputable def ec60404_3596_1_12273 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8333 z m

@[reducible] noncomputable def ec60404_3596_1_12291 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8265 z m

@[reducible] noncomputable def ec60404_3596_1_12300 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7906 c z

@[reducible] noncomputable def ec60404_3596_1_12306 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7915 c z

@[reducible] noncomputable def ec60404_3596_1_12315 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8277 z m

@[reducible] noncomputable def ec60404_3596_1_12320 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8313 z m

@[reducible] noncomputable def ec60404_3596_1_12323 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8263 z m

@[reducible] noncomputable def ec60404_3596_1_12325 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8279 z m

@[reducible] noncomputable def ec60404_3596_1_12333 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8288 z m

@[reducible] noncomputable def ec60404_3596_1_12348 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7904 c z

@[reducible] noncomputable def ec60404_3596_1_12352 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8332 z m

@[reducible] noncomputable def ec60404_3596_1_12353 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8302 z m

@[reducible] noncomputable def ec60404_3596_1_12355 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7947 c z

@[reducible] noncomputable def ec60404_3596_1_12356 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8255 z m

@[reducible] noncomputable def ec60404_3596_1_12358 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_8331 z m

@[reducible] noncomputable def ec60404_3596_1_12378 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8324 c z m

@[reducible] noncomputable def ec60404_3596_1_12402 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8392 c z m

@[reducible] noncomputable def ec60404_3596_1_12426 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8378 c z m

@[reducible] noncomputable def ec60404_3596_1_12451 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8349 c z m

@[reducible] noncomputable def ec60404_3596_1_12461 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8283 c z m

@[reducible] noncomputable def ec60404_3596_1_12463 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8606 c z m

@[reducible] noncomputable def ec60404_3596_1_12507 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12356 z m

@[reducible] noncomputable def ec60404_3596_1_12511 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12306 c z

@[reducible] noncomputable def ec60404_3596_1_12519 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12323 z m

@[reducible] noncomputable def ec60404_3596_1_12520 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12352 z m

@[reducible] noncomputable def ec60404_3596_1_12530 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12358 z m

@[reducible] noncomputable def ec60404_3596_1_12535 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12355 c z

@[reducible] noncomputable def ec60404_3596_1_12551 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12348 c z

@[reducible] noncomputable def ec60404_3596_1_12552 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12273 z m

@[reducible] noncomputable def ec60404_3596_1_12555 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12320 z m

@[reducible] noncomputable def ec60404_3596_1_12560 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12300 c z

@[reducible] noncomputable def ec60404_3596_1_12563 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12325 z m

@[reducible] noncomputable def ec60404_3596_1_12565 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12333 z m

@[reducible] noncomputable def ec60404_3596_1_12572 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12315 z m

@[reducible] noncomputable def ec60404_3596_1_12576 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12291 z m

@[reducible] noncomputable def ec60404_3596_1_12582 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12353 z m

@[reducible] noncomputable def ec60404_3596_1_12586 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12463 c z m

@[reducible] noncomputable def ec60404_3596_1_12593 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12378 c z m

@[reducible] noncomputable def ec60404_3596_1_12602 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12426 c z m

@[reducible] noncomputable def ec60404_3596_1_12607 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12402 c z m

@[reducible] noncomputable def ec60404_3596_1_12612 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12451 c z m

@[reducible] noncomputable def ec60404_3596_1_12628 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12461 c z m

@[reducible] noncomputable def ec60404_3596_1_12693 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12563 z m

@[reducible] noncomputable def ec60404_3596_1_12703 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12565 z m

@[reducible] noncomputable def ec60404_3596_1_12708 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12552 z m

@[reducible] noncomputable def ec60404_3596_1_12712 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12530 z m

@[reducible] noncomputable def ec60404_3596_1_12720 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12582 z m

@[reducible] noncomputable def ec60404_3596_1_12762 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12555 z m

@[reducible] noncomputable def ec60404_3596_1_12765 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12576 z m

@[reducible] noncomputable def ec60404_3596_1_12766 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12560 c z

@[reducible] noncomputable def ec60404_3596_1_12767 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12572 z m

@[reducible] noncomputable def ec60404_3596_1_12769 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12535 c z

@[reducible] noncomputable def ec60404_3596_1_12770 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12551 c z

@[reducible] noncomputable def ec60404_3596_1_12778 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12628 c z m

@[reducible] noncomputable def ec60404_3596_1_12781 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12612 c z m

@[reducible] noncomputable def ec60404_3596_1_12786 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12593 c z m

@[reducible] noncomputable def ec60404_3596_1_12787 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12607 c z m

@[reducible] noncomputable def ec60404_3596_1_12794 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12586 c z m

@[reducible] noncomputable def ec60404_3596_1_12799 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12602 c z m

@[reducible] noncomputable def ec60404_3596_1_12821 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12762 z m

@[reducible] noncomputable def ec60404_3596_1_12822 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12769 c z

@[reducible] noncomputable def ec60404_3596_1_12823 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12770 c z

@[reducible] noncomputable def ec60404_3596_1_12826 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_3596_1_12765 z m

@[reducible] noncomputable def ec60404_3596_1_12827 :
    Real → Nat → Real :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_12766 c z

@[reducible] noncomputable def ec60404_3596_1_12833 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12781 c z m

@[reducible] noncomputable def ec60404_3596_1_12850 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12794 c z m

@[reducible] noncomputable def ec60404_3596_1_12851 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12799 c z m

@[reducible] noncomputable def ec60404_3596_1_12853 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12786 c z m

@[reducible] noncomputable def ec60404_3596_1_12855 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12787 c z m

@[reducible] noncomputable def ec60404_3596_1_12857 :
    Real → Nat → Nat → Real :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12778 c z m

@[reducible] noncomputable def ec60404_4710_1_3 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R

@[reducible] noncomputable def ec60404_4710_1_40 :
    Nat → Nat → Nat → Real → Real → Real → Prop :=
  fun (j D : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.LW.Small j D

@[reducible] noncomputable def ec60404_4710_1_55 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R

@[reducible] noncomputable def ec60404_4710_1_62 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_131 :
    Real :=
  ec60404_4710_1_62 (nat_lit 4)

@[reducible] noncomputable def ec60404_4710_1_135 :
    Real :=
  ec60404_4710_1_62 (nat_lit 2)

@[reducible] noncomputable def ec60404_4710_1_137 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp R)

@[reducible] noncomputable def ec60404_4710_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_145 :
    Nat → Real → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_133 j)

@[reducible] noncomputable def ec60404_4710_1_152 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec60404_4710_1_51

@[reducible] noncomputable def ec60404_4710_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_130

@[reducible] noncomputable def ec60404_4710_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_139

@[reducible] noncomputable def ec60404_4710_1_180 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec60404_4710_1_51

theorem ec60404_4710_1_191 :
    @Filter.Tendsto Nat Nat (fun (x : Nat) ↦ x) ec60404_4710_1_51 ec60404_4710_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto Nat ec60404_4710_1_51

@[reducible] noncomputable def ec60404_4710_1_198 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 → Nat → Prop :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_4710_1_51

@[reducible] noncomputable def ec60404_4710_1_199 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec60404_4710_1_51 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec60404_4710_1_51

@[reducible] noncomputable def ec60404_4710_1_231 :
    Nat → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)

@[reducible] noncomputable def ec60404_4710_1_244 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)

@[reducible] noncomputable def ec60404_4710_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_4710_1_130

@[reducible] noncomputable def ec60404_4710_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_4710_1_130

@[reducible] noncomputable def ec60404_4710_1_260 :
    Nat → Real → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_231 j)

@[reducible] noncomputable def ec60404_4710_1_357 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_358 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 26615706122269192971965431808) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_364 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_366 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1747693727417147197124293990285312) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_368 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 90177536) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 26667689932512622026432708608) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_375 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_376 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_55 R) ec60404_4710_1_130

@[reducible] noncomputable def ec60404_4710_1_378 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_379 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_380 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_384 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_385 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5909873950720) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_387 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_393 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_394 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 51983810243429054467276800) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_395 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_402 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6196951987750174720) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_403 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_406 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406123445469195449401344) ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_460 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_364

@[reducible] noncomputable def ec60404_4710_1_487 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_4710_1_378

@[reducible] noncomputable def ec60404_4710_1_501 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_365

@[reducible] noncomputable def ec60404_4710_1_505 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_366

@[reducible] noncomputable def ec60404_4710_1_525 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373

@[reducible] noncomputable def ec60404_4710_1_531 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  ec60404_4710_1_180 ec60404_4710_1_152

@[reducible] noncomputable def ec60404_4710_1_711 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_528 R)

@[reducible] noncomputable def ec60404_4710_1_723 :
    Nat → Real :=
  fun (j : Nat) ↦ ec60404_4710_1_145 j ec60404_4710_1_382

@[reducible] noncomputable def ec60404_4710_1_802 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_714 D R)

@[reducible] noncomputable def ec60404_4710_1_803 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_711 R)

@[reducible] noncomputable def ec60404_4710_1_807 :
    Nat → Real :=
  fun (j : Nat) ↦ ec60404_4710_1_145 j ec60404_4710_1_501

@[reducible] noncomputable def ec60404_4710_1_808 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_711 R)

@[reducible] noncomputable def ec60404_4710_1_850 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  ec60404_4710_1_531 ec60404_4710_1_152

@[reducible] noncomputable def ec60404_4710_1_939 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)

@[reducible] noncomputable def ec60404_4710_1_940 :
    Nat → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)

@[reducible] noncomputable def ec60404_4710_1_958 :
    Nat → Real → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_940 j)

@[reducible] noncomputable def ec60404_4710_1_992 :
    Nat → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_940 j)

@[reducible] noncomputable def ec60404_4710_1_996 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_4710_1_939 R)

@[reducible] noncomputable def ec60404_4710_1_1000 :
    Nat → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)

@[reducible] noncomputable def ec60404_4710_1_1001 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_980

@[reducible] noncomputable def ec60404_4710_1_1015 :
    Nat → Real :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_988 j)

@[reducible] noncomputable def ec60404_4710_1_1021 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_980

@[reducible] noncomputable def ec60404_4710_1_1028 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_4710_1_980

@[reducible] noncomputable def ec60404_4710_1_1057 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1059 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1063 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1069 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1079 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1080 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1082 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1086 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1091 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1107 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_244 D) (ec60404_4710_1_939 R)

@[reducible] noncomputable def ec60404_4710_1_1155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_4710_1_1080

@[reducible] noncomputable def ec60404_4710_1_1197 :
    Real → Real :=
  ec60404_4710_1_326 ec60404_4710_1_1001

@[reducible] noncomputable def ec60404_4710_1_1219 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1160 D R)

@[reducible] noncomputable def ec60404_4710_1_1223 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_1160 D R)

@[reducible] noncomputable def ec60404_4710_1_1241 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)

@[reducible] noncomputable def ec60404_4710_1_1249 :
    Real :=
  ec60404_4710_1_487 ec60404_4710_1_1028

@[reducible] noncomputable def ec60404_4710_1_1288 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec60404_4710_1_1241 D R)

@[reducible] noncomputable def ec60404_4710_1_1290 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1241 D R)

@[reducible] noncomputable def ec60404_4710_1_1295 :
    Real :=
  ec60404_4710_1_460 ec60404_4710_1_1086

@[reducible] noncomputable def ec60404_4710_1_1296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_4710_1_1249

@[reducible] noncomputable def ec60404_4710_1_1303 :
    Real :=
  ec60404_4710_1_460 ec60404_4710_1_1069

@[reducible] noncomputable def ec60404_4710_1_1309 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_1290 D R)

@[reducible] noncomputable def ec60404_4710_1_1324 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_4710_1_1296

@[reducible] noncomputable def ec60404_4710_1_1330 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1290 D R)

@[reducible] noncomputable def ec60404_4710_1_1345 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 (nat_lit 3)

@[reducible] noncomputable def ec60404_4710_1_1352 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_4710_1_1309 D R)

@[reducible] noncomputable def ec60404_4710_1_1373 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  ec60404_4710_1_180 ec60404_4710_1_850 ec60404_4710_1_850

@[reducible] noncomputable def ec60404_4710_1_1412 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_4710_1_1028 (ec60404_4710_1_803 R)

@[reducible] noncomputable def ec60404_4710_1_1465 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec60404_4710_1_1345 (ec60404_4710_1_111 i)

theorem ec60404_4710_1_1616 :
    @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec60404_4710_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false ec60404_4710_1_1249 (nat_lit 3) Nat ec60404_4710_1_51 (fun (x : Nat) ↦ x) ec60404_4710_1_191

@[reducible] noncomputable def ec60404_4710_1_1646 :
    Real → Real :=
  fun (R : Real) ↦ ec60404_4710_1_487 (ec60404_4710_1_1412 R)

@[reducible] noncomputable def ec60404_4710_1_1725 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_1080 ec60404_4710_1_1086

@[reducible] noncomputable def ec60404_4710_1_1906 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_1352 D R (ec60404_4710_1_992 j)

@[reducible] noncomputable def ec60404_4710_1_1941 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_1290 D R) ec60404_4710_1_1086

@[reducible] noncomputable def ec60404_4710_1_2025 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1352 D R ec60404_4710_1_1155

@[reducible] noncomputable def ec60404_4710_1_2362 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  ec60404_4710_1_180 ec60404_4710_1_1373 ec60404_4710_1_1373

@[reducible] noncomputable def ec60404_4710_1_2462 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_4710_1_992 j) (ec60404_4710_1_2025 D R)

@[reducible] noncomputable def ec60404_4710_1_2538 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_4710_1_1223 D R) (ec60404_4710_1_1906 j D R)

@[reducible] noncomputable def ec60404_4710_1_2915 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R)

@[reducible] noncomputable def ec60404_4710_1_2941 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_2915 j D R)

@[reducible] noncomputable def ec60404_4710_1_2958 :
    Nat → Nat → Real → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_4710_1_2941 j D R)

@[reducible] noncomputable def ec60404_4710_1_2962 :
    Nat → Nat → Real → Real → Prop :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 3)

@[reducible] noncomputable def ec60404_4710_1_3035 :
    Nat → Nat → Real → Nat → Prop :=
  fun (j D : Nat) (R : Real) (i : Nat) ↦ ec60404_4710_1_2962 j D R (ec60404_4710_1_111 i)

theorem ec60404_4710_1_3136 :
    ∀ (j D : Nat) (R : Real), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec60404_4710_1_51 :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 3) Nat ec60404_4710_1_51 (fun (x : Nat) ↦ x) ec60404_4710_1_191

@[reducible] noncomputable def ec60404_4710_1_3187 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_4710_1_1646 R) (ec60404_4710_1_2538 j D R)

@[reducible] noncomputable def ec60404_4710_1_3214 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_3187 j D R)

@[reducible] noncomputable def ec60404_4710_1_3228 :
    Nat → Nat → Real → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_4710_1_3214 j D R)

@[reducible] noncomputable def ec60404_4710_1_3243 :
    Nat → Nat → Real → Real → Prop :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) (nat_lit 3)

@[reducible] noncomputable def ec60404_4710_1_3293 :
    Nat → Nat → Real → Nat → Prop :=
  fun (j D : Nat) (R : Real) (i : Nat) ↦ ec60404_4710_1_3243 j D R (ec60404_4710_1_111 i)

theorem ec60404_4710_1_3348 :
    ∀ (j D : Nat) (R : Real), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec60404_4710_1_51 :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_4710_1_3187 j D R) (nat_lit 3) Nat ec60404_4710_1_51 (fun (x : Nat) ↦ x) ec60404_4710_1_191

@[reducible] noncomputable def ec60404_4710_1_3468 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  ec60404_4710_1_180 ec60404_4710_1_2362 ec60404_4710_1_2362

@[reducible] noncomputable def ec60404_4710_1_4248 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  ec60404_4710_1_180 ec60404_4710_1_3468 ec60404_4710_1_3468

@[reducible] noncomputable def ec60404_4710_1_4721 :
    Nat → Nat → Real → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_531 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R)) ec60404_4710_1_152)) ec60404_4710_1_1373) ec60404_4710_1_2362) ec60404_4710_1_3468) ec60404_4710_1_4248)

@[reducible] noncomputable def ec60404_4710_1_4860 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1309 D R

@[reducible] noncomputable def ec60404_4710_1_4863 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1219 D R

@[reducible] noncomputable def ec60404_4710_1_4865 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1941 D R

@[reducible] noncomputable def ec60404_4710_1_4867 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_802 D R

@[reducible] noncomputable def ec60404_4710_1_4872 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1330 D R

@[reducible] noncomputable def ec60404_4710_1_4873 :
    Nat → Nat → Nat → Real → Real → Real → Prop :=
  fun (j D : Nat) ↦ ec60404_4710_1_40 j D

@[reducible] noncomputable def ec60404_4710_1_4888 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1290 D R

@[reducible] noncomputable def ec60404_4710_1_4889 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1241 D R

@[reducible] noncomputable def ec60404_4710_1_4906 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_111 z)

@[reducible] noncomputable def ec60404_4710_1_4913 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3187 j D R

@[reducible] noncomputable def ec60404_4710_1_4918 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2941 j D R

@[reducible] noncomputable def ec60404_4710_1_4919 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_111 z)

@[reducible] noncomputable def ec60404_4710_1_4924 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_4926 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2915 j D R

@[reducible] noncomputable def ec60404_4710_1_4928 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)

@[reducible] noncomputable def ec60404_4710_1_4930 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3214 j D R

@[reducible] noncomputable def ec60404_4710_1_4932 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_111 z)

@[reducible] noncomputable def ec60404_4710_1_4936 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4861 z)

@[reducible] noncomputable def ec60404_4710_1_4940 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z)

@[reducible] noncomputable def ec60404_4710_1_4943 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)

@[reducible] noncomputable def ec60404_4710_1_4944 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_4710_1_1324 (ec60404_4710_1_4932 z)

@[reducible] noncomputable def ec60404_4710_1_4946 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 43) (ec60404_4710_1_4928 z)

@[reducible] noncomputable def ec60404_4710_1_4947 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4896 z) ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_4948 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z)

@[reducible] noncomputable def ec60404_4710_1_4950 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4928 z)

@[reducible] noncomputable def ec60404_4710_1_4953 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_4710_1_4896 z)

@[reducible] noncomputable def ec60404_4710_1_4954 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_4710_1_4940 z ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_4955 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)

@[reducible] noncomputable def ec60404_4710_1_4956 :
    Nat → Real :=
  fun (z : Nat) ↦ ec60404_4710_1_4940 z ec60404_4710_1_1079

@[reducible] noncomputable def ec60404_4710_1_4958 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)

@[reducible] noncomputable def ec60404_4710_1_4964 :
    Nat → Real → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4958 z)

@[reducible] noncomputable def ec60404_4710_1_4967 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_3228 j D R (ec60404_4710_1_4932 z)

@[reducible] noncomputable def ec60404_4710_1_4972 :
    Nat → Real → Prop :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4944 z) (nat_lit 3)

@[reducible] noncomputable def ec60404_4710_1_4974 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4948 z)

@[reducible] noncomputable def ec60404_4710_1_4980 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4948 z)

@[reducible] noncomputable def ec60404_4710_1_4981 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4948 z) ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_4983 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4958 z)

@[reducible] noncomputable def ec60404_4710_1_4990 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_2958 j D R (ec60404_4710_1_4953 z)

@[reducible] noncomputable def ec60404_4710_1_4991 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4980 z)

@[reducible] noncomputable def ec60404_4710_1_5000 :
    Nat → Nat → Prop :=
  fun (z i : Nat) ↦ ec60404_4710_1_4972 z (ec60404_4710_1_111 i)

@[reducible] noncomputable def ec60404_4710_1_5002 :
    Nat → Nat → Real → Nat → Real → Prop :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (nat_lit 3)

@[reducible] noncomputable def ec60404_4710_1_5023 :
    Nat → Nat → Real → Nat → Real → Prop :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 3)

theorem ec60404_4710_1_5025 :
    ∀ (z : Nat), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4944 z) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec60404_4710_1_51 :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_4710_1_4944 z) (nat_lit 3) Nat ec60404_4710_1_51 (fun (x : Nat) ↦ x) ec60404_4710_1_191

@[reducible] noncomputable def ec60404_4710_1_5027 :
    Nat → Nat → Real → Nat → Nat → Prop :=
  fun (j D : Nat) (R : Real) (z i : Nat) ↦ ec60404_4710_1_5002 j D R z (ec60404_4710_1_111 i)

@[reducible] noncomputable def ec60404_4710_1_5039 :
    Nat → Nat → Real → Nat → Nat → Prop :=
  fun (j D : Nat) (R : Real) (z i : Nat) ↦ ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 i)

theorem ec60404_4710_1_5040 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec60404_4710_1_51 :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_4710_1_4967 j D R z) (nat_lit 3) Nat ec60404_4710_1_51 (fun (x : Nat) ↦ x) ec60404_4710_1_191

theorem ec60404_4710_1_5056 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec60404_4710_1_51 :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 3) Nat ec60404_4710_1_51 (fun (x : Nat) ↦ x) ec60404_4710_1_191

@[reducible] noncomputable def ec60404_4710_1_5153 :
    Nat → Nat → Real → Nat → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51 :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_531 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) ec60404_4710_1_1373) ec60404_4710_1_2362) ec60404_4710_1_3468) ec60404_4710_1_4248)

@[reducible] noncomputable def ec60404_4710_1_5172 :
    Real → Real :=
  fun (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny

@[reducible] noncomputable def ec60404_4710_1_5175 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4889 D R

@[reducible] noncomputable def ec60404_4710_1_5183 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4867 D R

@[reducible] noncomputable def ec60404_4710_1_5195 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4872 D R

@[reducible] noncomputable def ec60404_4710_1_5198 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4860 D R

@[reducible] noncomputable def ec60404_4710_1_5199 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4863 D R

@[reducible] noncomputable def ec60404_4710_1_5204 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4888 D R

@[reducible] noncomputable def ec60404_4710_1_5211 :
    Nat → Real → Real :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4865 D R

@[reducible] noncomputable def ec60404_4710_1_5214 :
    Real → Real :=
  fun (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T

@[reducible] noncomputable def ec60404_4710_1_5224 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5193 m ec60404_4710_1_525

@[reducible] noncomputable def ec60404_4710_1_5225 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_4710_1_5201 z m)

@[reducible] noncomputable def ec60404_4710_1_5228 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec60404_4710_1_111 m)

@[reducible] noncomputable def ec60404_4710_1_5229 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4913 j D R

@[reducible] noncomputable def ec60404_4710_1_5231 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)

@[reducible] noncomputable def ec60404_4710_1_5232 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)

@[reducible] noncomputable def ec60404_4710_1_5237 :
    Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4926 j D R

@[reducible] noncomputable def ec60404_4710_1_5245 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_111 m)

@[reducible] noncomputable def ec60404_4710_1_5248 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_4710_1_995 m)

@[reducible] noncomputable def ec60404_4710_1_5250 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5213 m)

@[reducible] noncomputable def ec60404_4710_1_5257 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)

@[reducible] noncomputable def ec60404_4710_1_5267 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5232 m)

@[reducible] noncomputable def ec60404_4710_1_5271 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5250 m ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_5272 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_4967 j D R z

@[reducible] noncomputable def ec60404_4710_1_5273 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_5213 m)

@[reducible] noncomputable def ec60404_4710_1_5277 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_1197 (ec60404_4710_1_5249 m)

@[reducible] noncomputable def ec60404_4710_1_5282 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m)

@[reducible] noncomputable def ec60404_4710_1_5283 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5250 m ec60404_4710_1_382

@[reducible] noncomputable def ec60404_4710_1_5292 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_4990 j D R z

@[reducible] noncomputable def ec60404_4710_1_5299 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5282 m ec60404_4710_1_1080

@[reducible] noncomputable def ec60404_4710_1_5304 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5282 m ec60404_4710_1_1079

@[reducible] noncomputable def ec60404_4710_1_5305 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5282 m ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_5308 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5222 m)

@[reducible] noncomputable def ec60404_4710_1_5314 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5224 m) ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_5320 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec60404_4710_1_5224 m)

@[reducible] noncomputable def ec60404_4710_1_5321 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)

@[reducible] noncomputable def ec60404_4710_1_5327 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5257 m)

@[reducible] noncomputable def ec60404_4710_1_5329 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_111 (Nat.factorial (ec60404_4710_1_5225 z m))

@[reducible] noncomputable def ec60404_4710_1_5331 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5267 m ec60404_4710_1_1063

@[reducible] noncomputable def ec60404_4710_1_5332 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5224 m)

@[reducible] noncomputable def ec60404_4710_1_5335 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5239 m)

@[reducible] noncomputable def ec60404_4710_1_5337 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5267 m ec60404_4710_1_1086

@[reducible] noncomputable def ec60404_4710_1_5343 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5257 m)

@[reducible] noncomputable def ec60404_4710_1_5345 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5278 m)

@[reducible] noncomputable def ec60404_4710_1_5346 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5255 z m)

@[reducible] noncomputable def ec60404_4710_1_5347 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)

@[reducible] noncomputable def ec60404_4710_1_5348 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_5282 m (ec60404_4710_1_4936 z)

@[reducible] noncomputable def ec60404_4710_1_5349 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5281 z m) ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_5353 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)

@[reducible] noncomputable def ec60404_4710_1_5354 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5327 m ec60404_4710_1_1086

@[reducible] noncomputable def ec60404_4710_1_5355 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5281 z m)

@[reducible] noncomputable def ec60404_4710_1_5357 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5281 z m)

@[reducible] noncomputable def ec60404_4710_1_5361 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5288 m)

@[reducible] noncomputable def ec60404_4710_1_5368 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5257 m)

@[reducible] noncomputable def ec60404_4710_1_5372 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_5201 z m))) ec60404_4710_1_961)

@[reducible] noncomputable def ec60404_4710_1_5379 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5328 m)

@[reducible] noncomputable def ec60404_4710_1_5380 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_5381 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5364 z m)

@[reducible] noncomputable def ec60404_4710_1_5382 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m)

@[reducible] noncomputable def ec60404_4710_1_5386 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5332 m)

@[reducible] noncomputable def ec60404_4710_1_5391 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5334 m)

@[reducible] noncomputable def ec60404_4710_1_5392 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5258 j m) (ec60404_4710_1_960 j)

@[reducible] noncomputable def ec60404_4710_1_5395 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)

@[reducible] noncomputable def ec60404_4710_1_5401 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5321 m)

@[reducible] noncomputable def ec60404_4710_1_5402 :
    Nat → Nat → Nat → Nat :=
  fun (j z m : Nat) ↦ ec60404_4710_1_998 j (ec60404_4710_1_333 (ec60404_4710_1_5225 z m) ec60404_4710_1_197)

@[reducible] noncomputable def ec60404_4710_1_5411 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5364 z m)

@[reducible] noncomputable def ec60404_4710_1_5413 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5282 m (ec60404_4710_1_5232 m)

@[reducible] noncomputable def ec60404_4710_1_5415 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5357 z m)

@[reducible] noncomputable def ec60404_4710_1_5416 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)

@[reducible] noncomputable def ec60404_4710_1_5417 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5360 m)

@[reducible] noncomputable def ec60404_4710_1_5418 :
    Nat → Nat → Nat → Real :=
  fun (j z m : Nat) ↦ ec60404_4710_1_111 (ec60404_4710_1_5402 j z m)

@[reducible] noncomputable def ec60404_4710_1_5422 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5357 z m) ec60404_4710_1_1079

@[reducible] noncomputable def ec60404_4710_1_5425 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_4710_1_5360 m)

@[reducible] noncomputable def ec60404_4710_1_5426 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)

@[reducible] noncomputable def ec60404_4710_1_5428 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5353 m) ec60404_4710_1_131

@[reducible] noncomputable def ec60404_4710_1_5429 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5363 j m)

@[reducible] noncomputable def ec60404_4710_1_5430 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_958 j (ec60404_4710_1_5347 m)

@[reducible] noncomputable def ec60404_4710_1_5433 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5243 m (ec60404_4710_1_5257 m)

@[reducible] noncomputable def ec60404_4710_1_5443 :
    Nat → Nat → Real → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m)

@[reducible] noncomputable def ec60404_4710_1_5453 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5371 z m)

@[reducible] noncomputable def ec60404_4710_1_5454 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_4964 z (ec60404_4710_1_5395 m)

@[reducible] noncomputable def ec60404_4710_1_5455 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5382 m)

@[reducible] noncomputable def ec60404_4710_1_5457 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_915 (ec60404_4710_1_5372 z m) ec60404_4710_1_1325

@[reducible] noncomputable def ec60404_4710_1_5460 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5403 z m)

@[reducible] noncomputable def ec60404_4710_1_5461 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5390 m)

@[reducible] noncomputable def ec60404_4710_1_5462 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5403 z m)

@[reducible] noncomputable def ec60404_4710_1_5463 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5387 z m)

@[reducible] noncomputable def ec60404_4710_1_5469 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5444 z m)

@[reducible] noncomputable def ec60404_4710_1_5470 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5433 m)

@[reducible] noncomputable def ec60404_4710_1_5471 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5443 j m ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_5475 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5434 z m)

@[reducible] noncomputable def ec60404_4710_1_5476 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_5188 D R (ec60404_4710_1_5402 j z m)

@[reducible] noncomputable def ec60404_4710_1_5478 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5383 j m (ec60404_4710_1_5175 D R)

@[reducible] noncomputable def ec60404_4710_1_5479 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5412 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5481 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m)

@[reducible] noncomputable def ec60404_4710_1_5482 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_5433 m)

@[reducible] noncomputable def ec60404_4710_1_5489 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5416 j m) ec60404_4710_1_1079

@[reducible] noncomputable def ec60404_4710_1_5502 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5446 m)

@[reducible] noncomputable def ec60404_4710_1_5506 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5444 z m)

@[reducible] noncomputable def ec60404_4710_1_5508 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5461 m) ec60404_4710_1_135

@[reducible] noncomputable def ec60404_4710_1_5515 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5480 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5524 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_4710_1_5327 m (ec60404_4710_1_5368 m)

@[reducible] noncomputable def ec60404_4710_1_5525 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5487 z m)

@[reducible] noncomputable def ec60404_4710_1_5527 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5443 j m (ec60404_4710_1_5204 D R)

@[reducible] noncomputable def ec60404_4710_1_5528 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5478 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5529 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_4710_1_5478 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5530 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5470 m) ec60404_4710_1_1086

@[reducible] noncomputable def ec60404_4710_1_5532 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5481 j m)

@[reducible] noncomputable def ec60404_4710_1_5533 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5478 j D R m) ec60404_4710_1_379

@[reducible] noncomputable def ec60404_4710_1_5535 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec60404_4710_1_5478 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5552 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_137 R) (ec60404_4710_1_5479 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5560 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5528 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5561 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5504 m)

@[reducible] noncomputable def ec60404_4710_1_5580 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5560 j D R m ec60404_4710_1_1057

@[reducible] noncomputable def ec60404_4710_1_5583 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5560 j D R m ec60404_4710_1_1059

@[reducible] noncomputable def ec60404_4710_1_5593 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5513 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5596 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5528 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5598 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_711 R) (ec60404_4710_1_5515 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5604 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5567 j m)

@[reducible] noncomputable def ec60404_4710_1_5610 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5405 j m) (ec60404_4710_1_5351 m)

@[reducible] noncomputable def ec60404_4710_1_5613 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5584 j D R m T)

@[reducible] noncomputable def ec60404_4710_1_5616 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5383 j m (ec60404_4710_1_5426 j m)

@[reducible] noncomputable def ec60404_4710_1_5645 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5621 j D R m T)

@[reducible] noncomputable def ec60404_4710_1_5648 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5214 T) (ec60404_4710_1_5593 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5649 :
    Nat → Nat → Real → Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_649 j (ec60404_4710_1_326 T (ec60404_4710_1_920 R (ec60404_4710_1_456 R (ec60404_4710_1_5476 j D R z m))))

@[reducible] noncomputable def ec60404_4710_1_5651 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_260 j (ec60404_4710_1_5613 j D R m T)

@[reducible] noncomputable def ec60404_4710_1_5652 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_4710_1_5616 j m)

@[reducible] noncomputable def ec60404_4710_1_5654 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5616 j m)

@[reducible] noncomputable def ec60404_4710_1_5659 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_1015 j)

@[reducible] noncomputable def ec60404_4710_1_5666 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5640 j D R m T)

@[reducible] noncomputable def ec60404_4710_1_5672 :
    Nat → Nat → Real → Real :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5654 j m)

@[reducible] noncomputable def ec60404_4710_1_5686 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5443 j m (ec60404_4710_1_5481 j m)

@[reducible] noncomputable def ec60404_4710_1_5694 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5672 j m ec60404_4710_1_1079

@[reducible] noncomputable def ec60404_4710_1_5695 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5672 j m ec60404_4710_1_1059

@[reducible] noncomputable def ec60404_4710_1_5737 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5724 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5759 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ @ec60404_4710_1_141 (@instHAdd Real (@Distrib.toAdd Real (@instDistribOfSemiring Real ec60404_4710_1_345))) (ec60404_4710_1_5457 z m) (ec60404_4710_1_5457 z m)

@[reducible] noncomputable def ec60404_4710_1_5768 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5604 j m) (ec60404_4710_1_5479 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5808 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5795 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5821 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5809 j D R m tiny)

@[reducible] noncomputable def ec60404_4710_1_5822 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5443 j m (ec60404_4710_1_5737 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5833 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5808 j D R m)

@[reducible] noncomputable def ec60404_4710_1_5865 :
    Nat → Nat → Real → Nat → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_326 tiny (ec60404_4710_1_326 (ec60404_4710_1_5418 j z m) (ec60404_4710_1_326 (ec60404_4710_1_698 (ec60404_4710_1_5418 j z m) (ec60404_4710_1_5402 j z m)) (ec60404_4710_1_5476 j D R z m)))

@[reducible] noncomputable def ec60404_4710_1_5975 :
    Nat → Nat → Real → Nat → Nat → Real → Real → Real :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T tiny : Real) ↦ ec60404_4710_1_282 (ec60404_4710_1_5865 j D R z m tiny) (ec60404_4710_1_5649 j D R z m T)

@[reducible] noncomputable def ec60404_4710_1_5980 :
    Nat → Nat → Real → Nat → Nat → Real → Real → Real → Prop :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T tiny : Real) ↦ ec60404_4710_1_174 (ec60404_4710_1_5975 j D R z m T tiny)

@[reducible] noncomputable def ec60404_4710_1_9250 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5528 j D R m

@[reducible] noncomputable def ec60404_4710_1_9334 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5535 j D R m

@[reducible] noncomputable def ec60404_4710_1_9336 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5645 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9338 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5666 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9346 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_5613 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9372 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_9334 j D R m

@[reducible] noncomputable def ec60404_4710_1_9373 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_9346 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9374 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_9336 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9375 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_9338 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9387 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_9374 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9388 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_9373 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9389 :
    Nat → Nat → Real → Nat → Real → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) (T : Real) ↦ ec60404_4710_1_9375 j D R m T

@[reducible] noncomputable def ec60404_4710_1_9408 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_5411 z m

@[reducible] noncomputable def ec60404_4710_1_9410 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_5506 z m

@[reducible] noncomputable def ec60404_4710_1_9414 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5481 j m

@[reducible] noncomputable def ec60404_4710_1_9422 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5426 j m

@[reducible] noncomputable def ec60404_4710_1_9436 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_5469 z m

@[reducible] noncomputable def ec60404_4710_1_9437 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5654 j m

@[reducible] noncomputable def ec60404_4710_1_9440 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_5463 z m

@[reducible] noncomputable def ec60404_4710_1_9443 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5616 j m

@[reducible] noncomputable def ec60404_4710_1_9450 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_5416 j m

@[reducible] noncomputable def ec60404_4710_1_9465 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5529 j D R m

@[reducible] noncomputable def ec60404_4710_1_9466 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5292 j D R z

@[reducible] noncomputable def ec60404_4710_1_9511 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_9422 j m

@[reducible] noncomputable def ec60404_4710_1_9512 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_9450 j m

@[reducible] noncomputable def ec60404_4710_1_9513 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_9443 j m

@[reducible] noncomputable def ec60404_4710_1_9514 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_9440 z m

@[reducible] noncomputable def ec60404_4710_1_9516 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_9437 j m

@[reducible] noncomputable def ec60404_4710_1_9517 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_9414 j m

@[reducible] noncomputable def ec60404_4710_1_9518 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_9465 j D R m

@[reducible] noncomputable def ec60404_4710_1_9562 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_9436 z m

@[reducible] noncomputable def ec60404_4710_1_9563 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_9410 z m

@[reducible] noncomputable def ec60404_4710_1_9564 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_4710_1_9408 z m

@[reducible] noncomputable def ec60404_4710_1_9588 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_9414 j m

@[reducible] noncomputable def ec60404_4710_1_9591 :
    Nat → Nat → Real :=
  fun (j m : Nat) ↦ ec60404_4710_1_9437 j m

@[reducible] noncomputable def ec60404_4710_1_9594 :
    Nat → Nat → Real → Nat → Real :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_9466 j D R z

@[reducible] noncomputable def ec60404_5613_1_2 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) B

@[reducible] noncomputable def ec60404_5613_1_55 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp B)

@[reducible] noncomputable def ec60404_5613_1_56 :
    Nat → Nat → Nat → Nat → Real → Real → Real → Prop :=
  fun (i K D : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.LW.Inequality i K D

@[reducible] noncomputable def ec60404_5613_1_60 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec60404_5613_1_39 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec60404_5613_1_39

theorem ec60404_5613_1_67 :
    @Filter.Tendsto Nat Nat (fun (x : Nat) ↦ x) ec60404_5613_1_39 ec60404_5613_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto Nat ec60404_5613_1_39

@[reducible] noncomputable def ec60404_5613_1_68 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec60404_5613_1_39

@[reducible] noncomputable def ec60404_5613_1_73 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec60404_5613_1_39

@[reducible] noncomputable def ec60404_5613_1_84 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_54 i)

@[reducible] noncomputable def ec60404_5613_1_87 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 → Nat → Prop :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_5613_1_39

@[reducible] noncomputable def ec60404_5613_1_108 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_54 i)

@[reducible] noncomputable def ec60404_5613_1_109 :
    Nat → Real :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_52 K)

@[reducible] noncomputable def ec60404_5613_1_119 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_54 i)

@[reducible] noncomputable def ec60404_5613_1_125 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)

@[reducible] noncomputable def ec60404_5613_1_149 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_125 i)

@[reducible] noncomputable def ec60404_5613_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_181 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_125 i)

@[reducible] noncomputable def ec60404_5613_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_171

@[reducible] noncomputable def ec60404_5613_1_206 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_170

@[reducible] noncomputable def ec60404_5613_1_217 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_5613_1_179

@[reducible] noncomputable def ec60404_5613_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_186

@[reducible] noncomputable def ec60404_5613_1_255 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  ec60404_5613_1_73 ec60404_5613_1_68

@[reducible] noncomputable def ec60404_5613_1_276 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_53 d) ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_361 :
    Nat → Real :=
  fun (i : Nat) ↦ ec60404_5613_1_84 i ec60404_5613_1_187

@[reducible] noncomputable def ec60404_5613_1_362 :
    Nat → Real :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_52 K) ec60404_5613_1_187

@[reducible] noncomputable def ec60404_5613_1_365 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  ec60404_5613_1_255 ec60404_5613_1_68

@[reducible] noncomputable def ec60404_5613_1_385 :
    Nat → Nat → Nat → Nat → Real → Real → Real → Prop :=
  fun (i K D : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.LW.Small (ec60404_5613_1_324 i K) D

@[reducible] noncomputable def ec60404_5613_1_421 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)

@[reducible] noncomputable def ec60404_5613_1_427 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_401 d)

@[reducible] noncomputable def ec60404_5613_1_430 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_421 d)

@[reducible] noncomputable def ec60404_5613_1_433 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_421 d)

@[reducible] noncomputable def ec60404_5613_1_434 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_5613_1_426

@[reducible] noncomputable def ec60404_5613_1_445 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_426

@[reducible] noncomputable def ec60404_5613_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec60404_5613_1_426

@[reducible] noncomputable def ec60404_5613_1_449 :
    Nat → Real :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_417 K)

@[reducible] noncomputable def ec60404_5613_1_450 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_412 i)

@[reducible] noncomputable def ec60404_5613_1_462 :
    Nat → Real :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_449 K)

@[reducible] noncomputable def ec60404_5613_1_467 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec60404_5613_1_445

@[reducible] noncomputable def ec60404_5613_1_473 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec60404_5613_1_445

@[reducible] noncomputable def ec60404_5613_1_477 :
    Nat → Real → Real :=
  fun (d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_5613_1_2 B) (ec60404_5613_1_427 d)

@[reducible] noncomputable def ec60404_5613_1_481 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_5613_1_445

@[reducible] noncomputable def ec60404_5613_1_482 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_5613_1_445

@[reducible] noncomputable def ec60404_5613_1_483 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec60404_5613_1_445

@[reducible] noncomputable def ec60404_5613_1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec60404_5613_1_445

@[reducible] noncomputable def ec60404_5613_1_486 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_445

@[reducible] noncomputable def ec60404_5613_1_526 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_5613_1_446 (ec60404_5613_1_108 i)

@[reducible] noncomputable def ec60404_5613_1_540 :
    Nat → Nat → Real → Real :=
  fun (K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_5613_1_109 K) (ec60404_5613_1_477 d B)

@[reducible] noncomputable def ec60404_5613_1_541 :
    Real :=
  ec60404_5613_1_217 ec60404_5613_1_446

@[reducible] noncomputable def ec60404_5613_1_557 :
    Real :=
  ec60404_5613_1_206 ec60404_5613_1_481

@[reducible] noncomputable def ec60404_5613_1_559 :
    Real :=
  ec60404_5613_1_206 ec60404_5613_1_484

@[reducible] noncomputable def ec60404_5613_1_580 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  ec60404_5613_1_73 ec60404_5613_1_365 ec60404_5613_1_365

@[reducible] noncomputable def ec60404_5613_1_610 :
    Nat → Real :=
  fun (i : Nat) ↦ ec60404_5613_1_217 (ec60404_5613_1_526 i)

@[reducible] noncomputable def ec60404_5613_1_671 :
    Nat → Nat → Real :=
  fun (K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_5613_1_433 d) (ec60404_5613_1_462 K)

@[reducible] noncomputable def ec60404_5613_1_684 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_486 ec60404_5613_1_481

@[reducible] noncomputable def ec60404_5613_1_748 :
    Nat → Nat → Nat → Real :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_5613_1_181 i) (ec60404_5613_1_671 K d)

@[reducible] noncomputable def ec60404_5613_1_862 :
    Nat → Nat → Nat → Real → Real :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_5613_1_610 i) (ec60404_5613_1_540 K d B)

@[reducible] noncomputable def ec60404_5613_1_875 :
    Nat → Nat → Nat → Real → Real :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_862 i K d B)

@[reducible] noncomputable def ec60404_5613_1_884 :
    Nat → Nat → Nat → Real → Real → Prop :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) (nat_lit 3)

@[reducible] noncomputable def ec60404_5613_1_886 :
    Nat → Nat → Nat → Real → Real → Real :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec60404_5613_1_875 i K d B)

@[reducible] noncomputable def ec60404_5613_1_902 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  ec60404_5613_1_73 ec60404_5613_1_580 ec60404_5613_1_580

@[reducible] noncomputable def ec60404_5613_1_904 :
    Nat → Nat → Nat → Real → Nat → Prop :=
  fun (i K d : Nat) (B : Real) (i_1 : Nat) ↦ ec60404_5613_1_884 i K d B (ec60404_5613_1_41 i_1)

theorem ec60404_5613_1_932 :
    ∀ (i K d : Nat) (B : Real), @Filter.Eventually Nat (fun (i_1 : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) (nat_lit 3) (@Nat.cast Real Real.instNatCast i_1)) ec60404_5613_1_39 :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_5613_1_862 i K d B) (nat_lit 3) Nat ec60404_5613_1_39 (fun (x : Nat) ↦ x) ec60404_5613_1_67

@[reducible] noncomputable def ec60404_5613_1_944 :
    Nat → Nat → Nat → Real :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec60404_5613_1_541 (ec60404_5613_1_748 i K d)

@[reducible] noncomputable def ec60404_5613_1_956 :
    Nat → Nat → Nat → Real :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_944 i K d)

@[reducible] noncomputable def ec60404_5613_1_965 :
    Nat → Nat → Nat → Real → Prop :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) (nat_lit 3)

@[reducible] noncomputable def ec60404_5613_1_974 :
    Nat → Nat → Nat → Real → Prop :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_956 i K d) (nat_lit 3)

@[reducible] noncomputable def ec60404_5613_1_989 :
    Nat → Nat → Nat → Nat → Prop :=
  fun (i K d i_1 : Nat) ↦ ec60404_5613_1_965 i K d (ec60404_5613_1_41 i_1)

@[reducible] noncomputable def ec60404_5613_1_999 :
    Nat → Nat → Nat → Nat → Prop :=
  fun (i K d i_1 : Nat) ↦ ec60404_5613_1_974 i K d (ec60404_5613_1_41 i_1)

theorem ec60404_5613_1_1018 :
    ∀ (i K d : Nat), @Filter.Eventually Nat (fun (i_1 : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) (nat_lit 3) (@Nat.cast Real Real.instNatCast i_1)) ec60404_5613_1_39 :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_5613_1_944 i K d) (nat_lit 3) Nat ec60404_5613_1_39 (fun (x : Nat) ↦ x) ec60404_5613_1_67

theorem ec60404_5613_1_1034 :
    ∀ (i K d : Nat), @Filter.Eventually Nat (fun (i_1 : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_956 i K d) (nat_lit 3) (@Nat.cast Real Real.instNatCast i_1)) ec60404_5613_1_39 :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_5613_1_956 i K d) (nat_lit 3) Nat ec60404_5613_1_39 (fun (x : Nat) ↦ x) ec60404_5613_1_67

@[reducible] noncomputable def ec60404_5613_1_1263 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  ec60404_5613_1_73 ec60404_5613_1_902 ec60404_5613_1_902

@[reducible] noncomputable def ec60404_5613_1_1363 :
    Nat → Nat → Nat → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_73 (ec60404_5613_1_60 (ec60404_5613_1_999 i K d) (ec60404_5613_1_1034 i K d))

@[reducible] noncomputable def ec60404_5613_1_1506 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  ec60404_5613_1_73 ec60404_5613_1_1263 ec60404_5613_1_1263

@[reducible] noncomputable def ec60404_5613_1_1660 :
    Nat → Nat → Nat → Real → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_255 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_60 (ec60404_5613_1_989 i K d) (ec60404_5613_1_1018 i K d)) (ec60404_5613_1_60 (ec60404_5613_1_904 i K d B) (ec60404_5613_1_932 i K d B))) ec60404_5613_1_365) ec60404_5613_1_580) ec60404_5613_1_902) ec60404_5613_1_1263) ec60404_5613_1_1506)

@[reducible] noncomputable def ec60404_5613_1_1744 :
    Nat → Nat → Nat → Real :=
  fun (i K d : Nat) ↦ ec60404_5613_1_944 i K d

@[reducible] noncomputable def ec60404_5613_1_1750 :
    Nat → Nat → Nat → Nat → Real → Real → Real → Prop :=
  fun (i K D : Nat) ↦ ec60404_5613_1_56 i K D

@[reducible] noncomputable def ec60404_5613_1_1752 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)

@[reducible] noncomputable def ec60404_5613_1_1757 :
    Nat → Nat → Nat → Nat → Real → Real → Real → Prop :=
  fun (i K D : Nat) ↦ ec60404_5613_1_385 i K D

@[reducible] noncomputable def ec60404_5613_1_1759 :
    Nat → Nat → Nat → Real :=
  fun (i K d : Nat) ↦ ec60404_5613_1_956 i K d

@[reducible] noncomputable def ec60404_5613_1_1778 :
    Nat → Nat → Nat → Real → Real :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_862 i K d B

@[reducible] noncomputable def ec60404_5613_1_1782 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1733 z)

@[reducible] noncomputable def ec60404_5613_1_1792 :
    Nat → Nat → Nat → Real → Real :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_875 i K d B

@[reducible] noncomputable def ec60404_5613_1_1794 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_1763 z)

@[reducible] noncomputable def ec60404_5613_1_1796 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1763 z)

@[reducible] noncomputable def ec60404_5613_1_1797 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1749 z)

@[reducible] noncomputable def ec60404_5613_1_1799 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1762 z)

@[reducible] noncomputable def ec60404_5613_1_1800 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1763 z) ec60404_5613_1_175

@[reducible] noncomputable def ec60404_5613_1_1801 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) ec60404_5613_1_175

@[reducible] noncomputable def ec60404_5613_1_1802 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z)

@[reducible] noncomputable def ec60404_5613_1_1805 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 44) (ec60404_5613_1_1752 z)

@[reducible] noncomputable def ec60404_5613_1_1806 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec60404_5613_1_1763 z)

@[reducible] noncomputable def ec60404_5613_1_1807 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54) (ec60404_5613_1_1752 z)

@[reducible] noncomputable def ec60404_5613_1_1813 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)

@[reducible] noncomputable def ec60404_5613_1_1814 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1796 z)

@[reducible] noncomputable def ec60404_5613_1_1820 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1802 z)

@[reducible] noncomputable def ec60404_5613_1_1823 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1802 z)

@[reducible] noncomputable def ec60404_5613_1_1826 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1802 z) ec60404_5613_1_175

@[reducible] noncomputable def ec60404_5613_1_1829 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1796 z)

@[reducible] noncomputable def ec60404_5613_1_1833 :
    Nat → Nat → Real :=
  fun (d z : Nat) ↦ ec60404_5613_1_430 d (ec60404_5613_1_1813 z)

@[reducible] noncomputable def ec60404_5613_1_1834 :
    Nat → Nat → Real :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)

@[reducible] noncomputable def ec60404_5613_1_1840 :
    Nat → Real :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1823 z)

@[reducible] noncomputable def ec60404_5613_1_1841 :
    Nat → Nat → Real → Real :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1834 d z)

@[reducible] noncomputable def ec60404_5613_1_1849 :
    Nat → Nat → Nat → Real → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_886 i K d B (ec60404_5613_1_1806 z)

@[reducible] noncomputable def ec60404_5613_1_1863 :
    Nat → Nat → Nat → Real → Nat → Real → Prop :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) (nat_lit 3)

@[reducible] noncomputable def ec60404_5613_1_1868 :
    Nat → Nat → Nat → Real → Nat → Nat → Prop :=
  fun (i K d : Nat) (B : Real) (z i_1 : Nat) ↦ ec60404_5613_1_1863 i K d B z (ec60404_5613_1_41 i_1)

theorem ec60404_5613_1_1872 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @Filter.Eventually Nat (fun (i_1 : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) (nat_lit 3) (@Nat.cast Real Real.instNatCast i_1)) ec60404_5613_1_39 :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec60404_5613_1_1849 i K d B z) (nat_lit 3) Nat ec60404_5613_1_39 (fun (x : Nat) ↦ x) ec60404_5613_1_67

@[reducible] noncomputable def ec60404_5613_1_1889 :
    Nat → Nat → Nat → Real → Nat → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39 :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_255 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_73 (ec60404_5613_1_1363 i K d (ec60404_5613_1_60 (ec60404_5613_1_1868 i K d B z) (ec60404_5613_1_1872 i K d B z))) ec60404_5613_1_365) ec60404_5613_1_580) ec60404_5613_1_902) ec60404_5613_1_1263) ec60404_5613_1_1506)

@[reducible] noncomputable def ec60404_5613_1_1927 :
    Nat → Nat → Real :=
  fun (d z : Nat) ↦ ec60404_5613_1_1834 d z

@[reducible] noncomputable def ec60404_5613_1_1928 :
    Nat → Nat → Real :=
  fun (d z : Nat) ↦ ec60404_5613_1_1833 d z

@[reducible] noncomputable def ec60404_5613_1_1939 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.precision (ec60404_5613_1_1915 z m)

@[reducible] noncomputable def ec60404_5613_1_1940 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_431 m)

@[reducible] noncomputable def ec60404_5613_1_1943 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_5613_1_1924 m ec60404_5613_1_248

@[reducible] noncomputable def ec60404_5613_1_1946 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)

@[reducible] noncomputable def ec60404_5613_1_1953 :
    Nat → Nat → Nat → Real :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1759 i K d

@[reducible] noncomputable def ec60404_5613_1_1955 :
    Nat → Nat → Nat → Real :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1744 i K d

@[reducible] noncomputable def ec60404_5613_1_1963 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_1915 z m))

@[reducible] noncomputable def ec60404_5613_1_1964 :
    Nat → Nat → Nat → Real → Real :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1778 i K d B

@[reducible] noncomputable def ec60404_5613_1_1965 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m)

@[reducible] noncomputable def ec60404_5613_1_1975 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1946 m)

@[reducible] noncomputable def ec60404_5613_1_1981 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_5613_1_1965 m ec60404_5613_1_175

@[reducible] noncomputable def ec60404_5613_1_1982 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_5613_1_1965 m ec60404_5613_1_486

@[reducible] noncomputable def ec60404_5613_1_1983 :
    Nat → Nat → Nat → Real → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_1849 i K d B z

@[reducible] noncomputable def ec60404_5613_1_1985 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1943 m)

@[reducible] noncomputable def ec60404_5613_1_1990 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1943 m) ec60404_5613_1_175

@[reducible] noncomputable def ec60404_5613_1_1991 :
    Nat → Nat → Nat → Real :=
  fun (d z m : Nat) ↦ ec60404_5613_1_494 d (OAI.NumberTheory.Transcendence.Exponential.ME.Param.budget (ec60404_5613_1_1915 z m))

@[reducible] noncomputable def ec60404_5613_1_2000 :
    Nat → Nat → Nat → Real :=
  fun (d z m : Nat) ↦ Real.exp (ec60404_5613_1_1991 d z m)

@[reducible] noncomputable def ec60404_5613_1_2001 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1972 m)

@[reducible] noncomputable def ec60404_5613_1_2017 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1975 m)

@[reducible] noncomputable def ec60404_5613_1_2020 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1975 m)

@[reducible] noncomputable def ec60404_5613_1_2021 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1975 m) ec60404_5613_1_175

@[reducible] noncomputable def ec60404_5613_1_2027 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1985 m)

@[reducible] noncomputable def ec60404_5613_1_2028 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)

@[reducible] noncomputable def ec60404_5613_1_2030 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_323 (ec60404_5613_1_2000 d z m) i

@[reducible] noncomputable def ec60404_5613_1_2039 :
    Nat → Real :=
  fun (m : Nat) ↦ ec60404_5613_1_1965 m (ec60404_5613_1_1940 m)

@[reducible] noncomputable def ec60404_5613_1_2047 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2022 z m)

@[reducible] noncomputable def ec60404_5613_1_2048 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2014 z m)

@[reducible] noncomputable def ec60404_5613_1_2052 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2025 z m)

@[reducible] noncomputable def ec60404_5613_1_2055 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2015 z m)

@[reducible] noncomputable def ec60404_5613_1_2057 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_5613_1_2018 z m)

@[reducible] noncomputable def ec60404_5613_1_2058 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2029 z m)

@[reducible] noncomputable def ec60404_5613_1_2062 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2022 z m) ec60404_5613_1_175

@[reducible] noncomputable def ec60404_5613_1_2063 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_2017 m)

@[reducible] noncomputable def ec60404_5613_1_2064 :
    Nat → Nat → Nat → Nat → Real → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_166 (ec60404_5613_1_2030 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2067 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2040 z m)

@[reducible] noncomputable def ec60404_5613_1_2070 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1797 z) (ec60404_5613_1_2028 m)

@[reducible] noncomputable def ec60404_5613_1_2073 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2036 z m)

@[reducible] noncomputable def ec60404_5613_1_2074 :
    Nat → Nat → Nat → Real :=
  fun (d z m : Nat) ↦ ec60404_5613_1_1841 d z (ec60404_5613_1_2028 m)

@[reducible] noncomputable def ec60404_5613_1_2075 :
    Nat → Nat → Nat → Real :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2042 d z m)

@[reducible] noncomputable def ec60404_5613_1_2077 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2031 z m)

@[reducible] noncomputable def ec60404_5613_1_2078 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1813 z) (ec60404_5613_1_2028 m)

@[reducible] noncomputable def ec60404_5613_1_2081 :
    Nat → Nat → Nat → Real :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2059 d z m)

@[reducible] noncomputable def ec60404_5613_1_2088 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_2047 z m)

@[reducible] noncomputable def ec60404_5613_1_2096 :
    Nat → Nat → Nat → Real :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)

@[reducible] noncomputable def ec60404_5613_1_2097 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2085 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2101 :
    Nat → Nat → Nat → Real → Real :=
  fun (d z m : Nat) ↦ ec60404_5613_1_166 (ec60404_5613_1_2096 d z m)

@[reducible] noncomputable def ec60404_5613_1_2102 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_5613_1_6 (ec60404_5613_1_166 (ec60404_5613_1_323 (ec60404_5613_1_1962 z m) ec60404_5613_1_75) (ec60404_5613_1_1963 z m))

@[reducible] noncomputable def ec60404_5613_1_2107 :
    Nat → Nat → Nat → Nat → Real :=
  fun (K d z m : Nat) ↦ ec60404_5613_1_260 K (ec60404_5613_1_2096 d z m)

@[reducible] noncomputable def ec60404_5613_1_2108 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2110 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_5613_1_2091 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2111 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_307 i (ec60404_5613_1_2096 d z m)

@[reducible] noncomputable def ec60404_5613_1_2113 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2091 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2114 :
    Nat → Nat → Nat → Real :=
  fun (d z m : Nat) ↦ ec60404_5613_1_2101 d z m ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_2115 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ Real.exp (ec60404_5613_1_2102 z m)

@[reducible] noncomputable def ec60404_5613_1_2121 :
    Nat → Nat → Nat → Nat → Real → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2108 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2123 :
    Nat → Nat → Nat → Nat → Real → Real :=
  fun (K d z m : Nat) ↦ ec60404_5613_1_166 (ec60404_5613_1_2107 K d z m)

@[reducible] noncomputable def ec60404_5613_1_2128 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_5613_1_2116 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2129 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2064 i d z m (ec60404_5613_1_2000 d z m)

@[reducible] noncomputable def ec60404_5613_1_2130 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_260 K (ec60404_5613_1_2108 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2131 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_260 K (ec60404_5613_1_2111 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2132 :
    Nat → Nat → Nat → Nat → Real :=
  fun (K d z m : Nat) ↦ ec60404_5613_1_260 K (ec60404_5613_1_2114 d z m)

@[reducible] noncomputable def ec60404_5613_1_2133 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_307 i (ec60404_5613_1_2114 d z m)

@[reducible] noncomputable def ec60404_5613_1_2135 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2116 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2137 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2113 i d z m) ec60404_5613_1_483

@[reducible] noncomputable def ec60404_5613_1_2143 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_307 i (ec60404_5613_1_2132 K d z m)

@[reducible] noncomputable def ec60404_5613_1_2146 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_323 (ec60404_5613_1_2129 i d z m) K

@[reducible] noncomputable def ec60404_5613_1_2147 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2135 i K d z m) ec60404_5613_1_481

@[reducible] noncomputable def ec60404_5613_1_2148 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_166 (ec60404_5613_1_2129 i d z m) (Real.exp B)

@[reducible] noncomputable def ec60404_5613_1_2154 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_307 i (ec60404_5613_1_2148 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2156 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_323 (OAI.NumberTheory.Transcendence.Exponential.ME.LW.crude i B (ec60404_5613_1_2129 i d z m)) K

@[reducible] noncomputable def ec60404_5613_1_2157 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_346 (ec60404_5613_1_2154 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2161 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2158 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2165 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2064 i d z m (ec60404_5613_1_2115 z m)

@[reducible] noncomputable def ec60404_5613_1_2170 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2164 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2175 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_260 K (ec60404_5613_1_2170 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2177 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2171 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2178 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2121 i d z m (ec60404_5613_1_2096 d z m)

@[reducible] noncomputable def ec60404_5613_1_2181 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2173 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2184 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_55 B)

@[reducible] noncomputable def ec60404_5613_1_2188 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2185 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2189 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_127 (ec60404_5613_1_2185 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2194 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_149 i (ec60404_5613_1_2181 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2196 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2107 K d z m)

@[reducible] noncomputable def ec60404_5613_1_2203 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2186 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2210 :
    Nat → Nat → Real → Nat → Nat → Real → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_166 (ec60404_5613_1_2203 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2211 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2210 i d B z m ec60404_5613_1_127

@[reducible] noncomputable def ec60404_5613_1_2213 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2198 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2215 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2203 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2216 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_260 K (ec60404_5613_1_2203 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2217 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2210 i d B z m ec60404_5613_1_171

@[reducible] noncomputable def ec60404_5613_1_2220 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2210 i d B z m (ec60404_5613_1_417 K)

@[reducible] noncomputable def ec60404_5613_1_2225 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_260 K (ec60404_5613_1_2211 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2227 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_166 (ec60404_5613_1_2064 i d z m (ec60404_5613_1_1939 z m)) (ec60404_5613_1_2156 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2228 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2220 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2229 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2220 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2271 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2269 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_3565 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_5613_1_2073 z m

@[reducible] noncomputable def ec60404_5613_1_3572 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2177 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3580 :
    Nat → Nat → Nat → Nat → Real :=
  fun (K d z m : Nat) ↦ ec60404_5613_1_2107 K d z m

@[reducible] noncomputable def ec60404_5613_1_3582 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2131 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3584 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2130 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3594 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2175 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3595 :
    Nat → Nat → Nat → Nat → Nat → Real :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2177 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3631 :
    Nat → Nat → Nat → Nat → Real :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2110 i d z m

@[reducible] noncomputable def ec60404_5613_1_3632 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2215 i d B z m

@[reducible] noncomputable def ec60404_5613_1_3633 :
    Nat → Nat → Real → Nat → Nat → Real :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2203 i d B z m

@[reducible] noncomputable def ec60404_5613_1_3636 :
    Nat → Nat → Nat → Real → Nat → Nat → Real :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2228 i K d B z m

@[reducible] noncomputable def ec60404_5613_1_3644 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_5613_1_2055 z m

@[reducible] noncomputable def ec60404_5613_1_3648 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_5613_1_2058 z m

@[reducible] noncomputable def ec60404_5613_1_3686 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_5613_1_3644 z m

@[reducible] noncomputable def ec60404_5613_1_3692 :
    Nat → Nat → Real :=
  fun (z m : Nat) ↦ ec60404_5613_1_3648 z m

@[reducible] noncomputable def ec60404_5613_1_3713 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_3712 z m)

@[reducible] noncomputable def ec60404_5613_1_3716 :
    Nat → Nat → Nat :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_3715 z m)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile Filter

@[reducible] noncomputable def ec53842_526_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_72 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec53842_526_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94

@[reducible] noncomputable def ec53842_526_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110

@[reducible] noncomputable def ec53842_526_1_209 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_526_1_94

@[reducible] noncomputable def ec53842_526_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_52

@[reducible] noncomputable def ec53842_526_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_109

@[reducible] noncomputable def ec53842_526_1_219 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154

@[reducible] noncomputable def ec53842_526_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130

@[reducible] noncomputable def ec53842_526_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114

@[reducible] noncomputable def ec53842_526_1_232 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_526_1_109

@[reducible] noncomputable def ec53842_526_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_133

@[reducible] noncomputable def ec53842_526_1_256 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec53842_526_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_110

@[reducible] noncomputable def ec53842_526_1_257 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec53842_526_1_130) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec53842_526_1_130

@[reducible] noncomputable def ec53842_526_1_274 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_114

@[reducible] noncomputable def ec53842_526_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_154

@[reducible] noncomputable def ec53842_526_1_280 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_526_1_105

@[reducible] noncomputable def ec53842_526_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_105

@[reducible] noncomputable def ec53842_526_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_213

@[reducible] noncomputable def ec53842_526_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_245

@[reducible] noncomputable def ec53842_526_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_290

@[reducible] noncomputable def ec53842_526_1_390 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec53842_526_1_186

@[reducible] noncomputable def ec53842_526_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278

@[reducible] noncomputable def ec53842_526_1_403 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_526_1_290) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec53842_526_1_290

@[reducible] noncomputable def ec53842_526_1_405 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec53842_526_1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_203

@[reducible] noncomputable def ec53842_526_1_406 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec53842_526_1_213) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec53842_526_1_213

@[reducible] noncomputable def ec53842_526_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_216

@[reducible] noncomputable def ec53842_526_1_442 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_216) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec53842_526_1_216

@[reducible] noncomputable def ec53842_526_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222

@[reducible] noncomputable def ec53842_526_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_203

@[reducible] noncomputable def ec53842_526_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_186

@[reducible] noncomputable def ec53842_526_1_476 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_224

@[reducible] noncomputable def ec53842_526_1_479 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_278

@[reducible] noncomputable def ec53842_526_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_224

@[reducible] noncomputable def ec53842_526_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186

@[reducible] noncomputable def ec53842_526_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464

@[reducible] noncomputable def ec53842_526_1_590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_487

@[reducible] noncomputable def ec53842_526_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433

@[reducible] noncomputable def ec53842_526_1_645 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369

@[reducible] noncomputable def ec53842_526_1_647 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_526_1_379 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_526_1_379

@[reducible] noncomputable def ec53842_526_1_652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_374

@[reducible] noncomputable def ec53842_526_1_658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec53842_526_1_72 ec53842_526_1_182 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_526_1_698 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec53842_526_1_374) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec53842_526_1_374

@[reducible] noncomputable def ec53842_526_1_699 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_526_1_115 ec53842_526_1_173 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_710 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec53842_526_1_455 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec53842_526_1_455) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec53842_526_1_455

@[reducible] noncomputable def ec53842_526_1_712 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399

@[reducible] noncomputable def ec53842_526_1_738 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_487 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_487) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_487

@[reducible] noncomputable def ec53842_526_1_746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_399

@[reducible] noncomputable def ec53842_526_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192186960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192186960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192186960) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192186960))

@[reducible] noncomputable def ec53842_526_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3168999735389658099011939867394048100))

@[reducible] noncomputable def ec53842_526_1_794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4816360465344682632290504616884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4816360465344682632290504616884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4816360465344682632290504616884) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4816360465344682632290504616884))

@[reducible] noncomputable def ec53842_526_1_795 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4792181948952390048795070376884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4792181948952390048795070376884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4792181948952390048795070376884) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4792181948952390048795070376884))

@[reducible] noncomputable def ec53842_526_1_797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417730746647296886625948830100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417730746647296886625948830100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417730746647296886625948830100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417730746647296886625948830100))

@[reducible] noncomputable def ec53842_526_1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746

@[reducible] noncomputable def ec53842_526_1_810 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5711526544388310391693173161176848664212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5711526544388310391693173161176848664212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5711526544388310391693173161176848664212) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5711526544388310391693173161176848664212))

@[reducible] noncomputable def ec53842_526_1_812 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544))

@[reducible] noncomputable def ec53842_526_1_813 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619392))

@[reducible] noncomputable def ec53842_526_1_822 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614081257132168798919491623322700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614081257132168798919491623322700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614081257132168798919491623322700) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39614081257132168798919491623322700))

@[reducible] noncomputable def ec53842_526_1_823 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808))

@[reducible] noncomputable def ec53842_526_1_824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825848) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825848))

@[reducible] noncomputable def ec53842_526_1_825 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862984))

@[reducible] noncomputable def ec53842_526_1_826 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7067404288))

@[reducible] noncomputable def ec53842_526_1_827 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475368975085586025587033899021110800))

@[reducible] noncomputable def ec53842_526_1_831 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475337283820580319851995025794662800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475337283820580319851995025794662800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475337283820580319851995025794662800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475337283820580319851995025794662800))

@[reducible] noncomputable def ec53842_526_1_832 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106024))

@[reducible] noncomputable def ec53842_526_1_835 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200335566221169385594257408100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200335566221169385594257408100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200335566221169385594257408100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200335566221169385594257408100))

@[reducible] noncomputable def ec53842_526_1_842 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172))

@[reducible] noncomputable def ec53842_526_1_844 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec53842_526_1_849 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec53842_526_1_72 ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec53842_526_1_851 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339817371601500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339817371601500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339817371601500) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339817371601500))

@[reducible] noncomputable def ec53842_526_1_852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440))

@[reducible] noncomputable def ec53842_526_1_857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 635007951189246000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 635007951189246000008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 635007951189246000008) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 635007951189246000008))

@[reducible] noncomputable def ec53842_526_1_858 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558139142148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558139142148) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558139142148))

@[reducible] noncomputable def ec53842_526_1_859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7434240))

@[reducible] noncomputable def ec53842_526_1_870 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304))

@[reducible] noncomputable def ec53842_526_1_874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000))

@[reducible] noncomputable def ec53842_526_1_876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400))

@[reducible] noncomputable def ec53842_526_1_878 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3868562622766813359269486407200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3868562622766813359269486407200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3868562622766813359269486407200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3868562622766813359269486407200))

@[reducible] noncomputable def ec53842_526_1_879 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1148479528633897716033127401600))

@[reducible] noncomputable def ec53842_526_1_880 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904087600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904087600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904087600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904087600))

@[reducible] noncomputable def ec53842_526_1_882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_590

@[reducible] noncomputable def ec53842_526_1_883 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 207691240516092870145196279868536487936100))

@[reducible] noncomputable def ec53842_526_1_887 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec53842_526_1_890 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200))

@[reducible] noncomputable def ec53842_526_1_891 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec53842_526_1_894 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924))

@[reducible] noncomputable def ec53842_526_1_898 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec53842_526_1_899 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec53842_526_1_901 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737950171172051174067798566509800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737950171172051174067798566509800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737950171172051174067798566509800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 950737950171172051174067798566509800))

@[reducible] noncomputable def ec53842_526_1_902 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5993661440))

@[reducible] noncomputable def ec53842_526_1_903 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000))

@[reducible] noncomputable def ec53842_526_1_904 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862728) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862728))

@[reducible] noncomputable def ec53842_526_1_905 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 571152654438831039169317316117685443333600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 571152654438831039169317316117685443333600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 571152654438831039169317316117685443333600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 571152654438831039169317316117685443333600))

@[reducible] noncomputable def ec53842_526_1_907 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29273413366476476689592274127200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29273413366476476689592274127200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29273413366476476689592274127200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29273413366476476689592274127200))

@[reducible] noncomputable def ec53842_526_1_908 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec53842_526_1_909 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066796347432032))

@[reducible] noncomputable def ec53842_526_1_910 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9550513974955570480696532803200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9550513974955570480696532803200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9550513974955570480696532803200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9550513974955570480696532803200))

@[reducible] noncomputable def ec53842_526_1_914 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2596148429267413814405987803026017485300))

@[reducible] noncomputable def ec53842_526_1_921 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25961484292674138144059878005349298999600))

@[reducible] noncomputable def ec53842_526_1_926 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_526_1_115 ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_928 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec53842_526_1_930 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419433040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419433040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419433040) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419433040))

@[reducible] noncomputable def ec53842_526_1_932 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24173680689014124978735173160))

@[reducible] noncomputable def ec53842_526_1_933 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771718000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771718000800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771718000800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771718000800))

@[reducible] noncomputable def ec53842_526_1_937 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160564))

@[reducible] noncomputable def ec53842_526_1_938 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652

@[reducible] noncomputable def ec53842_526_1_940 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7605903601369376409392542387904908800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7605903601369376409392542387904908800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7605903601369376409392542387904908800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7605903601369376409392542387904908800))

@[reducible] noncomputable def ec53842_526_1_948 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178167202800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178167202800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178167202800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4352132950612665029178167202800))

@[reducible] noncomputable def ec53842_526_1_951 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118842243771396506396758474870001600))

@[reducible] noncomputable def ec53842_526_1_954 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464))

@[reducible] noncomputable def ec53842_526_1_956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23643642967101374839131786929836025446500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23643642967101374839131786929836025446500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23643642967101374839131786929836025446500) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23643642967101374839131786929836025446500))

@[reducible] noncomputable def ec53842_526_1_960 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1204090116336170658072626156))

@[reducible] noncomputable def ec53842_526_1_963 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_590 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_590) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec53842_526_1_590

@[reducible] noncomputable def ec53842_526_1_964 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46137348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46137348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46137348) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46137348))

@[reducible] noncomputable def ec53842_526_1_967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec53842_526_1_968 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525762395120218935400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525762395120218935400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525762395120218935400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1038459371706965525762395120218935400))

@[reducible] noncomputable def ec53842_526_1_969 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec53842_526_1_970 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_746

@[reducible] noncomputable def ec53842_526_1_983 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744))

@[reducible] noncomputable def ec53842_526_1_987 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 380295180044290304077334745635880980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 380295180044290304077334745635880980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 380295180044290304077334745635880980) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 380295180044290304077334745635880980))

@[reducible] noncomputable def ec53842_526_1_988 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4401568460319631897754735851913885018459400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4401568460319631897754735851913885018459400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4401568460319631897754735851913885018459400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4401568460319631897754735851913885018459400))

@[reducible] noncomputable def ec53842_526_1_990 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558134685700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558134685700) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558134685700))

@[reducible] noncomputable def ec53842_526_1_995 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851639229258349543436001200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851639229258349543436001200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851639229258349543436001200) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851639229258349543436001200))

@[reducible] noncomputable def ec53842_526_1_997 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96094800))

@[reducible] noncomputable def ec53842_526_1_998 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872))

@[reducible] noncomputable def ec53842_526_1_999 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec53842_526_1_1000 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100))

@[reducible] noncomputable def ec53842_526_1_1004 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12980583690011919650772781861921947648100))

@[reducible] noncomputable def ec53842_526_1_1006 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350391355958890400))

@[reducible] noncomputable def ec53842_526_1_1007 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 494383734089009466610515255009216960))

@[reducible] noncomputable def ec53842_526_1_1009 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec53842_526_1_1017 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2701680341736413912086309326251636300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2701680341736413912086309326251636300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2701680341736413912086309326251636300) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2701680341736413912086309326251636300))

@[reducible] noncomputable def ec53842_526_1_1022 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178516392292583495434360008))

@[reducible] noncomputable def ec53842_526_1_1024 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def ec53842_526_1_1027 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886120004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886120004) (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886120004))

@[reducible] noncomputable def ec53842_526_1_1119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  ec53842_526_1_209 ec53842_526_1_563

@[reducible] noncomputable def ec53842_526_1_1150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799

@[reducible] noncomputable def ec53842_526_1_1159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_882 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882

@[reducible] noncomputable def ec53842_526_1_1188 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_799

@[reducible] noncomputable def ec53842_526_1_1205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec53842_526_1_115 ec53842_526_1_563 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec53842_526_1_1241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150

@[reducible] noncomputable def ec53842_526_1_1311 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1150

@[reducible] noncomputable def ec53842_526_1_1388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241

@[reducible] noncomputable def ec53842_526_1_1419 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1241

@[reducible] noncomputable def ec53842_526_1_1508 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_526_1_94) :=
  ec53842_526_1_209 ec53842_526_1_179 ec53842_526_1_699

@[reducible] noncomputable def ec53842_526_1_1510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec53842_526_1_114) :=
  ec53842_526_1_274 ec53842_526_1_180 ec53842_526_1_658

@[reducible] noncomputable def ec53842_526_1_1524 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_1388

@[reducible] noncomputable def ec53842_526_1_1597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec53842_526_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec53842_526_1_11 ec53842_526_1_173 ec53842_526_1_812

@[reducible] noncomputable def ec53842_526_1_1599 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5993661440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5993661440) ec53842_526_1_166) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5993661440) ec53842_526_1_166 ec53842_526_1_171 ec53842_526_1_902

@[reducible] noncomputable def ec53842_526_1_1601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec53842_526_1_163) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec53842_526_1_163 ec53842_526_1_180 ec53842_526_1_891

@[reducible] noncomputable def ec53842_526_1_1602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec53842_526_1_109) :=
  ec53842_526_1_232 ec53842_526_1_180 ec53842_526_1_928

@[reducible] noncomputable def ec53842_526_1_1603 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) ec53842_526_1_147) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) ec53842_526_1_147 ec53842_526_1_182 ec53842_526_1_876

@[reducible] noncomputable def ec53842_526_1_1605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec53842_526_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874

@[reducible] noncomputable def ec53842_526_1_1606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec53842_526_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) ec53842_526_1_50 ec53842_526_1_173 ec53842_526_1_823

@[reducible] noncomputable def ec53842_526_1_1607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160564) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160564) ec53842_526_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160564) ec53842_526_1_101 ec53842_526_1_182 ec53842_526_1_937

@[reducible] noncomputable def ec53842_526_1_1608 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7434240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7434240) ec53842_526_1_155) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7434240) ec53842_526_1_155 ec53842_526_1_182 ec53842_526_1_859

@[reducible] noncomputable def ec53842_526_1_1610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec53842_526_1_168) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec53842_526_1_168 ec53842_526_1_171 ec53842_526_1_903

@[reducible] noncomputable def ec53842_526_1_1611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106024) ec53842_526_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106024) ec53842_526_1_13 ec53842_526_1_182 ec53842_526_1_832

@[reducible] noncomputable def ec53842_526_1_1612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) ec53842_526_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) ec53842_526_1_0 ec53842_526_1_182 ec53842_526_1_954

end OAI.NumberTheory.Transcendence.LoopD
end


