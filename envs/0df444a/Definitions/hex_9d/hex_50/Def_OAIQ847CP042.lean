-- Prove2me | Definitions.hex_9d.hex_50.Def_OAIQ847CP042
-- name    : OAIQ847CP042
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:55:10.467129+00:00
-- url     : https://prove2.me/theorems/9d507cb4-c84b-5e3b-9efb-95deac06542e
-- title:
--   Definitions bundle OAIQ847CP042 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1391 declarations of OpenAI's Lean: 1391 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1001`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1002`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1003`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1007`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1008`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1011`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1012`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1013`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1014`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1015`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1016`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1017`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1018`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1023`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1024`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1026`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1027`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1029`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1030`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1031`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1032`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1035`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1036`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1039`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_104`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1041`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1042`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1043`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1044`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1046`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1047`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1049`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1051`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1052`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1053`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1055`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1056`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1057`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1058`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_1059` and 1351 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP039` and `OAIQ847CP040` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP044`, `OAIQ847CP045` and `OAIQ847CP046`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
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
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_bd.hex_69.Def_OAIQ847CP039
import Definitions.hex_bd.hex_8c.Def_OAIQ847CP040

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_3596_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637300891668) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5132) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30552186775620550660) ec60404_3596_1_83

@[reducible] noncomputable def ec60404_3596_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_186

@[reducible] noncomputable def ec60404_3596_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_144

@[reducible] noncomputable def ec60404_3596_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2002268112526793530146820) ec60404_3596_1_54

@[reducible] noncomputable def ec60404_3596_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8453972567412253592813589606905629638676) ec60404_3596_1_80

@[reducible] noncomputable def ec60404_3596_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_3596_1_39

@[reducible] noncomputable def ec60404_3596_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_198

@[reducible] noncomputable def ec60404_3596_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_3596_1_132

@[reducible] noncomputable def ec60404_3596_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_3596_1_179

@[reducible] noncomputable def ec60404_3596_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec60404_3596_1_123

@[reducible] noncomputable def ec60404_3596_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_3596_1_73

@[reducible] noncomputable def ec60404_3596_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_129

@[reducible] noncomputable def ec60404_3596_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) ec60404_3596_1_200

@[reducible] noncomputable def ec60404_3596_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128997384146305139050500329695215676) ec60404_3596_1_59

@[reducible] noncomputable def ec60404_3596_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_163

@[reducible] noncomputable def ec60404_3596_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_89

@[reducible] noncomputable def ec60404_3596_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216) ec60404_3596_1_164

@[reducible] noncomputable def ec60404_3596_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_20

@[reducible] noncomputable def ec60404_3596_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_63

@[reducible] noncomputable def ec60404_3596_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_30

@[reducible] noncomputable def ec60404_3596_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_191

@[reducible] noncomputable def ec60404_3596_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_3596_1_68

@[reducible] noncomputable def ec60404_3596_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_3596_1_32

@[reducible] noncomputable def ec60404_3596_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_126

@[reducible] noncomputable def ec60404_3596_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_3596_1_193

@[reducible] noncomputable def ec60404_3596_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_149

@[reducible] noncomputable def ec60404_3596_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_40

@[reducible] noncomputable def ec60404_3596_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2732) ec60404_3596_1_31

@[reducible] noncomputable def ec60404_3596_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29136835838168) ec60404_3596_1_6

@[reducible] noncomputable def ec60404_3596_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_3596_1_115

@[reducible] noncomputable def ec60404_3596_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_106

@[reducible] noncomputable def ec60404_3596_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_3596_1_71

@[reducible] noncomputable def ec60404_3596_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_3596_1_159

@[reducible] noncomputable def ec60404_3596_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_3596_1_82

@[reducible] noncomputable def ec60404_3596_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_124

@[reducible] noncomputable def ec60404_3596_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_3596_1_66

@[reducible] noncomputable def ec60404_3596_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_85

@[reducible] noncomputable def ec60404_3596_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_33

@[reducible] noncomputable def ec60404_3596_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_48

@[reducible] noncomputable def ec60404_3596_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637300891668) ec60404_3596_1_120

@[reducible] noncomputable def ec60404_3596_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) ec60404_3596_1_28

@[reducible] noncomputable def ec60404_3596_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_3596_1_170

@[reducible] noncomputable def ec60404_3596_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_192

@[reducible] noncomputable def ec60404_3596_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_97

@[reducible] noncomputable def ec60404_3596_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_3596_1_194

@[reducible] noncomputable def ec60404_3596_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17199669034907231620972405168537612) ec60404_3596_1_42

@[reducible] noncomputable def ec60404_3596_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860476) ec60404_3596_1_41

@[reducible] noncomputable def ec60404_3596_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) ec60404_3596_1_154

@[reducible] noncomputable def ec60404_3596_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_3596_1_3

@[reducible] noncomputable def ec60404_3596_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_34

@[reducible] noncomputable def ec60404_3596_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 501148) ec60404_3596_1_72

@[reducible] noncomputable def ec60404_3596_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_46

@[reducible] noncomputable def ec60404_3596_1_310 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec60404_3596_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec60404_3596_1_63

@[reducible] noncomputable def ec60404_3596_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_180

@[reducible] noncomputable def ec60404_3596_1_313 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_3596_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_3596_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_3596_1_68

@[reducible] noncomputable def ec60404_3596_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_90

@[reducible] noncomputable def ec60404_3596_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) ec60404_3596_1_135

@[reducible] noncomputable def ec60404_3596_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_86

@[reducible] noncomputable def ec60404_3596_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61

@[reducible] noncomputable def ec60404_3596_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_196

@[reducible] noncomputable def ec60404_3596_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_3596_1_98

@[reducible] noncomputable def ec60404_3596_1_321 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec60404_3596_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_186) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec60404_3596_1_186

@[reducible] noncomputable def ec60404_3596_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_3596_1_70

@[reducible] noncomputable def ec60404_3596_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_3596_1_36

@[reducible] noncomputable def ec60404_3596_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) ec60404_3596_1_38

@[reducible] noncomputable def ec60404_3596_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_3596_1_67

@[reducible] noncomputable def ec60404_3596_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_55

@[reducible] noncomputable def ec60404_3596_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5132) ec60404_3596_1_141

@[reducible] noncomputable def ec60404_3596_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) ec60404_3596_1_176

@[reducible] noncomputable def ec60404_3596_1_332 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_3596_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_3596_1_61

@[reducible] noncomputable def ec60404_3596_1_333 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec60404_3596_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_3596_1_132) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec60404_3596_1_132

@[reducible] noncomputable def ec60404_3596_1_334 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_124) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_124

@[reducible] noncomputable def ec60404_3596_1_335 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) ec60404_3596_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) ec60404_3596_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066778521620) ec60404_3596_1_51

@[reducible] noncomputable def ec60404_3596_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_3596_1_114

@[reducible] noncomputable def ec60404_3596_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_74

@[reducible] noncomputable def ec60404_3596_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_3596_1_131

@[reducible] noncomputable def ec60404_3596_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72057044273725452) ec60404_3596_1_47

@[reducible] noncomputable def ec60404_3596_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) ec60404_3596_1_195

@[reducible] noncomputable def ec60404_3596_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_3596_1_77

@[reducible] noncomputable def ec60404_3596_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_161

@[reducible] noncomputable def ec60404_3596_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_96

@[reducible] noncomputable def ec60404_3596_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_69

@[reducible] noncomputable def ec60404_3596_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_3596_1_189

@[reducible] noncomputable def ec60404_3596_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_21

@[reducible] noncomputable def ec60404_3596_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_184

@[reducible] noncomputable def ec60404_3596_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_121

@[reducible] noncomputable def ec60404_3596_1_351 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) ec60404_3596_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_3596_1_189) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860456) ec60404_3596_1_189

@[reducible] noncomputable def ec60404_3596_1_353 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637300891668) ec60404_3596_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637300891668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637300891668) ec60404_3596_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2817984856428400406154103330637300891668) ec60404_3596_1_120

@[reducible] noncomputable def ec60404_3596_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_7

@[reducible] noncomputable def ec60404_3596_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_187

@[reducible] noncomputable def ec60404_3596_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec60404_3596_1_44

@[reducible] noncomputable def ec60404_3596_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_3596_1_119

@[reducible] noncomputable def ec60404_3596_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) ec60404_3596_1_99

@[reducible] noncomputable def ec60404_3596_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_3596_1_104

@[reducible] noncomputable def ec60404_3596_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_22

@[reducible] noncomputable def ec60404_3596_1_364 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) ec60404_3596_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312206430225559404996397629560) ec60404_3596_1_55

@[reducible] noncomputable def ec60404_3596_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_146

@[reducible] noncomputable def ec60404_3596_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_3596_1_27

@[reducible] noncomputable def ec60404_3596_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_60

@[reducible] noncomputable def ec60404_3596_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_203

@[reducible] noncomputable def ec60404_3596_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) ec60404_3596_1_148

@[reducible] noncomputable def ec60404_3596_1_370 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec60404_3596_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_3596_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec60404_3596_1_82

@[reducible] noncomputable def ec60404_3596_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_24

@[reducible] noncomputable def ec60404_3596_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_3596_1_190

@[reducible] noncomputable def ec60404_3596_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_3596_1_93

@[reducible] noncomputable def ec60404_3596_1_374 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec60404_3596_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec60404_3596_1_147

@[reducible] noncomputable def ec60404_3596_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88

@[reducible] noncomputable def ec60404_3596_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_94

@[reducible] noncomputable def ec60404_3596_1_377 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_3596_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec60404_3596_1_88

@[reducible] noncomputable def ec60404_3596_1_379 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_89) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_89

@[reducible] noncomputable def ec60404_3596_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_37

@[reducible] noncomputable def ec60404_3596_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) ec60404_3596_1_51

@[reducible] noncomputable def ec60404_3596_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_3596_1_150

@[reducible] noncomputable def ec60404_3596_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_3596_1_183

@[reducible] noncomputable def ec60404_3596_1_387 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) ec60404_3596_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec60404_3596_1_33

@[reducible] noncomputable def ec60404_3596_1_388 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_224

@[reducible] noncomputable def ec60404_3596_1_389 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_357

@[reducible] noncomputable def ec60404_3596_1_391 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_230

@[reducible] noncomputable def ec60404_3596_1_401 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_347

@[reducible] noncomputable def ec60404_3596_1_403 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_231

@[reducible] noncomputable def ec60404_3596_1_404 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_375

@[reducible] noncomputable def ec60404_3596_1_405 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_358

@[reducible] noncomputable def ec60404_3596_1_407 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_242

@[reducible] noncomputable def ec60404_3596_1_411 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_318

@[reducible] noncomputable def ec60404_3596_1_418 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_290

@[reducible] noncomputable def ec60404_3596_1_419 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_375

@[reducible] noncomputable def ec60404_3596_1_420 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (c : Real) ↦ ec60404_3596_1_103 c (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec60404_3596_1_427 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_347

@[reducible] noncomputable def ec60404_3596_1_428 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_230

@[reducible] noncomputable def ec60404_3596_1_429 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_304

@[reducible] noncomputable def ec60404_3596_1_430 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_290

@[reducible] noncomputable def ec60404_3596_1_432 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_318

@[reducible] noncomputable def ec60404_3596_1_436 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_242

@[reducible] noncomputable def ec60404_3596_1_441 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_385

@[reducible] noncomputable def ec60404_3596_1_442 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_302

@[reducible] noncomputable def ec60404_3596_1_444 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_357

@[reducible] noncomputable def ec60404_3596_1_447 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_386

@[reducible] noncomputable def ec60404_3596_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_3596_1_225

@[reducible] noncomputable def ec60404_3596_1_456 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_240) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_240

@[reducible] noncomputable def ec60404_3596_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_3596_1_336

@[reducible] noncomputable def ec60404_3596_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128997384146305139050500329695215676) ec60404_3596_1_237

@[reducible] noncomputable def ec60404_3596_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_3596_1_283

@[reducible] noncomputable def ec60404_3596_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_342

@[reducible] noncomputable def ec60404_3596_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_3596_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_3596_1_318

@[reducible] noncomputable def ec60404_3596_1_465 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) ec60404_3596_1_356 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_356) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608060) ec60404_3596_1_356

@[reducible] noncomputable def ec60404_3596_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_287

@[reducible] noncomputable def ec60404_3596_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_294

@[reducible] noncomputable def ec60404_3596_1_469 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_3596_1_349 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_349) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec60404_3596_1_349

@[reducible] noncomputable def ec60404_3596_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_3596_1_375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_3596_1_375

@[reducible] noncomputable def ec60404_3596_1_474 :
    Nat :=
  ec60404_3596_1_389 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216) ec60404_3596_1_242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216) ec60404_3596_1_242

@[reducible] noncomputable def ec60404_3596_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_254

@[reducible] noncomputable def ec60404_3596_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_367

@[reducible] noncomputable def ec60404_3596_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_309

@[reducible] noncomputable def ec60404_3596_1_480 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_348 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637323173908) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_348) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_348

@[reducible] noncomputable def ec60404_3596_1_481 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) ec60404_3596_1_383 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) ec60404_3596_1_383) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066778521620) ec60404_3596_1_383

@[reducible] noncomputable def ec60404_3596_1_484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) ec60404_3596_1_340

@[reducible] noncomputable def ec60404_3596_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_349

@[reducible] noncomputable def ec60404_3596_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318

@[reducible] noncomputable def ec60404_3596_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_234

@[reducible] noncomputable def ec60404_3596_1_490 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_368

@[reducible] noncomputable def ec60404_3596_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_3596_1_323

@[reducible] noncomputable def ec60404_3596_1_494 :
    Nat :=
  ec60404_3596_1_405 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_495 :
    Nat :=
  ec60404_3596_1_419 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_496 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) ec60404_3596_1_303 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_303) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477172300) ec60404_3596_1_303

@[reducible] noncomputable def ec60404_3596_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_356

@[reducible] noncomputable def ec60404_3596_1_499 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) ec60404_3596_1_340 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) ec60404_3596_1_340) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022555940499644219396) ec60404_3596_1_340

@[reducible] noncomputable def ec60404_3596_1_500 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_220

@[reducible] noncomputable def ec60404_3596_1_501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_3596_1_373

@[reducible] noncomputable def ec60404_3596_1_503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637300891668) ec60404_3596_1_290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2817984856428400406154103330637300891668) ec60404_3596_1_290

@[reducible] noncomputable def ec60404_3596_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_286

@[reducible] noncomputable def ec60404_3596_1_505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17199669034907231620972405168537612) ec60404_3596_1_298

@[reducible] noncomputable def ec60404_3596_1_506 :
    Nat :=
  ec60404_3596_1_442 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_240

@[reducible] noncomputable def ec60404_3596_1_508 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) ec60404_3596_1_287 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_287) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec60404_3596_1_287

@[reducible] noncomputable def ec60404_3596_1_509 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec60404_3596_1_244 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_244) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec60404_3596_1_244

@[reducible] noncomputable def ec60404_3596_1_510 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec60404_3596_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_3596_1_280) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec60404_3596_1_280

@[reducible] noncomputable def ec60404_3596_1_512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec60404_3596_1_230 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_3596_1_230

@[reducible] noncomputable def ec60404_3596_1_513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_3596_1_231

@[reducible] noncomputable def ec60404_3596_1_515 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_288 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_288) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_288

@[reducible] noncomputable def ec60404_3596_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_3596_1_251

@[reducible] noncomputable def ec60404_3596_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2002268112526793530146820) ec60404_3596_1_222

@[reducible] noncomputable def ec60404_3596_1_522 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_350) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_350

@[reducible] noncomputable def ec60404_3596_1_523 :
    Nat :=
  ec60404_3596_1_404 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_3596_1_362

@[reducible] noncomputable def ec60404_3596_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_303

@[reducible] noncomputable def ec60404_3596_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_3596_1_297

@[reducible] noncomputable def ec60404_3596_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_376

@[reducible] noncomputable def ec60404_3596_1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) ec60404_3596_1_324

@[reducible] noncomputable def ec60404_3596_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_382

@[reducible] noncomputable def ec60404_3596_1_530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_244

@[reducible] noncomputable def ec60404_3596_1_533 :
    Nat :=
  ec60404_3596_1_411 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_534 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec60404_3596_1_322 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_3596_1_322) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_3596_1_322

@[reducible] noncomputable def ec60404_3596_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_229

@[reducible] noncomputable def ec60404_3596_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_3596_1_277

@[reducible] noncomputable def ec60404_3596_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_3596_1_256

@[reducible] noncomputable def ec60404_3596_1_541 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_363 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_363) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_363

@[reducible] noncomputable def ec60404_3596_1_542 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30552186775620550660) ec60404_3596_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30552186775620550660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30552186775620550660) ec60404_3596_1_219) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30552186775620550660) ec60404_3596_1_219

@[reducible] noncomputable def ec60404_3596_1_545 :
    Nat :=
  ec60404_3596_1_429 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_311

@[reducible] noncomputable def ec60404_3596_1_547 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2002268112526793530146820) ec60404_3596_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2002268112526793530146820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2002268112526793530146820) ec60404_3596_1_222) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2002268112526793530146820) ec60404_3596_1_222

@[reducible] noncomputable def ec60404_3596_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30552186775620550660) ec60404_3596_1_219

@[reducible] noncomputable def ec60404_3596_1_550 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_3596_1_323 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_3596_1_323) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_3596_1_323

@[reducible] noncomputable def ec60404_3596_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29136835838168) ec60404_3596_1_268

@[reducible] noncomputable def ec60404_3596_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) ec60404_3596_1_331

@[reducible] noncomputable def ec60404_3596_1_555 :
    Nat :=
  ec60404_3596_1_391 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_3596_1_338

@[reducible] noncomputable def ec60404_3596_1_557 :
    Nat :=
  ec60404_3596_1_430 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_558 :
    Nat :=
  ec60404_3596_1_441 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_560 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_348

@[reducible] noncomputable def ec60404_3596_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_288

@[reducible] noncomputable def ec60404_3596_1_563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_3596_1_302

@[reducible] noncomputable def ec60404_3596_1_564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_258

@[reducible] noncomputable def ec60404_3596_1_565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_344

@[reducible] noncomputable def ec60404_3596_1_567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_3596_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_3596_1_358

@[reducible] noncomputable def ec60404_3596_1_570 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_296

@[reducible] noncomputable def ec60404_3596_1_571 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29136835838168) ec60404_3596_1_268 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29136835838168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29136835838168) ec60404_3596_1_268) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29136835838168) ec60404_3596_1_268

@[reducible] noncomputable def ec60404_3596_1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_337

@[reducible] noncomputable def ec60404_3596_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_3596_1_341

@[reducible] noncomputable def ec60404_3596_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_239

@[reducible] noncomputable def ec60404_3596_1_578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) ec60404_3596_1_383

@[reducible] noncomputable def ec60404_3596_1_579 :
    Nat :=
  ec60404_3596_1_401 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_3596_1_252

@[reducible] noncomputable def ec60404_3596_1_584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_345

@[reducible] noncomputable def ec60404_3596_1_585 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_371

@[reducible] noncomputable def ec60404_3596_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_3596_1_271

@[reducible] noncomputable def ec60404_3596_1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72057044273725452) ec60404_3596_1_339

@[reducible] noncomputable def ec60404_3596_1_591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_317

@[reducible] noncomputable def ec60404_3596_1_592 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) ec60404_3596_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_376) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) ec60404_3596_1_376

@[reducible] noncomputable def ec60404_3596_1_593 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_3596_1_251 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_3596_1_251) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_3596_1_251

@[reducible] noncomputable def ec60404_3596_1_594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5132) ec60404_3596_1_327

@[reducible] noncomputable def ec60404_3596_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_221

@[reducible] noncomputable def ec60404_3596_1_597 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_229 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_229) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_229

@[reducible] noncomputable def ec60404_3596_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_365

@[reducible] noncomputable def ec60404_3596_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_282

@[reducible] noncomputable def ec60404_3596_1_600 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_265) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_265

@[reducible] noncomputable def ec60404_3596_1_603 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_3596_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_3596_1_318

@[reducible] noncomputable def ec60404_3596_1_605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_247

@[reducible] noncomputable def ec60404_3596_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_274

@[reducible] noncomputable def ec60404_3596_1_609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) ec60404_3596_1_235

@[reducible] noncomputable def ec60404_3596_1_610 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) ec60404_3596_1_326 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_326) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312206430225559404996397629560) ec60404_3596_1_326

@[reducible] noncomputable def ec60404_3596_1_611 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_3596_1_293

@[reducible] noncomputable def ec60404_3596_1_612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_3596_1_322

@[reducible] noncomputable def ec60404_3596_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_319

@[reducible] noncomputable def ec60404_3596_1_614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_3596_1_280

@[reducible] noncomputable def ec60404_3596_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) ec60404_3596_1_359

@[reducible] noncomputable def ec60404_3596_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_265

@[reducible] noncomputable def ec60404_3596_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_245

@[reducible] noncomputable def ec60404_3596_1_623 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_354

@[reducible] noncomputable def ec60404_3596_1_625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_326

@[reducible] noncomputable def ec60404_3596_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_243

@[reducible] noncomputable def ec60404_3596_1_627 :
    Nat :=
  ec60404_3596_1_432 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_629 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_282) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_282

@[reducible] noncomputable def ec60404_3596_1_631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_3596_1_233

@[reducible] noncomputable def ec60404_3596_1_632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_363

@[reducible] noncomputable def ec60404_3596_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) ec60404_3596_1_316

@[reducible] noncomputable def ec60404_3596_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_3596_1_325

@[reducible] noncomputable def ec60404_3596_1_635 :
    Nat :=
  ec60404_3596_1_418 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_637 :
    Nat :=
  ec60404_3596_1_427 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_638 :
    Nat :=
  ec60404_3596_1_447 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_642 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec60404_3596_1_220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_220) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec60404_3596_1_220

@[reducible] noncomputable def ec60404_3596_1_644 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2732) ec60404_3596_1_267

@[reducible] noncomputable def ec60404_3596_1_645 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_254) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_254

@[reducible] noncomputable def ec60404_3596_1_646 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_314

@[reducible] noncomputable def ec60404_3596_1_647 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) ec60404_3596_1_354 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_354) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178168200) ec60404_3596_1_354

@[reducible] noncomputable def ec60404_3596_1_648 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_368 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_368) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_368

@[reducible] noncomputable def ec60404_3596_1_649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_350

@[reducible] noncomputable def ec60404_3596_1_650 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_500

@[reducible] noncomputable def ec60404_3596_1_651 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_644

@[reducible] noncomputable def ec60404_3596_1_653 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_500

@[reducible] noncomputable def ec60404_3596_1_656 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_611

@[reducible] noncomputable def ec60404_3596_1_663 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_551

@[reducible] noncomputable def ec60404_3596_1_670 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_614

@[reducible] noncomputable def ec60404_3596_1_672 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_588

@[reducible] noncomputable def ec60404_3596_1_674 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_530

@[reducible] noncomputable def ec60404_3596_1_676 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_560

@[reducible] noncomputable def ec60404_3596_1_677 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_455

@[reducible] noncomputable def ec60404_3596_1_682 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_520

@[reducible] noncomputable def ec60404_3596_1_684 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_467

@[reducible] noncomputable def ec60404_3596_1_687 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_563

@[reducible] noncomputable def ec60404_3596_1_690 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_576

@[reducible] noncomputable def ec60404_3596_1_691 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_576

@[reducible] noncomputable def ec60404_3596_1_694 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_631

@[reducible] noncomputable def ec60404_3596_1_695 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_538

@[reducible] noncomputable def ec60404_3596_1_700 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_581

@[reducible] noncomputable def ec60404_3596_1_701 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_530

@[reducible] noncomputable def ec60404_3596_1_703 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_594

@[reducible] noncomputable def ec60404_3596_1_707 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_649

@[reducible] noncomputable def ec60404_3596_1_709 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_633

@[reducible] noncomputable def ec60404_3596_1_711 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_491

@[reducible] noncomputable def ec60404_3596_1_721 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_556

@[reducible] noncomputable def ec60404_3596_1_729 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_455

@[reducible] noncomputable def ec60404_3596_1_730 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_611

@[reducible] noncomputable def ec60404_3596_1_731 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_467

@[reducible] noncomputable def ec60404_3596_1_741 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_581

@[reducible] noncomputable def ec60404_3596_1_756 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_546

@[reducible] noncomputable def ec60404_3596_1_759 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_486

@[reducible] noncomputable def ec60404_3596_1_761 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_578

@[reducible] noncomputable def ec60404_3596_1_763 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_538

@[reducible] noncomputable def ec60404_3596_1_770 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_491

@[reducible] noncomputable def ec60404_3596_1_774 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_524

@[reducible] noncomputable def ec60404_3596_1_775 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_556

@[reducible] noncomputable def ec60404_3596_1_786 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_612

@[reducible] noncomputable def ec60404_3596_1_792 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_548

@[reducible] noncomputable def ec60404_3596_1_793 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_560

@[reducible] noncomputable def ec60404_3596_1_794 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_599

@[reducible] noncomputable def ec60404_3596_1_795 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_585

@[reducible] noncomputable def ec60404_3596_1_796 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_553

@[reducible] noncomputable def ec60404_3596_1_799 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_644

@[reducible] noncomputable def ec60404_3596_1_801 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_614

@[reducible] noncomputable def ec60404_3596_1_803 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_587

@[reducible] noncomputable def ec60404_3596_1_804 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_546

@[reducible] noncomputable def ec60404_3596_1_806 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_631

@[reducible] noncomputable def ec60404_3596_1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_490

@[reducible] noncomputable def ec60404_3596_1_815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_623

@[reducible] noncomputable def ec60404_3596_1_816 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) (nat_lit 1) ec60404_3596_1_214 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56668433823507643839294400))

@[reducible] noncomputable def ec60404_3596_1_817 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_3596_1_486 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_3596_1_486

@[reducible] noncomputable def ec60404_3596_1_820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_565

@[reducible] noncomputable def ec60404_3596_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_498

@[reducible] noncomputable def ec60404_3596_1_824 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_3596_1_491 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_3596_1_491

@[reducible] noncomputable def ec60404_3596_1_828 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_646

@[reducible] noncomputable def ec60404_3596_1_829 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_490 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_490) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_490

@[reducible] noncomputable def ec60404_3596_1_838 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_529

@[reducible] noncomputable def ec60404_3596_1_842 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) ec60404_3596_1_609

@[reducible] noncomputable def ec60404_3596_1_844 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) ec60404_3596_1_578 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19342813113834066778521620) ec60404_3596_1_578

@[reducible] noncomputable def ec60404_3596_1_847 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_584

@[reducible] noncomputable def ec60404_3596_1_852 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) ec60404_3596_1_527 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_527) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) ec60404_3596_1_527

@[reducible] noncomputable def ec60404_3596_1_855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_575

@[reducible] noncomputable def ec60404_3596_1_857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_649 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_649

@[reducible] noncomputable def ec60404_3596_1_858 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_489

@[reducible] noncomputable def ec60404_3596_1_867 :
    Nat :=
  ec60404_3596_1_684 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_869 :
    Nat :=
  ec60404_3596_1_759 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_870 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) ec60404_3596_1_616

@[reducible] noncomputable def ec60404_3596_1_875 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_598

@[reducible] noncomputable def ec60404_3596_1_876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec60404_3596_1_614 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec60404_3596_1_614

@[reducible] noncomputable def ec60404_3596_1_880 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) ec60404_3596_1_206 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec60404_3596_1_891 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_3596_1_634

@[reducible] noncomputable def ec60404_3596_1_892 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) ec60404_3596_1_646 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_646) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec60404_3596_1_646

@[reducible] noncomputable def ec60404_3596_1_896 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_535) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_535

@[reducible] noncomputable def ec60404_3596_1_899 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) ec60404_3596_1_525 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_525) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477172300) ec60404_3596_1_525

@[reducible] noncomputable def ec60404_3596_1_901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_468

@[reducible] noncomputable def ec60404_3596_1_905 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_625

@[reducible] noncomputable def ec60404_3596_1_910 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) ec60404_3596_1_467 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec60404_3596_1_467

@[reducible] noncomputable def ec60404_3596_1_916 :
    Nat :=
  ec60404_3596_1_730 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) ec60404_3596_1_528

@[reducible] noncomputable def ec60404_3596_1_928 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_507 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_507

@[reducible] noncomputable def ec60404_3596_1_929 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec60404_3596_1_500 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_3596_1_500

@[reducible] noncomputable def ec60404_3596_1_932 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17199669034907231620972405168537612) ec60404_3596_1_505

@[reducible] noncomputable def ec60404_3596_1_935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_606

@[reducible] noncomputable def ec60404_3596_1_946 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29136835838168) ec60404_3596_1_551 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29136835838168) ec60404_3596_1_551

@[reducible] noncomputable def ec60404_3596_1_948 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_619

@[reducible] noncomputable def ec60404_3596_1_954 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_599 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_599

@[reducible] noncomputable def ec60404_3596_1_956 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_525

@[reducible] noncomputable def ec60404_3596_1_959 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_3596_1_526 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_3596_1_526) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_3596_1_526

@[reducible] noncomputable def ec60404_3596_1_960 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_535

@[reducible] noncomputable def ec60404_3596_1_965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_605

@[reducible] noncomputable def ec60404_3596_1_967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec60404_3596_1_612 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec60404_3596_1_612

@[reducible] noncomputable def ec60404_3596_1_971 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128997384146305139050500329695215676) ec60404_3596_1_459

@[reducible] noncomputable def ec60404_3596_1_972 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_504

@[reducible] noncomputable def ec60404_3596_1_979 :
    Nat :=
  ec60404_3596_1_653 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_983 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_3596_1_536

@[reducible] noncomputable def ec60404_3596_1_990 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30552186775620550660) ec60404_3596_1_548 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30552186775620550660) ec60404_3596_1_548

@[reducible] noncomputable def ec60404_3596_1_1001 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_626

@[reducible] noncomputable def ec60404_3596_1_1002 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_3596_1_506

@[reducible] noncomputable def ec60404_3596_1_1003 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_3596_1_457

@[reducible] noncomputable def ec60404_3596_1_1007 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) ec60404_3596_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_3596_1_634) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_3596_1_634

@[reducible] noncomputable def ec60404_3596_1_1008 :
    Nat :=
  ec60404_3596_1_682 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1011 :
    Nat :=
  ec60404_3596_1_428 ec60404_3596_1_132

@[reducible] noncomputable def ec60404_3596_1_1012 :
    Nat :=
  ec60404_3596_1_770 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1013 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_3596_1_526

@[reducible] noncomputable def ec60404_3596_1_1014 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_3596_1_627

@[reducible] noncomputable def ec60404_3596_1_1015 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_3596_1_558

@[reducible] noncomputable def ec60404_3596_1_1016 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_3596_1_545

@[reducible] noncomputable def ec60404_3596_1_1017 :
    Nat :=
  ec60404_3596_1_407 ec60404_3596_1_164

@[reducible] noncomputable def ec60404_3596_1_1018 :
    Nat :=
  ec60404_3596_1_774 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1023 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_478

@[reducible] noncomputable def ec60404_3596_1_1024 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_3596_1_460

@[reducible] noncomputable def ec60404_3596_1_1026 :
    Nat :=
  ec60404_3596_1_795 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1027 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_591

@[reducible] noncomputable def ec60404_3596_1_1029 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2002268112526793530146820) ec60404_3596_1_520 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2002268112526793530146820) ec60404_3596_1_520

@[reducible] noncomputable def ec60404_3596_1_1030 :
    Nat :=
  Nat.add ec60404_3596_1_555 (nat_lit 0)

@[reducible] noncomputable def ec60404_3596_1_1031 :
    Nat :=
  ec60404_3596_1_441 ec60404_3596_1_150

@[reducible] noncomputable def ec60404_3596_1_1032 :
    Nat :=
  ec60404_3596_1_711 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1035 :
    Nat :=
  ec60404_3596_1_700 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1036 :
    Nat :=
  ec60404_3596_1_418 ec60404_3596_1_120

@[reducible] noncomputable def ec60404_3596_1_1039 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_561

@[reducible] noncomputable def ec60404_3596_1_1041 :
    Nat :=
  ec60404_3596_1_691 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1042 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_618 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_618

@[reducible] noncomputable def ec60404_3596_1_1043 :
    Nat :=
  Nat.mul (nat_lit 594) ec60404_3596_1_638

@[reducible] noncomputable def ec60404_3596_1_1044 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_527

@[reducible] noncomputable def ec60404_3596_1_1046 :
    Nat :=
  ec60404_3596_1_701 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1047 :
    Nat :=
  ec60404_3596_1_444 ec60404_3596_1_44

@[reducible] noncomputable def ec60404_3596_1_1049 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_3596_1_533

@[reducible] noncomputable def ec60404_3596_1_1051 :
    Nat :=
  ec60404_3596_1_388 ec60404_3596_1_80

@[reducible] noncomputable def ec60404_3596_1_1052 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec60404_3596_1_530 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec60404_3596_1_530

@[reducible] noncomputable def ec60404_3596_1_1053 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_477

@[reducible] noncomputable def ec60404_3596_1_1055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_613

@[reducible] noncomputable def ec60404_3596_1_1056 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_485

@[reducible] noncomputable def ec60404_3596_1_1057 :
    Nat :=
  ec60404_3596_1_729 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1058 :
    Nat :=
  ec60404_3596_1_792 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1059 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_3596_1_485 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_485) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec60404_3596_1_485

@[reducible] noncomputable def ec60404_3596_1_1061 :
    Nat :=
  ec60404_3596_1_709 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_595

@[reducible] noncomputable def ec60404_3596_1_1063 :
    Nat :=
  ec60404_3596_1_656 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1064 :
    Nat :=
  ec60404_3596_1_403 ec60404_3596_1_179

@[reducible] noncomputable def ec60404_3596_1_1066 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_3596_1_523

@[reducible] noncomputable def ec60404_3596_1_1067 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_3596_1_635

@[reducible] noncomputable def ec60404_3596_1_1068 :
    Nat :=
  ec60404_3596_1_806 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1069 :
    Nat :=
  ec60404_3596_1_690 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1070 :
    Nat :=
  ec60404_3596_1_650 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1071 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_3596_1_495

@[reducible] noncomputable def ec60404_3596_1_1073 :
    Nat :=
  ec60404_3596_1_721 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1074 :
    Nat :=
  ec60404_3596_1_763 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1076 :
    Nat :=
  ec60404_3596_1_756 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1078 :
    Nat :=
  ec60404_3596_1_707 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1083 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_632

@[reducible] noncomputable def ec60404_3596_1_1084 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_3596_1_517 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_3596_1_517

@[reducible] noncomputable def ec60404_3596_1_1085 :
    Nat :=
  ec60404_3596_1_741 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1086 :
    Nat :=
  ec60404_3596_1_389 ec60404_3596_1_44

@[reducible] noncomputable def ec60404_3596_1_1089 :
    Nat :=
  ec60404_3596_1_761 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1090 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_3596_1_579

@[reducible] noncomputable def ec60404_3596_1_1091 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) ec60404_3596_1_484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131220643022555940499644219396) ec60404_3596_1_484

@[reducible] noncomputable def ec60404_3596_1_1092 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) ec60404_3596_1_598 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_598) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760) ec60404_3596_1_598

@[reducible] noncomputable def ec60404_3596_1_1093 :
    Nat :=
  ec60404_3596_1_436 ec60404_3596_1_164

@[reducible] noncomputable def ec60404_3596_1_1094 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_564

@[reducible] noncomputable def ec60404_3596_1_1095 :
    Nat :=
  ec60404_3596_1_804 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1096 :
    Nat :=
  ec60404_3596_1_430 ec60404_3596_1_120

@[reducible] noncomputable def ec60404_3596_1_1097 :
    Nat :=
  ec60404_3596_1_674 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1099 :
    Nat :=
  ec60404_3596_1_687 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1100 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) ec60404_3596_1_623 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_623) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178168200) ec60404_3596_1_623

@[reducible] noncomputable def ec60404_3596_1_1101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  ec60404_3596_1_18 ec60404_3596_1_205 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec60404_3596_1_1105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_476

@[reducible] noncomputable def ec60404_3596_1_1106 :
    Nat :=
  ec60404_3596_1_799 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1107 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) ec60404_3596_1_498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_498) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608060) ec60404_3596_1_498

@[reducible] noncomputable def ec60404_3596_1_1108 :
    Nat :=
  ec60404_3596_1_796 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1109 :
    Nat :=
  ec60404_3596_1_794 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1111 :
    Nat :=
  ec60404_3596_1_676 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1114 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_3596_1_494

@[reducible] noncomputable def ec60404_3596_1_1115 :
    Nat :=
  Nat.mul (nat_lit 704496214107100101538525832659325222912) ec60404_3596_1_557

@[reducible] noncomputable def ec60404_3596_1_1116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_560 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_560

@[reducible] noncomputable def ec60404_3596_1_1118 :
    Nat :=
  ec60404_3596_1_775 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1119 :
    Nat :=
  ec60404_3596_1_694 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1120 :
    Nat :=
  ec60404_3596_1_801 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1121 :
    Nat :=
  ec60404_3596_1_803 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1124 :
    Nat :=
  ec60404_3596_1_731 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1125 :
    Nat :=
  ec60404_3596_1_786 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1126 :
    Nat :=
  ec60404_3596_1_695 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1128 :
    Nat :=
  ec60404_3596_1_672 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1129 :
    Nat :=
  ec60404_3596_1_663 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1130 :
    Nat :=
  ec60404_3596_1_793 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1131 :
    Nat :=
  Nat.mul (nat_lit 122190332010582695215109) ec60404_3596_1_637

@[reducible] noncomputable def ec60404_3596_1_1133 :
    Nat :=
  Nat.add ec60404_3596_1_474 (nat_lit 0)

@[reducible] noncomputable def ec60404_3596_1_1135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_570

@[reducible] noncomputable def ec60404_3596_1_1139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_1055

@[reducible] noncomputable def ec60404_3596_1_1140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_1024

@[reducible] noncomputable def ec60404_3596_1_1141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_842

@[reducible] noncomputable def ec60404_3596_1_1142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_1062

@[reducible] noncomputable def ec60404_3596_1_1143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_1056

@[reducible] noncomputable def ec60404_3596_1_1144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_828

@[reducible] noncomputable def ec60404_3596_1_1145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_983

@[reducible] noncomputable def ec60404_3596_1_1146 :
    Nat → Nat :=
  Nat.add ec60404_3596_1_867

@[reducible] noncomputable def ec60404_3596_1_1147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_927

@[reducible] noncomputable def ec60404_3596_1_1148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_1003

@[reducible] noncomputable def ec60404_3596_1_1149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_1013

@[reducible] noncomputable def ec60404_3596_1_1151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_891

@[reducible] noncomputable def ec60404_3596_1_1152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_1013

@[reducible] noncomputable def ec60404_3596_1_1153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_948

@[reducible] noncomputable def ec60404_3596_1_1154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_932

@[reducible] noncomputable def ec60404_3596_1_1155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_1003

@[reducible] noncomputable def ec60404_3596_1_1157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_948

@[reducible] noncomputable def ec60404_3596_1_1158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_875

@[reducible] noncomputable def ec60404_3596_1_1159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_1055

@[reducible] noncomputable def ec60404_3596_1_1160 :
    Nat → Nat :=
  Nat.add ec60404_3596_1_979

@[reducible] noncomputable def ec60404_3596_1_1161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_828

@[reducible] noncomputable def ec60404_3596_1_1162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_932

@[reducible] noncomputable def ec60404_3596_1_1163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_927

@[reducible] noncomputable def ec60404_3596_1_1164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_823

@[reducible] noncomputable def ec60404_3596_1_1165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_1024

@[reducible] noncomputable def ec60404_3596_1_1166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_891

@[reducible] noncomputable def ec60404_3596_1_1167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_809

@[reducible] noncomputable def ec60404_3596_1_1168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_960

@[reducible] noncomputable def ec60404_3596_1_1169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_870

@[reducible] noncomputable def ec60404_3596_1_1171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_971

@[reducible] noncomputable def ec60404_3596_1_1172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_1001

@[reducible] noncomputable def ec60404_3596_1_1173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_983

@[reducible] noncomputable def ec60404_3596_1_1174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_1001

@[reducible] noncomputable def ec60404_3596_1_1175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_1062

@[reducible] noncomputable def ec60404_3596_1_1176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_971

@[reducible] noncomputable def ec60404_3596_1_1177 :
    Nat → Nat :=
  Nat.add ec60404_3596_1_869

@[reducible] noncomputable def ec60404_3596_1_1178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_875

@[reducible] noncomputable def ec60404_3596_1_1179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_809

@[reducible] noncomputable def ec60404_3596_1_1180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_1056

@[reducible] noncomputable def ec60404_3596_1_1181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_842

@[reducible] noncomputable def ec60404_3596_1_1182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_905

@[reducible] noncomputable def ec60404_3596_1_1183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_823

@[reducible] noncomputable def ec60404_3596_1_1184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_905

@[reducible] noncomputable def ec60404_3596_1_1185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_870

@[reducible] noncomputable def ec60404_3596_1_1186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_960

@[reducible] noncomputable def ec60404_3596_1_1187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51982248746170950078333138328376454551586600804534153380640))

@[reducible] noncomputable def ec60404_3596_1_1188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec60404_3596_1_1189 :
    Nat :=
  ec60404_3596_1_651 ec60404_3596_1_31

@[reducible] noncomputable def ec60404_3596_1_1191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1105

@[reducible] noncomputable def ec60404_3596_1_1193 :
    Nat :=
  Nat.mul (nat_lit 54263808) ec60404_3596_1_1041

@[reducible] noncomputable def ec60404_3596_1_1194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330803142676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330803142676) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488761328042330803142676))

@[reducible] noncomputable def ec60404_3596_1_1195 :
    Nat :=
  ec60404_3596_1_1165 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1196 :
    Nat :=
  ec60404_3596_1_703 ec60404_3596_1_141

@[reducible] noncomputable def ec60404_3596_1_1197 :
    Nat :=
  Nat.mul (nat_lit 809510949570110364319744) ec60404_3596_1_916

@[reducible] noncomputable def ec60404_3596_1_1198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_972

@[reducible] noncomputable def ec60404_3596_1_1200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232008) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232008))

@[reducible] noncomputable def ec60404_3596_1_1201 :
    Nat :=
  ec60404_3596_1_1174 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_1202 :
    Nat :=
  ec60404_3596_1_677 ec60404_3596_1_39

@[reducible] noncomputable def ec60404_3596_1_1205 :
    Nat :=
  ec60404_3596_1_670 ec60404_3596_1_82

@[reducible] noncomputable def ec60404_3596_1_1206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1044

@[reducible] noncomputable def ec60404_3596_1_1209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860476) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488761328042330780860476))

@[reducible] noncomputable def ec60404_3596_1_1212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) ec60404_3596_1_815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_815) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178168200) ec60404_3596_1_815

@[reducible] noncomputable def ec60404_3596_1_1213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) ec60404_3596_1_828 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148) ec60404_3596_1_828

@[reducible] noncomputable def ec60404_3596_1_1214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1023

@[reducible] noncomputable def ec60404_3596_1_1219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2002268112526793530146820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2002268112526793530146820) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2002268112526793530146820) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2002268112526793530146820))

@[reducible] noncomputable def ec60404_3596_1_1223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232708))

@[reducible] noncomputable def ec60404_3596_1_1227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_820

@[reducible] noncomputable def ec60404_3596_1_1229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 576555600))

@[reducible] noncomputable def ec60404_3596_1_1235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291816) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7457906006505291816))

@[reducible] noncomputable def ec60404_3596_1_1237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512584547516602769630822412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512584547516602769630822412) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 512584547516602769630822412))

@[reducible] noncomputable def ec60404_3596_1_1239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14224938238052))

@[reducible] noncomputable def ec60404_3596_1_1241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_965

@[reducible] noncomputable def ec60404_3596_1_1243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20309953769525770136164783600))

@[reducible] noncomputable def ec60404_3596_1_1244 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_820 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_820) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_820

@[reducible] noncomputable def ec60404_3596_1_1249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608060) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892608060))

@[reducible] noncomputable def ec60404_3596_1_1255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15863723372244549113751058282884391592731901416072806400))

@[reducible] noncomputable def ec60404_3596_1_1258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316311906097726581956107476861505894380534252221491209838800))

@[reducible] noncomputable def ec60404_3596_1_1259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 77974166302399272236594884293198049403744178734314401294240))

@[reducible] noncomputable def ec60404_3596_1_1262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1760))

@[reducible] noncomputable def ec60404_3596_1_1266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_847

@[reducible] noncomputable def ec60404_3596_1_1267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_809 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_809

@[reducible] noncomputable def ec60404_3596_1_1268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec60404_3596_1_1273 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 126764939130240978693626678476900))

@[reducible] noncomputable def ec60404_3596_1_1275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_815

@[reducible] noncomputable def ec60404_3596_1_1278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_956

@[reducible] noncomputable def ec60404_3596_1_1281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 214995182527801544658973947955118240) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 214995182527801544658973947955118240))

@[reducible] noncomputable def ec60404_3596_1_1284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec60404_3596_1_1285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1135

@[reducible] noncomputable def ec60404_3596_1_1287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_838

@[reducible] noncomputable def ec60404_3596_1_1290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 217055432))

@[reducible] noncomputable def ec60404_3596_1_1294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178168200) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4352132950612665029178168200))

@[reducible] noncomputable def ec60404_3596_1_1301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2170618320))

@[reducible] noncomputable def ec60404_3596_1_1307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415656) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036408846243362624455698415656) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42999036408846243362624455698415656))

@[reducible] noncomputable def ec60404_3596_1_1310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476))

@[reducible] noncomputable def ec60404_3596_1_1311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499639762956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022555940499639762956) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131220643022555940499639762956))

@[reducible] noncomputable def ec60404_3596_1_1312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29136835838168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29136835838168) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29136835838168) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29136835838168))

@[reducible] noncomputable def ec60404_3596_1_1314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066778521620) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066778521620))

@[reducible] noncomputable def ec60404_3596_1_1316 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) ec60404_3596_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_956) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477172300) ec60404_3596_1_956

@[reducible] noncomputable def ec60404_3596_1_1318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637323173908) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637323173908) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2817984856428400406154103330637323173908) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2817984856428400406154103330637323173908))

@[reducible] noncomputable def ec60404_3596_1_1319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_901

@[reducible] noncomputable def ec60404_3596_1_1320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 501148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 501148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 501148) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 501148))

@[reducible] noncomputable def ec60404_3596_1_1326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec60404_3596_1_1328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 932238250924572772))

@[reducible] noncomputable def ec60404_3596_1_1332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_86 ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_1334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17199669034907231620972405168537612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17199669034907231620972405168537612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17199669034907231620972405168537612) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17199669034907231620972405168537612))

@[reducible] noncomputable def ec60404_3596_1_1342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954344400) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954344400))

@[reducible] noncomputable def ec60404_3596_1_1346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec60404_3596_1_1348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022627997543913488396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022627997543913488396) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131220643022627997543913488396))

@[reducible] noncomputable def ec60404_3596_1_1352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec60404_3596_1_1353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_40 ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_1357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec60404_3596_1_1363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2209392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2209392) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2209392))

@[reducible] noncomputable def ec60404_3596_1_1364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131225478725834399016334393356) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131225478725834399016334393356) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131225478725834399016334393356))

@[reducible] noncomputable def ec60404_3596_1_1368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec60404_3596_1_1376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 101527848947409576234552016730929308695058229989270880256))

@[reducible] noncomputable def ec60404_3596_1_1379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8453972567412253592813589606905629638676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8453972567412253592813589606905629638676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8453972567412253592813589606905629638676) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8453972567412253592813589606905629638676))

@[reducible] noncomputable def ec60404_3596_1_1380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637300891668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637300891668) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2817984856428400406154103330637300891668) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2817984856428400406154103330637300891668))

@[reducible] noncomputable def ec60404_3596_1_1382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_935

@[reducible] noncomputable def ec60404_3596_1_1383 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15833498624))

@[reducible] noncomputable def ec60404_3596_1_1384 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_3596_1_1389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) ec60404_3596_1_875 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760) ec60404_3596_1_875

@[reducible] noncomputable def ec60404_3596_1_1398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307674973655722361425165907355238400))

@[reducible] noncomputable def ec60404_3596_1_1403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 148))

@[reducible] noncomputable def ec60404_3596_1_1404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602280020335644798777969886500))

@[reducible] noncomputable def ec60404_3596_1_1405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_3596_1_76 ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_1414 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1105

@[reducible] noncomputable def ec60404_3596_1_1415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036408846243362624455698415676) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42999036408846243362624455698415676))

@[reducible] noncomputable def ec60404_3596_1_1416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec60404_3596_1_1421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_3596_1_1056 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_3596_1_1056

@[reducible] noncomputable def ec60404_3596_1_1426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30552186775620550660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30552186775620550660) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30552186775620550660) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30552186775620550660))

@[reducible] noncomputable def ec60404_3596_1_1439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1039

@[reducible] noncomputable def ec60404_3596_1_1440 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_858 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_858) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_858

@[reducible] noncomputable def ec60404_3596_1_1445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72057044273725452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72057044273725452) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72057044273725452) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72057044273725452))

@[reducible] noncomputable def ec60404_3596_1_1447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999036505560308931794789591023628) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42999036505560308931794789591023628))

@[reducible] noncomputable def ec60404_3596_1_1449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_3596_1_1013 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_3596_1_1013

@[reducible] noncomputable def ec60404_3596_1_1456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599676061130948447037914374995972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8599676061130948447037914374995972) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8599676061130948447037914374995972))

@[reducible] noncomputable def ec60404_3596_1_1461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49408627293097563416))

@[reducible] noncomputable def ec60404_3596_1_1467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312206430225559404996397629560) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1312206430225559404996397629560))

@[reducible] noncomputable def ec60404_3596_1_1470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) ec60404_3596_1_905 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312206430225559404996397629560) ec60404_3596_1_905

@[reducible] noncomputable def ec60404_3596_1_1471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) ec60404_3596_1_891 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 576555600) ec60404_3596_1_891

@[reducible] noncomputable def ec60404_3596_1_1472 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232108) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232108))

@[reducible] noncomputable def ec60404_3596_1_1474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860456) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 488761328042330780860456))

@[reducible] noncomputable def ec60404_3596_1_1475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477172300) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917477172300))

@[reducible] noncomputable def ec60404_3596_1_1476 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) ec60404_3596_1_1044 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1044) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) ec60404_3596_1_1044

@[reducible] noncomputable def ec60404_3596_1_1478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) ec60404_3596_1_823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608060) ec60404_3596_1_823

@[reducible] noncomputable def ec60404_3596_1_1480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec60404_3596_1_1485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_855

@[reducible] noncomputable def ec60404_3596_1_1487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1027

@[reducible] noncomputable def ec60404_3596_1_1490 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999038971768980945638303852527676) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42999038971768980945638303852527676))

@[reducible] noncomputable def ec60404_3596_1_1494 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42998380305631130582921957499600936) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42998380305631130582921957499600936))

@[reducible] noncomputable def ec60404_3596_1_1497 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37289530032526462980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37289530032526462980) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37289530032526462980))

@[reducible] noncomputable def ec60404_3596_1_1500 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7457906006505291836))

@[reducible] noncomputable def ec60404_3596_1_1507 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5132) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5132) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5132))

@[reducible] noncomputable def ec60404_3596_1_1511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999038971768980945638303852527656) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42999038971768980945638303852527656))

@[reducible] noncomputable def ec60404_3596_1_1515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954343800))

@[reducible] noncomputable def ec60404_3596_1_1521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1094

@[reducible] noncomputable def ec60404_3596_1_1523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) ec60404_3596_1_195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) ec60404_3596_1_195) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022555940499644219396) ec60404_3596_1_195 ec60404_3596_1_414

@[reducible] noncomputable def ec60404_3596_1_1525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256292273758301384815411416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256292273758301384815411416) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 256292273758301384815411416))

@[reducible] noncomputable def ec60404_3596_1_1527 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2732) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2732) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2732))

@[reducible] noncomputable def ec60404_3596_1_1530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_960 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_960

@[reducible] noncomputable def ec60404_3596_1_1541 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec60404_3596_1_1546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1287651728))

@[reducible] noncomputable def ec60404_3596_1_1552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_3596_1_117 ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_3596_1_1553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599992973776283173934490802454532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8599992973776283173934490802454532) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8599992973776283173934490802454532))

@[reducible] noncomputable def ec60404_3596_1_1555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3238043798280441568690276))

@[reducible] noncomputable def ec60404_3596_1_1556 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172))

@[reducible] noncomputable def ec60404_3596_1_1560 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602280020335644798777969878500))

@[reducible] noncomputable def ec60404_3596_1_1564 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128997384146305139050500329695215676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128997384146305139050500329695215676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128997384146305139050500329695215676) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128997384146305139050500329695215676))

@[reducible] noncomputable def ec60404_3596_1_1568 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec60404_3596_1_1571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_858

@[reducible] noncomputable def ec60404_3596_1_1575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348922348893540414811490497320307916800))

@[reducible] noncomputable def ec60404_3596_1_1576 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3238043798280441457279176))

@[reducible] noncomputable def ec60404_3596_1_1584 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2428))

@[reducible] noncomputable def ec60404_3596_1_1585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) (nat_lit 1) ec60404_3596_1_414 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26175143564203511849746605878487393353960858354183054480))

@[reducible] noncomputable def ec60404_3596_1_1620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1285

@[reducible] noncomputable def ec60404_3596_1_1625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1214

@[reducible] noncomputable def ec60404_3596_1_1630 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) ec60404_3596_1_1275 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_1275) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178168200) ec60404_3596_1_1275

@[reducible] noncomputable def ec60404_3596_1_1633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_1275

@[reducible] noncomputable def ec60404_3596_1_1635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1487

@[reducible] noncomputable def ec60404_3596_1_1637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) (nat_lit 1) ec60404_3596_1_699 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264))

@[reducible] noncomputable def ec60404_3596_1_1649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_1198

@[reducible] noncomputable def ec60404_3596_1_1659 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1227) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1227

@[reducible] noncomputable def ec60404_3596_1_1666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1191

@[reducible] noncomputable def ec60404_3596_1_1671 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_3596_1_485 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_485) :=
  ec60404_3596_1_1059 ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_1681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_1266

@[reducible] noncomputable def ec60404_3596_1_1687 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1191) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1191

@[reducible] noncomputable def ec60404_3596_1_1692 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_3596_1_76 ec60404_3596_1_699 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_1696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1227

@[reducible] noncomputable def ec60404_3596_1_1699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_1287

@[reducible] noncomputable def ec60404_3596_1_1720 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_1319

@[reducible] noncomputable def ec60404_3596_1_1754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1382

@[reducible] noncomputable def ec60404_3596_1_1758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1521

@[reducible] noncomputable def ec60404_3596_1_1764 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_1241

@[reducible] noncomputable def ec60404_3596_1_1769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1571

@[reducible] noncomputable def ec60404_3596_1_1774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1206

@[reducible] noncomputable def ec60404_3596_1_1791 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_1485

@[reducible] noncomputable def ec60404_3596_1_1812 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1571 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1571) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1571

@[reducible] noncomputable def ec60404_3596_1_1819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1439

@[reducible] noncomputable def ec60404_3596_1_1845 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1487 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1487) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1487

@[reducible] noncomputable def ec60404_3596_1_1850 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) ec60404_3596_1_1206 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1206) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) ec60404_3596_1_1206

@[reducible] noncomputable def ec60404_3596_1_1856 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) ec60404_3596_1_1278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917477172300) ec60404_3596_1_1278

@[reducible] noncomputable def ec60404_3596_1_1890 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1758

@[reducible] noncomputable def ec60404_3596_1_1892 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_317) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_317 ec60404_3596_1_699

@[reducible] noncomputable def ec60404_3596_1_1894 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_3596_1_132) :=
  fun (c : Real) ↦ ec60404_3596_1_333 (ec60404_3596_1_210 c) (ec60404_3596_1_420 c)

@[reducible] noncomputable def ec60404_3596_1_1909 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1754

@[reducible] noncomputable def ec60404_3596_1_1910 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) ec60404_3596_1_1774 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954343800) ec60404_3596_1_1774

@[reducible] noncomputable def ec60404_3596_1_1921 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1696 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1696) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1696

@[reducible] noncomputable def ec60404_3596_1_1928 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_1764

@[reducible] noncomputable def ec60404_3596_1_1930 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1635 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1635) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1635

@[reducible] noncomputable def ec60404_3596_1_1951 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1635

@[reducible] noncomputable def ec60404_3596_1_1965 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1620

@[reducible] noncomputable def ec60404_3596_1_1972 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1696

@[reducible] noncomputable def ec60404_3596_1_1977 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1625

@[reducible] noncomputable def ec60404_3596_1_1979 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1819 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1819) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1819

@[reducible] noncomputable def ec60404_3596_1_1982 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1819

@[reducible] noncomputable def ec60404_3596_1_1990 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) ec60404_3596_1_1633 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4352132950612665029178168200) ec60404_3596_1_1633

@[reducible] noncomputable def ec60404_3596_1_2010 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1666

@[reducible] noncomputable def ec60404_3596_1_2013 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1769) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1769

@[reducible] noncomputable def ec60404_3596_1_2017 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_1649

@[reducible] noncomputable def ec60404_3596_1_2037 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_1699

@[reducible] noncomputable def ec60404_3596_1_2038 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1769

@[reducible] noncomputable def ec60404_3596_1_2073 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2017

@[reducible] noncomputable def ec60404_3596_1_2074 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2010 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2010) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2010

@[reducible] noncomputable def ec60404_3596_1_2092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2037

@[reducible] noncomputable def ec60404_3596_1_2093 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2038

@[reducible] noncomputable def ec60404_3596_1_2101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1951

@[reducible] noncomputable def ec60404_3596_1_2108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1982 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1982) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1982

@[reducible] noncomputable def ec60404_3596_1_2111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1977

@[reducible] noncomputable def ec60404_3596_1_2112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1972

@[reducible] noncomputable def ec60404_3596_1_2132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1909

@[reducible] noncomputable def ec60404_3596_1_2133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1890

@[reducible] noncomputable def ec60404_3596_1_2145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_1928

@[reducible] noncomputable def ec60404_3596_1_2147 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1951 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1951) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1951

@[reducible] noncomputable def ec60404_3596_1_2162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2010

@[reducible] noncomputable def ec60404_3596_1_2163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1982

@[reducible] noncomputable def ec60404_3596_1_2174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec60404_3596_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec60404_3596_1_71 ec60404_3596_1_216 ec60404_3596_1_880

@[reducible] noncomputable def ec60404_3596_1_2176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_3596_1_179) :=
  ec60404_3596_1_226 ec60404_3596_1_211 ec60404_3596_1_1101

@[reducible] noncomputable def ec60404_3596_1_2184 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2101

@[reducible] noncomputable def ec60404_3596_1_2186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2092

@[reducible] noncomputable def ec60404_3596_1_2187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2111

@[reducible] noncomputable def ec60404_3596_1_2190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2162

@[reducible] noncomputable def ec60404_3596_1_2202 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2163) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2163

@[reducible] noncomputable def ec60404_3596_1_2205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2093

@[reducible] noncomputable def ec60404_3596_1_2209 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2112) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2112

@[reducible] noncomputable def ec60404_3596_1_2212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2093 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2093) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2093

@[reducible] noncomputable def ec60404_3596_1_2217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2073

@[reducible] noncomputable def ec60404_3596_1_2223 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2162) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2162

@[reducible] noncomputable def ec60404_3596_1_2224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2145

@[reducible] noncomputable def ec60404_3596_1_2225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2132

@[reducible] noncomputable def ec60404_3596_1_2230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2112

@[reducible] noncomputable def ec60404_3596_1_2237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2163

@[reducible] noncomputable def ec60404_3596_1_2238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2133

@[reducible] noncomputable def ec60404_3596_1_2243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2101

@[reducible] noncomputable def ec60404_3596_1_2245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_3596_1_117 ec60404_3596_1_1938 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_3596_1_2246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_191) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_191 ec60404_3596_1_414 ec60404_3596_1_816

@[reducible] noncomputable def ec60404_3596_1_2247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_3596_1_159) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_3596_1_159 ec60404_3596_1_205 ec60404_3596_1_1480

@[reducible] noncomputable def ec60404_3596_1_2250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_3596_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) ec60404_3596_1_27 ec60404_3596_1_205 ec60404_3596_1_1383

@[reducible] noncomputable def ec60404_3596_1_2251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_3596_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) ec60404_3596_1_115 ec60404_3596_1_218 ec60404_3596_1_1546

@[reducible] noncomputable def ec60404_3596_1_2254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_3596_1_117 ec60404_3596_1_2030 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_3596_1_2257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_3596_1_193) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) ec60404_3596_1_193 ec60404_3596_1_218 ec60404_3596_1_1584

@[reducible] noncomputable def ec60404_3596_1_2258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_3596_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec60404_3596_1_73 ec60404_3596_1_206 ec60404_3596_1_1357

@[reducible] noncomputable def ec60404_3596_1_2259 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2205) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2205

@[reducible] noncomputable def ec60404_3596_1_2265 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2237) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2237

@[reducible] noncomputable def ec60404_3596_1_2268 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1666 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1666) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1666 (ec60404_3596_1_431 c)

@[reducible] noncomputable def ec60404_3596_1_2269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2243

@[reducible] noncomputable def ec60404_3596_1_2274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2217

@[reducible] noncomputable def ec60404_3596_1_2281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2230

@[reducible] noncomputable def ec60404_3596_1_2283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2186

@[reducible] noncomputable def ec60404_3596_1_2286 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2243) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2243

@[reducible] noncomputable def ec60404_3596_1_2287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2224

@[reducible] noncomputable def ec60404_3596_1_2290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2238

@[reducible] noncomputable def ec60404_3596_1_2293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2190

@[reducible] noncomputable def ec60404_3596_1_2297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2237

@[reducible] noncomputable def ec60404_3596_1_2299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2187

@[reducible] noncomputable def ec60404_3596_1_2301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2205

@[reducible] noncomputable def ec60404_3596_1_2306 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2230 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2230) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2230

@[reducible] noncomputable def ec60404_3596_1_2310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2225

@[reducible] noncomputable def ec60404_3596_1_2318 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) ↦ ec60404_3596_1_512 (ec60404_3596_1_1894 c)

@[reducible] noncomputable def ec60404_3596_1_2323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2274

@[reducible] noncomputable def ec60404_3596_1_2327 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2038 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2038) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2038 (ec60404_3596_1_431 c)

@[reducible] noncomputable def ec60404_3596_1_2329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2269

@[reducible] noncomputable def ec60404_3596_1_2331 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1972 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1972) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1972 (ec60404_3596_1_431 c)

@[reducible] noncomputable def ec60404_3596_1_2342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2287

@[reducible] noncomputable def ec60404_3596_1_2347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2281

@[reducible] noncomputable def ec60404_3596_1_2349 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2301 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2301) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2301

@[reducible] noncomputable def ec60404_3596_1_2350 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2297 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2297) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2297

@[reducible] noncomputable def ec60404_3596_1_2363 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2293 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2293) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2293

@[reducible] noncomputable def ec60404_3596_1_2366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2301

@[reducible] noncomputable def ec60404_3596_1_2377 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2281) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2281

@[reducible] noncomputable def ec60404_3596_1_2379 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2269 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2269) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2269

@[reducible] noncomputable def ec60404_3596_1_2381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2293

@[reducible] noncomputable def ec60404_3596_1_2389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2283

@[reducible] noncomputable def ec60404_3596_1_2391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2297

@[reducible] noncomputable def ec60404_3596_1_2393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_3596_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_3596_1_67 ec60404_3596_1_699 ec60404_3596_1_1229

@[reducible] noncomputable def ec60404_3596_1_2394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_37 ec60404_3596_1_699 ec60404_3596_1_1585

@[reducible] noncomputable def ec60404_3596_1_2396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_3596_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_3596_1_114 ec60404_3596_1_699 ec60404_3596_1_1301

@[reducible] noncomputable def ec60404_3596_1_2397 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_106) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_106 ec60404_3596_1_699 ec60404_3596_1_1187

@[reducible] noncomputable def ec60404_3596_1_2399 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2190) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2190 (ec60404_3596_1_116 c)

@[reducible] noncomputable def ec60404_3596_1_2400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_3596_1_194) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_3596_1_194 ec60404_3596_1_699 ec60404_3596_1_1416

@[reducible] noncomputable def ec60404_3596_1_2401 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_46 ec60404_3596_1_699 ec60404_3596_1_1258

@[reducible] noncomputable def ec60404_3596_1_2402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  ec60404_3596_1_377 ec60404_3596_1_771 ec60404_3596_1_1552

@[reducible] noncomputable def ec60404_3596_1_2404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec60404_3596_1_90 ec60404_3596_1_699 ec60404_3596_1_1403

@[reducible] noncomputable def ec60404_3596_1_2405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_184) :=
  ec60404_3596_1_227 ec60404_3596_1_699 ec60404_3596_1_1310

@[reducible] noncomputable def ec60404_3596_1_2424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2391

@[reducible] noncomputable def ec60404_3596_1_2436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2323

@[reducible] noncomputable def ec60404_3596_1_2441 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2381 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2381) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2381

@[reducible] noncomputable def ec60404_3596_1_2445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2347

@[reducible] noncomputable def ec60404_3596_1_2448 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2329) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2329

@[reducible] noncomputable def ec60404_3596_1_2453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2329

@[reducible] noncomputable def ec60404_3596_1_2459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec60404_3596_1_276 ec60404_3596_1_2174

@[reducible] noncomputable def ec60404_3596_1_2466 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2391) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2391

@[reducible] noncomputable def ec60404_3596_1_2471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2342

@[reducible] noncomputable def ec60404_3596_1_2474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2381

@[reducible] noncomputable def ec60404_3596_1_2476 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2347) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2347

@[reducible] noncomputable def ec60404_3596_1_2477 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2366) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2366

@[reducible] noncomputable def ec60404_3596_1_2484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2366

@[reducible] noncomputable def ec60404_3596_1_2501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec60404_3596_1_2280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec60404_3596_1_2517 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2453) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2453

@[reducible] noncomputable def ec60404_3596_1_2529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2445

@[reducible] noncomputable def ec60404_3596_1_2532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2471

@[reducible] noncomputable def ec60404_3596_1_2533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2484

@[reducible] noncomputable def ec60404_3596_1_2538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2474

@[reducible] noncomputable def ec60404_3596_1_2541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2436

@[reducible] noncomputable def ec60404_3596_1_2544 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2445) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2445

@[reducible] noncomputable def ec60404_3596_1_2547 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2424 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2424) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2424

@[reducible] noncomputable def ec60404_3596_1_2552 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2484) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2484

@[reducible] noncomputable def ec60404_3596_1_2555 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2424

@[reducible] noncomputable def ec60404_3596_1_2560 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2453

@[reducible] noncomputable def ec60404_3596_1_2564 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2474) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2474

@[reducible] noncomputable def ec60404_3596_1_2577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_234) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_234 ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) ec60404_3596_1_365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_365) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760) ec60404_3596_1_365 ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2598 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_344 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_344) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_344 ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2603 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2538 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2538) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2538

@[reducible] noncomputable def ec60404_3596_1_2605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2541

@[reducible] noncomputable def ec60404_3596_1_2606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2560

@[reducible] noncomputable def ec60404_3596_1_2608 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2529 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2529) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2529

@[reducible] noncomputable def ec60404_3596_1_2609 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2560 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2560) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2560

@[reducible] noncomputable def ec60404_3596_1_2615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2533

@[reducible] noncomputable def ec60404_3596_1_2616 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2533 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2533) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2533

@[reducible] noncomputable def ec60404_3596_1_2629 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2555 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2555) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2555

@[reducible] noncomputable def ec60404_3596_1_2640 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2529

@[reducible] noncomputable def ec60404_3596_1_2650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2532

@[reducible] noncomputable def ec60404_3596_1_2651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_3596_1_231) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec60404_3596_1_231 ec60404_3596_1_206 ec60404_3596_1_2176

@[reducible] noncomputable def ec60404_3596_1_2652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2538

@[reducible] noncomputable def ec60404_3596_1_2654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2555

@[reducible] noncomputable def ec60404_3596_1_2663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_561 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_561) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_561 ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  ec60404_3596_1_377 ec60404_3596_1_1938 ec60404_3596_1_1552

@[reducible] noncomputable def ec60404_3596_1_2693 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2654) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2654

@[reducible] noncomputable def ec60404_3596_1_2694 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2615 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2615) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2615

@[reducible] noncomputable def ec60404_3596_1_2700 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec60404_3596_1_233) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec60404_3596_1_233 ec60404_3596_1_216 ec60404_3596_1_2258

@[reducible] noncomputable def ec60404_3596_1_2707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_3596_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) ec60404_3596_1_77 ec60404_3596_1_2030 ec60404_3596_1_1290

@[reducible] noncomputable def ec60404_3596_1_2709 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2640 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2640) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2640

@[reducible] noncomputable def ec60404_3596_1_2713 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2640

@[reducible] noncomputable def ec60404_3596_1_2715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2615

@[reducible] noncomputable def ec60404_3596_1_2716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2650

@[reducible] noncomputable def ec60404_3596_1_2718 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2606 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2606) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2606

@[reducible] noncomputable def ec60404_3596_1_2721 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_471 ec60404_3596_1_2402

@[reducible] noncomputable def ec60404_3596_1_2733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2654

@[reducible] noncomputable def ec60404_3596_1_2735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2606

@[reducible] noncomputable def ec60404_3596_1_2739 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_3596_1_256) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) ec60404_3596_1_256 ec60404_3596_1_211 ec60404_3596_1_2257

@[reducible] noncomputable def ec60404_3596_1_2743 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  ec60404_3596_1_377 ec60404_3596_1_2030 ec60404_3596_1_1552

@[reducible] noncomputable def ec60404_3596_1_2744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_247) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_247 ec60404_3596_1_211 ec60404_3596_1_2246

@[reducible] noncomputable def ec60404_3596_1_2749 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_3596_1_277) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_3596_1_277 ec60404_3596_1_211 ec60404_3596_1_2247

@[reducible] noncomputable def ec60404_3596_1_2750 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2652

@[reducible] noncomputable def ec60404_3596_1_2760 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1027 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1027) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1027 ec60404_3596_1_2280

@[reducible] noncomputable def ec60404_3596_1_2761 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) ec60404_3596_1_625 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_625) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312206430225559404996397629560) ec60404_3596_1_625 ec60404_3596_1_2382

@[reducible] noncomputable def ec60404_3596_1_2764 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_591 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_591) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_591 ec60404_3596_1_2382

@[reducible] noncomputable def ec60404_3596_1_2782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2716

@[reducible] noncomputable def ec60404_3596_1_2783 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2735 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2735) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2735

@[reducible] noncomputable def ec60404_3596_1_2786 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2733 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2733) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2733

@[reducible] noncomputable def ec60404_3596_1_2789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2715

@[reducible] noncomputable def ec60404_3596_1_2795 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2750 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2750

@[reducible] noncomputable def ec60404_3596_1_2796 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2733

@[reducible] noncomputable def ec60404_3596_1_2798 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2713

@[reducible] noncomputable def ec60404_3596_1_2802 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2713 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2713) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2713

@[reducible] noncomputable def ec60404_3596_1_2804 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2715 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2715) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2715

@[reducible] noncomputable def ec60404_3596_1_2814 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2735

@[reducible] noncomputable def ec60404_3596_1_2849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2798

@[reducible] noncomputable def ec60404_3596_1_2850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec60404_3596_1_183) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec60404_3596_1_183 ec60404_3596_1_216 ec60404_3596_1_2501

@[reducible] noncomputable def ec60404_3596_1_2854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2782

@[reducible] noncomputable def ec60404_3596_1_2859 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_3596_1_117 ec60404_3596_1_2670 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_3596_1_2865 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_3596_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_3596_1_36 ec60404_3596_1_2219 ec60404_3596_1_1568

@[reducible] noncomputable def ec60404_3596_1_2866 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2652 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2652) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2652 ec60404_3596_1_211

@[reducible] noncomputable def ec60404_3596_1_2875 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2796 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2796

@[reducible] noncomputable def ec60404_3596_1_2880 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2789 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2789) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2789

@[reducible] noncomputable def ec60404_3596_1_2881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2814

@[reducible] noncomputable def ec60404_3596_1_2882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2789

@[reducible] noncomputable def ec60404_3596_1_2891 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2814) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2814

@[reducible] noncomputable def ec60404_3596_1_2902 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2798 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2798) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2798

@[reducible] noncomputable def ec60404_3596_1_2913 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  ec60404_3596_1_332 ec60404_3596_1_2219 ec60404_3596_1_1405

@[reducible] noncomputable def ec60404_3596_1_2925 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4352132950612665029178168200) ec60404_3596_1_7 ec60404_3596_1_2280 ec60404_3596_1_1294

@[reducible] noncomputable def ec60404_3596_1_2926 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_94) :=
  ec60404_3596_1_236 ec60404_3596_1_2280 ec60404_3596_1_1515

@[reducible] noncomputable def ec60404_3596_1_2928 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_126) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_126 ec60404_3596_1_2280 ec60404_3596_1_1404

@[reducible] noncomputable def ec60404_3596_1_2937 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2881 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2881) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2881

@[reducible] noncomputable def ec60404_3596_1_2939 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_85 ec60404_3596_1_2280 ec60404_3596_1_1560

@[reducible] noncomputable def ec60404_3596_1_2941 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2882

@[reducible] noncomputable def ec60404_3596_1_2946 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_3596_1_70) :=
  ec60404_3596_1_284 ec60404_3596_1_2280 ec60404_3596_1_1188

@[reducible] noncomputable def ec60404_3596_1_2948 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_192) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_192 ec60404_3596_1_2280 ec60404_3596_1_1243

@[reducible] noncomputable def ec60404_3596_1_2951 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_3596_1_119) :=
  ec60404_3596_1_263 ec60404_3596_1_2280 ec60404_3596_1_1541

@[reducible] noncomputable def ec60404_3596_1_2954 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2882 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2882) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2882

@[reducible] noncomputable def ec60404_3596_1_2955 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_69 ec60404_3596_1_2275 ec60404_3596_1_1376

@[reducible] noncomputable def ec60404_3596_1_2961 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2849 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2849) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2849

@[reducible] noncomputable def ec60404_3596_1_2966 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2881

@[reducible] noncomputable def ec60404_3596_1_2970 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477172300) ec60404_3596_1_34 ec60404_3596_1_2280 ec60404_3596_1_1475

@[reducible] noncomputable def ec60404_3596_1_2972 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_3596_1_98) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec60404_3596_1_98 ec60404_3596_1_2280 ec60404_3596_1_1346

@[reducible] noncomputable def ec60404_3596_1_2974 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_3596_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec60404_3596_1_93 ec60404_3596_1_2280 ec60404_3596_1_1326

@[reducible] noncomputable def ec60404_3596_1_2975 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2849

@[reducible] noncomputable def ec60404_3596_1_2978 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_3596_1_150) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec60404_3596_1_150 ec60404_3596_1_2280 ec60404_3596_1_1368

@[reducible] noncomputable def ec60404_3596_1_2995 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_471 ec60404_3596_1_2743

@[reducible] noncomputable def ec60404_3596_1_3002 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_471 ec60404_3596_1_2687

@[reducible] noncomputable def ec60404_3596_1_3004 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec60404_3596_1_513 ec60404_3596_1_2651

@[reducible] noncomputable def ec60404_3596_1_3007 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2975

@[reducible] noncomputable def ec60404_3596_1_3011 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2966

@[reducible] noncomputable def ec60404_3596_1_3014 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2975 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2975) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2975

@[reducible] noncomputable def ec60404_3596_1_3020 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2941 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2941) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2941

@[reducible] noncomputable def ec60404_3596_1_3025 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  ec60404_3596_1_332 ec60404_3596_1_2280 ec60404_3596_1_1692

@[reducible] noncomputable def ec60404_3596_1_3037 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2966 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2966) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2966

@[reducible] noncomputable def ec60404_3596_1_3046 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_33) :=
  ec60404_3596_1_387 ec60404_3596_1_2280 ec60404_3596_1_1637

@[reducible] noncomputable def ec60404_3596_1_3049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2941

@[reducible] noncomputable def ec60404_3596_1_3068 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_186) :=
  ec60404_3596_1_321 ec60404_3596_1_2398 ec60404_3596_1_1352

@[reducible] noncomputable def ec60404_3596_1_3069 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2428) ec60404_3596_1_538 ec60404_3596_1_2739

@[reducible] noncomputable def ec60404_3596_1_3079 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec60404_3596_1_631 ec60404_3596_1_2700

@[reducible] noncomputable def ec60404_3596_1_3088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3007

@[reducible] noncomputable def ec60404_3596_1_3102 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3049 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3049) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3049

@[reducible] noncomputable def ec60404_3596_1_3103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3011 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3011) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3011

@[reducible] noncomputable def ec60404_3596_1_3111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3049

@[reducible] noncomputable def ec60404_3596_1_3114 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3007 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3007) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3007

@[reducible] noncomputable def ec60404_3596_1_3119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3011

@[reducible] noncomputable def ec60404_3596_1_3128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec60404_3596_1_386 ec60404_3596_1_2850

@[reducible] noncomputable def ec60404_3596_1_3133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_462 ec60404_3596_1_2913

@[reducible] noncomputable def ec60404_3596_1_3151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_3596_1_271) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) ec60404_3596_1_271 ec60404_3596_1_2030 ec60404_3596_1_2251

@[reducible] noncomputable def ec60404_3596_1_3171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3088 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3088

@[reducible] noncomputable def ec60404_3596_1_3178 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3119

@[reducible] noncomputable def ec60404_3596_1_3179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3119

@[reducible] noncomputable def ec60404_3596_1_3191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3111

@[reducible] noncomputable def ec60404_3596_1_3193 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3111

@[reducible] noncomputable def ec60404_3596_1_3196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_3596_1_320 ec60404_3596_1_2972

@[reducible] noncomputable def ec60404_3596_1_3201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_3596_1_385 ec60404_3596_1_2978

@[reducible] noncomputable def ec60404_3596_1_3203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec60404_3596_1_536) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec60404_3596_1_536 ec60404_3596_1_206 ec60404_3596_1_2749

@[reducible] noncomputable def ec60404_3596_1_3205 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (c : Real) ↦ ec60404_3596_1_117 (ec60404_3596_1_3010 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_3596_1_3207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_567 ec60404_3596_1_2951

@[reducible] noncomputable def ec60404_3596_1_3222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3179

@[reducible] noncomputable def ec60404_3596_1_3245 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3179) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3179

@[reducible] noncomputable def ec60404_3596_1_3254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3191

@[reducible] noncomputable def ec60404_3596_1_3262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  ec60404_3596_1_377 ec60404_3596_1_2670 ec60404_3596_1_1552

@[reducible] noncomputable def ec60404_3596_1_3265 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3222) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3222

@[reducible] noncomputable def ec60404_3596_1_3279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3222

@[reducible] noncomputable def ec60404_3596_1_3317 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_565 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_565) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_565 (ec60404_3596_1_3010 c)

@[reducible] noncomputable def ec60404_3596_1_3320 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_476) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_476 (ec60404_3596_1_3010 c)

@[reducible] noncomputable def ec60404_3596_1_3321 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_489 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_489) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_489 (ec60404_3596_1_3010 c)

@[reducible] noncomputable def ec60404_3596_1_3322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_3596_1_322) :=
  ec60404_3596_1_534 ec60404_3596_1_211 ec60404_3596_1_2946

@[reducible] noncomputable def ec60404_3596_1_3323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec60404_3596_1_373) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec60404_3596_1_373 ec60404_3596_1_216 ec60404_3596_1_2974

@[reducible] noncomputable def ec60404_3596_1_3348 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3279 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3279) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3279

@[reducible] noncomputable def ec60404_3596_1_3351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3279

@[reducible] noncomputable def ec60404_3596_1_3376 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3351 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3351) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3351

@[reducible] noncomputable def ec60404_3596_1_3384 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1287651728) ec60404_3596_1_587 ec60404_3596_1_3151

@[reducible] noncomputable def ec60404_3596_1_3388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3351

@[reducible] noncomputable def ec60404_3596_1_3394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  ec60404_3596_1_332 ec60404_3596_1_2870 ec60404_3596_1_1405

@[reducible] noncomputable def ec60404_3596_1_3416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_3596_1_325) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 576555600) ec60404_3596_1_325 ec60404_3596_1_2280 ec60404_3596_1_2393

@[reducible] noncomputable def ec60404_3596_1_3420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_186) :=
  ec60404_3596_1_321 ec60404_3596_1_2919 ec60404_3596_1_1352

@[reducible] noncomputable def ec60404_3596_1_3424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  ec60404_3596_1_332 ec60404_3596_1_2919 ec60404_3596_1_1405

@[reducible] noncomputable def ec60404_3596_1_3426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_314) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148) ec60404_3596_1_314 ec60404_3596_1_2280 ec60404_3596_1_2404

@[reducible] noncomputable def ec60404_3596_1_3427 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_3596_1_297) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_3596_1_297 ec60404_3596_1_2280 ec60404_3596_1_2400

@[reducible] noncomputable def ec60404_3596_1_3428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_349) :=
  ec60404_3596_1_469 ec60404_3596_1_2280 ec60404_3596_1_2405

@[reducible] noncomputable def ec60404_3596_1_3429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_3596_1_336) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_3596_1_336 ec60404_3596_1_2280 ec60404_3596_1_2396

@[reducible] noncomputable def ec60404_3596_1_3435 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_471 ec60404_3596_1_3262

@[reducible] noncomputable def ec60404_3596_1_3441 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3388 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3388) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3388

@[reducible] noncomputable def ec60404_3596_1_3443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3388

@[reducible] noncomputable def ec60404_3596_1_3478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_3596_1_119) :=
  ec60404_3596_1_263 ec60404_3596_1_2988 ec60404_3596_1_1541

@[reducible] noncomputable def ec60404_3596_1_3490 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  fun (c : Real) ↦ ec60404_3596_1_377 (ec60404_3596_1_3010 c) ec60404_3596_1_1552

@[reducible] noncomputable def ec60404_3596_1_3495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec60404_3596_1_983 ec60404_3596_1_3203

@[reducible] noncomputable def ec60404_3596_1_3497 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3443) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3443

@[reducible] noncomputable def ec60404_3596_1_3506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3443

@[reducible] noncomputable def ec60404_3596_1_3554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec60404_3596_1_501 ec60404_3596_1_3323

@[reducible] noncomputable def ec60404_3596_1_3564 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3506 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3506) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3506

@[reducible] noncomputable def ec60404_3596_1_3568 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_967 ec60404_3596_1_3322

@[reducible] noncomputable def ec60404_3596_1_3576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3506

@[reducible] noncomputable def ec60404_3596_1_3596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_462 ec60404_3596_1_3394

@[reducible] noncomputable def ec60404_3596_1_3605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_462 ec60404_3596_1_3424

@[reducible] noncomputable def ec60404_3596_1_3618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3576

@[reducible] noncomputable def ec60404_3596_1_3626 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_605) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_605 ec60404_3596_1_2219 ec60404_3596_1_2744

@[reducible] noncomputable def ec60404_3596_1_3641 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3576) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3576

@[reducible] noncomputable def ec60404_3596_1_3647 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  ec60404_3596_1_103 ec60404_3596_1_3521 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec60404_3596_1_3649 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  ec60404_3596_1_18 ec60404_3596_1_3521 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec60404_3596_1_3652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_567 ec60404_3596_1_3478

@[reducible] noncomputable def ec60404_3596_1_3673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3618

@[reducible] noncomputable def ec60404_3596_1_3686 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3618 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3618) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3618

@[reducible] noncomputable def ec60404_3596_1_3690 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) ↦ ec60404_3596_1_471 (ec60404_3596_1_3490 c)

@[reducible] noncomputable def ec60404_3596_1_3702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3673

@[reducible] noncomputable def ec60404_3596_1_3720 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3673 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3673) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3673

@[reducible] noncomputable def ec60404_3596_1_3741 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3702

@[reducible] noncomputable def ec60404_3596_1_3756 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3702 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3702) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3702

@[reducible] noncomputable def ec60404_3596_1_3788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3741

@[reducible] noncomputable def ec60404_3596_1_3820 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3788 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3788) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3788

@[reducible] noncomputable def ec60404_3596_1_3837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3788

@[reducible] noncomputable def ec60404_3596_1_3846 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2732) ec60404_3596_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2732) ec60404_3596_1_31 ec60404_3596_1_3521 ec60404_3596_1_1527

@[reducible] noncomputable def ec60404_3596_1_3849 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3837) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3837

@[reducible] noncomputable def ec60404_3596_1_3850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5132) ec60404_3596_1_141) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5132) ec60404_3596_1_141 ec60404_3596_1_3521 ec60404_3596_1_1507

@[reducible] noncomputable def ec60404_3596_1_3854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3837

@[reducible] noncomputable def ec60404_3596_1_3875 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_3596_1_323) :=
  ec60404_3596_1_550 ec60404_3596_1_2670 ec60404_3596_1_2865

@[reducible] noncomputable def ec60404_3596_1_3889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3854

@[reducible] noncomputable def ec60404_3596_1_3897 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3854 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3854) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3854

@[reducible] noncomputable def ec60404_3596_1_3932 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3889

@[reducible] noncomputable def ec60404_3596_1_3941 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3932

@[reducible] noncomputable def ec60404_3596_1_3964 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3932 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3932) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3932

@[reducible] noncomputable def ec60404_3596_1_3985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3941

@[reducible] noncomputable def ec60404_3596_1_4002 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3889 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3889) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3889 ec60404_3596_1_451

@[reducible] noncomputable def ec60404_3596_1_4014 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3985

@[reducible] noncomputable def ec60404_3596_1_4016 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_3596_1_824 ec60404_3596_1_3875

@[reducible] noncomputable def ec60404_3596_1_4017 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_3596_1_323) :=
  fun (c : Real) ↦ ec60404_3596_1_550 (ec60404_3596_1_3010 c) ec60404_3596_1_2865

@[reducible] noncomputable def ec60404_3596_1_4024 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3985 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3985) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3985

@[reducible] noncomputable def ec60404_3596_1_4044 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4014 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4014) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4014

@[reducible] noncomputable def ec60404_3596_1_4047 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4014

@[reducible] noncomputable def ec60404_3596_1_4048 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_220) :=
  ec60404_3596_1_642 ec60404_3596_1_2398 ec60404_3596_1_3420

@[reducible] noncomputable def ec60404_3596_1_4054 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec60404_3596_1_220) :=
  ec60404_3596_1_642 ec60404_3596_1_2919 ec60404_3596_1_3068

@[reducible] noncomputable def ec60404_3596_1_4067 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_646) :=
  ec60404_3596_1_892 ec60404_3596_1_2382 ec60404_3596_1_3426

@[reducible] noncomputable def ec60404_3596_1_4071 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  ec60404_3596_1_603 ec60404_3596_1_2988 ec60404_3596_1_3025

@[reducible] noncomputable def ec60404_3596_1_4082 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4047

@[reducible] noncomputable def ec60404_3596_1_4091 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4047 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4047) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4047

@[reducible] noncomputable def ec60404_3596_1_4124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4082 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4082

@[reducible] noncomputable def ec60404_3596_1_4187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_965) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_965 ec60404_3596_1_2280 ec60404_3596_1_3626

@[reducible] noncomputable def ec60404_3596_1_4265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec60404_3596_1_4133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec60404_3596_1_4295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_3596_1_76 ec60404_3596_1_4164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_4308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22448) (nat_lit 1) ec60404_3596_1_4164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22448))

@[reducible] noncomputable def ec60404_3596_1_4371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_485) :=
  ec60404_3596_1_1059 ec60404_3596_1_2988 ec60404_3596_1_3428

@[reducible] noncomputable def ec60404_3596_1_4431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec60404_3596_1_179) :=
  ec60404_3596_1_226 ec60404_3596_1_2988 ec60404_3596_1_3649

@[reducible] noncomputable def ec60404_3596_1_4457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1039 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1039) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1039 ec60404_3596_1_4231

@[reducible] noncomputable def ec60404_3596_1_4470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22448) ec60404_3596_1_74 ec60404_3596_1_205 ec60404_3596_1_4308

@[reducible] noncomputable def ec60404_3596_1_4471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  ec60404_3596_1_332 ec60404_3596_1_205 ec60404_3596_1_4295

@[reducible] noncomputable def ec60404_3596_1_4504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 501148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 501148) ec60404_3596_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 501148) ec60404_3596_1_72 ec60404_3596_1_4164 ec60404_3596_1_1320

@[reducible] noncomputable def ec60404_3596_1_4506 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2209392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) ec60404_3596_1_200) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2209392) ec60404_3596_1_200 ec60404_3596_1_4164 ec60404_3596_1_1363

@[reducible] noncomputable def ec60404_3596_1_4680 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5132) ec60404_3596_1_327) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5132) ec60404_3596_1_327 ec60404_3596_1_2988 ec60404_3596_1_3850

@[reducible] noncomputable def ec60404_3596_1_4693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2209392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) ec60404_3596_1_235) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2209392) ec60404_3596_1_235 ec60404_3596_1_205 ec60404_3596_1_4506

@[reducible] noncomputable def ec60404_3596_1_4711 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3941 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3941) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3941 ec60404_3596_1_3063

@[reducible] noncomputable def ec60404_3596_1_4753 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1439 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1439) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1439 ec60404_3596_1_4567

@[reducible] noncomputable def ec60404_3596_1_4767 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec60404_3596_1_132) :=
  ec60404_3596_1_333 ec60404_3596_1_3602 ec60404_3596_1_3647

@[reducible] noncomputable def ec60404_3596_1_4811 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  ec60404_3596_1_377 ec60404_3596_1_4567 ec60404_3596_1_1552

@[reducible] noncomputable def ec60404_3596_1_4888 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_337) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22448) ec60404_3596_1_337 ec60404_3596_1_2280 ec60404_3596_1_4470

@[reducible] noncomputable def ec60404_3596_1_4933 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2732) ec60404_3596_1_267) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2732) ec60404_3596_1_267 ec60404_3596_1_3602 ec60404_3596_1_3846

@[reducible] noncomputable def ec60404_3596_1_4945 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15833498624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) ec60404_3596_1_366) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15833498624) ec60404_3596_1_366 ec60404_3596_1_4567 ec60404_3596_1_2250

@[reducible] noncomputable def ec60404_3596_1_5003 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_1241) :=
  fun (c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_1241 (ec60404_3596_1_3010 c) ec60404_3596_1_4187

@[reducible] noncomputable def ec60404_3596_1_5013 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_575) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22448) ec60404_3596_1_575 ec60404_3596_1_211 ec60404_3596_1_4888

@[reducible] noncomputable def ec60404_3596_1_5110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec60404_3596_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec60404_3596_1_44 ec60404_3596_1_3534 ec60404_3596_1_4265

@[reducible] noncomputable def ec60404_3596_1_5160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3741) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3741 ec60404_3596_1_4231

@[reducible] noncomputable def ec60404_3596_1_5164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_855) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22448) ec60404_3596_1_855 ec60404_3596_1_206 ec60404_3596_1_5013

@[reducible] noncomputable def ec60404_3596_1_5256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  ec60404_3596_1_603 ec60404_3596_1_3602 ec60404_3596_1_4471

@[reducible] noncomputable def ec60404_3596_1_5306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_1485) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22448) ec60404_3596_1_1485 ec60404_3596_1_216 ec60404_3596_1_5164

@[reducible] noncomputable def ec60404_3596_1_5338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2209392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2209392) ec60404_3596_1_609) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2209392) ec60404_3596_1_609 ec60404_3596_1_3602 ec60404_3596_1_4693

@[reducible] noncomputable def ec60404_3596_1_5653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) ec60404_3596_1_1791) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22448) ec60404_3596_1_1791 ec60404_3596_1_3602 ec60404_3596_1_5306

@[reducible] noncomputable def ec60404_3596_1_6605 :
    (Nat → Real) → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (V : Nat → Real) (z : Nat) ↦ ec60404_3596_1_117 (V z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_3596_1_6611 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1571 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1571) :=
  fun (z : Nat) ↦ ec60404_3596_1_1812 (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6612 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1227) :=
  fun (z : Nat) ↦ ec60404_3596_1_1659 (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6614 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1982 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1982) :=
  fun (z : Nat) ↦ ec60404_3596_1_2108 (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6615 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2101) :=
  fun (z : Nat) ↦ ec60404_3596_1_2184 (ec60404_3596_1_6575 z)

@[reducible] noncomputable def ec60404_3596_1_6667 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_3596_1_82) :=
  fun (z : Nat) ↦ ec60404_3596_1_370 (ec60404_3596_1_6575 z) ec60404_3596_1_1284

@[reducible] noncomputable def ec60404_3596_1_6671 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2881 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2881) :=
  fun (z : Nat) ↦ ec60404_3596_1_2937 (ec60404_3596_1_6636 z)

@[reducible] noncomputable def ec60404_3596_1_6680 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2560 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2560) :=
  fun (z : Nat) ↦ ec60404_3596_1_2609 (ec60404_3596_1_6639 z)

@[reducible] noncomputable def ec60404_3596_1_6700 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_63) :=
  fun (z : Nat) ↦ ec60404_3596_1_310 (ec60404_3596_1_6575 z) ec60404_3596_1_1268

@[reducible] noncomputable def ec60404_3596_1_6707 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3007 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3007) :=
  fun (z : Nat) ↦ ec60404_3596_1_3114 (ec60404_3596_1_6691 z)

@[reducible] noncomputable def ec60404_3596_1_6708 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1769) :=
  fun (z : Nat) ↦ ec60404_3596_1_2013 (ec60404_3596_1_6654 z)

@[reducible] noncomputable def ec60404_3596_1_6710 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2205) :=
  fun (z : Nat) ↦ ec60404_3596_1_2259 (ec60404_3596_1_6687 z)

@[reducible] noncomputable def ec60404_3596_1_6712 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3011 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3011) :=
  fun (z : Nat) ↦ ec60404_3596_1_3103 (ec60404_3596_1_6647 z)

@[reducible] noncomputable def ec60404_3596_1_6715 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3279 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3279) :=
  fun (z : Nat) ↦ ec60404_3596_1_3348 (ec60404_3596_1_6662 z)

@[reducible] noncomputable def ec60404_3596_1_6718 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3222) :=
  fun (z : Nat) ↦ ec60404_3596_1_3265 (ec60404_3596_1_6669 z)

@[reducible] noncomputable def ec60404_3596_1_6723 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2941 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2941) :=
  fun (z : Nat) ↦ ec60404_3596_1_3020 (ec60404_3596_1_6646 z)

@[reducible] noncomputable def ec60404_3596_1_6726 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1696 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1696) :=
  fun (z : Nat) ↦ ec60404_3596_1_1921 (ec60404_3596_1_6654 z)

@[reducible] noncomputable def ec60404_3596_1_6727 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2713 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2713) :=
  fun (z : Nat) ↦ ec60404_3596_1_2802 (ec60404_3596_1_6644 z)

@[reducible] noncomputable def ec60404_3596_1_6729 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2163) :=
  fun (z : Nat) ↦ ec60404_3596_1_2202 (ec60404_3596_1_6654 z)

@[reducible] noncomputable def ec60404_3596_1_6730 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2243) :=
  fun (z : Nat) ↦ ec60404_3596_1_2286 (ec60404_3596_1_6698 z)

@[reducible] noncomputable def ec60404_3596_1_6731 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2798 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2798) :=
  fun (z : Nat) ↦ ec60404_3596_1_2902 (ec60404_3596_1_6646 z)

@[reducible] noncomputable def ec60404_3596_1_6740 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3443) :=
  fun (z : Nat) ↦ ec60404_3596_1_3497 (ec60404_3596_1_6670 z)

@[reducible] noncomputable def ec60404_3596_1_6743 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2789 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2789) :=
  fun (z : Nat) ↦ ec60404_3596_1_2880 (ec60404_3596_1_6702 z)

@[reducible] noncomputable def ec60404_3596_1_6744 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2269 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2269) :=
  fun (z : Nat) ↦ ec60404_3596_1_2379 (ec60404_3596_1_6654 z)

@[reducible] noncomputable def ec60404_3596_1_6746 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1635 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1635) :=
  fun (z : Nat) ↦ ec60404_3596_1_1930 (ec60404_3596_1_6675 z)

@[reducible] noncomputable def ec60404_3596_1_6747 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4047 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4047) :=
  fun (z : Nat) ↦ ec60404_3596_1_4091 (ec60404_3596_1_6686 z)

@[reducible] noncomputable def ec60404_3596_1_6749 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_3596_1_3) :=
  fun (z : Nat) ↦ ec60404_3596_1_253 (ec60404_3596_1_6621 z) ec60404_3596_1_1200

@[reducible] noncomputable def ec60404_3596_1_6752 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_3596_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (z : Nat) ↦ ec60404_3596_1_603 (ec60404_3596_1_6686 z)

@[reducible] noncomputable def ec60404_3596_1_6758 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2230 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2230) :=
  fun (z : Nat) ↦ ec60404_3596_1_2306 (ec60404_3596_1_6687 z)

@[reducible] noncomputable def ec60404_3596_1_6760 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3111) :=
  fun (z : Nat) ↦ ec60404_3596_1_3193 (ec60404_3596_1_6691 z)

@[reducible] noncomputable def ec60404_3596_1_6768 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_3596_1_170) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) ec60404_3596_1_170 (ec60404_3596_1_6576 z) ec60404_3596_1_1576

@[reducible] noncomputable def ec60404_3596_1_6782 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_382) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_382 (ec60404_3596_1_6576 z) ec60404_3596_1_2394

@[reducible] noncomputable def ec60404_3596_1_6783 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_3596_1_131) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) ec60404_3596_1_131 (ec60404_3596_1_6575 z) ec60404_3596_1_1328

@[reducible] noncomputable def ec60404_3596_1_6785 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_294) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_294 (ec60404_3596_1_6575 z) ec60404_3596_1_2948

@[reducible] noncomputable def ec60404_3596_1_6787 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_149) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_149 (ec60404_3596_1_6576 z) ec60404_3596_1_1255

@[reducible] noncomputable def ec60404_3596_1_6788 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_303) :=
  fun (z : Nat) ↦ ec60404_3596_1_496 (ec60404_3596_1_6702 z) ec60404_3596_1_2970

@[reducible] noncomputable def ec60404_3596_1_6792 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131225478725834399016334393356) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_20) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131225478725834399016334393356) ec60404_3596_1_20 (ec60404_3596_1_6575 z) ec60404_3596_1_1364

@[reducible] noncomputable def ec60404_3596_1_6793 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_354) :=
  fun (z : Nat) ↦ ec60404_3596_1_647 (ec60404_3596_1_6646 z) ec60404_3596_1_2925

@[reducible] noncomputable def ec60404_3596_1_6795 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_63) :=
  fun (z : Nat) ↦ ec60404_3596_1_310 (ec60404_3596_1_6654 z) ec60404_3596_1_1268

@[reducible] noncomputable def ec60404_3596_1_6798 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) ec60404_3596_1_51) :=
  fun (z : Nat) ↦ ec60404_3596_1_335 (ec60404_3596_1_6646 z) ec60404_3596_1_1314

@[reducible] noncomputable def ec60404_3596_1_6801 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_274) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_274 (ec60404_3596_1_6576 z) ec60404_3596_1_2397

@[reducible] noncomputable def ec60404_3596_1_6803 :
    (Nat → Real) → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3351 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3351) :=
  fun (V : Nat → Real) (z : Nat) ↦ ec60404_3596_1_3376 (ec60404_3596_1_6759 V z)

@[reducible] noncomputable def ec60404_3596_1_6805 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_3596_1_32) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) ec60404_3596_1_32 (ec60404_3596_1_6576 z) ec60404_3596_1_1555

@[reducible] noncomputable def ec60404_3596_1_6806 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30552186775620550660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30552186775620550660) ec60404_3596_1_83) :=
  fun (z : Nat) ↦ ec60404_3596_1_275 (ec60404_3596_1_6686 z) ec60404_3596_1_1426

@[reducible] noncomputable def ec60404_3596_1_6807 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_3596_1_119) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_263 (ec60404_3596_1_6668 c z) ec60404_3596_1_1541

@[reducible] noncomputable def ec60404_3596_1_6808 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_187) :=
  fun (z : Nat) ↦ ec60404_3596_1_269 (ec60404_3596_1_6666 z) ec60404_3596_1_1249

@[reducible] noncomputable def ec60404_3596_1_6816 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec60404_3596_1_123) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec60404_3596_1_123 (ec60404_3596_1_6575 z) ec60404_3596_1_1556

@[reducible] noncomputable def ec60404_3596_1_6818 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_254) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_645 (ec60404_3596_1_6660 c z) ec60404_3596_1_2928

@[reducible] noncomputable def ec60404_3596_1_6820 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29136835838168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29136835838168) ec60404_3596_1_6) :=
  fun (z : Nat) ↦ ec60404_3596_1_246 (ec60404_3596_1_6686 z) ec60404_3596_1_1312

@[reducible] noncomputable def ec60404_3596_1_6824 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_376) :=
  fun (z : Nat) ↦ ec60404_3596_1_592 (ec60404_3596_1_6702 z) ec60404_3596_1_2926

@[reducible] noncomputable def ec60404_3596_1_6834 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2112) :=
  fun (z : Nat) ↦ ec60404_3596_1_2209 (ec60404_3596_1_6813 z)

@[reducible] noncomputable def ec60404_3596_1_6840 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3932 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3932) :=
  fun (z : Nat) ↦ ec60404_3596_1_3964 (ec60404_3596_1_6822 z)

@[reducible] noncomputable def ec60404_3596_1_6841 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2093 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2093) :=
  fun (z : Nat) ↦ ec60404_3596_1_2212 (ec60404_3596_1_6813 z)

@[reducible] noncomputable def ec60404_3596_1_6844 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_3596_1_3) :=
  fun (z : Nat) ↦ ec60404_3596_1_253 (ec60404_3596_1_6719 z) ec60404_3596_1_1200

@[reducible] noncomputable def ec60404_3596_1_6846 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) ec60404_3596_1_28) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232108) ec60404_3596_1_28 (ec60404_3596_1_6621 z) ec60404_3596_1_1472

@[reducible] noncomputable def ec60404_3596_1_6847 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_858 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_858) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_1440 (ec60404_3596_1_6804 c z)

@[reducible] noncomputable def ec60404_3596_1_6850 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_151 (ec60404_3596_1_6668 c z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_3596_1_6852 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_3596_1_190) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) ec60404_3596_1_190 (ec60404_3596_1_6632 z) ec60404_3596_1_1223

@[reducible] noncomputable def ec60404_3596_1_6853 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_3596_1_125 (ec60404_3596_1_6686 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216))

@[reducible] noncomputable def ec60404_3596_1_6857 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_1764) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_1764 (ec60404_3596_1_6575 z) (ec60404_3596_1_5003 c)

@[reducible] noncomputable def ec60404_3596_1_6862 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3854 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3854) :=
  fun (z : Nat) ↦ ec60404_3596_1_3897 (ec60404_3596_1_6774 z)

@[reducible] noncomputable def ec60404_3596_1_6865 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_820 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_820) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_1244 (ec60404_3596_1_6804 c z)

@[reducible] noncomputable def ec60404_3596_1_6874 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_3596_1_104) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) ec60404_3596_1_104 (ec60404_3596_1_6654 z) ec60404_3596_1_1239

@[reducible] noncomputable def ec60404_3596_1_6875 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_3596_1_66) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) ec60404_3596_1_66 (ec60404_3596_1_6691 z) ec60404_3596_1_1500

@[reducible] noncomputable def ec60404_3596_1_6877 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72057044273725452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72057044273725452) ec60404_3596_1_47) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72057044273725452) ec60404_3596_1_47 (ec60404_3596_1_6702 z) ec60404_3596_1_1445

@[reducible] noncomputable def ec60404_3596_1_6878 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256292273758301384815411416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) ec60404_3596_1_176) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256292273758301384815411416) ec60404_3596_1_176 (ec60404_3596_1_6686 z) ec60404_3596_1_1525

@[reducible] noncomputable def ec60404_3596_1_6879 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_3596_1_39) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) ec60404_3596_1_39 (ec60404_3596_1_6686 z) ec60404_3596_1_1461

@[reducible] noncomputable def ec60404_3596_1_6884 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_3596_1_526) :=
  fun (z : Nat) ↦ ec60404_3596_1_959 (ec60404_3596_1_6813 z) ec60404_3596_1_3427

@[reducible] noncomputable def ec60404_3596_1_6889 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 576555600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) ec60404_3596_1_634) :=
  fun (z : Nat) ↦ ec60404_3596_1_1007 (ec60404_3596_1_6813 z) ec60404_3596_1_3416

@[reducible] noncomputable def ec60404_3596_1_6891 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_286) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_286 (ec60404_3596_1_6660 c z) ec60404_3596_1_2939

@[reducible] noncomputable def ec60404_3596_1_6894 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_476) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_3320 c (ec60404_3596_1_6818 c z)

@[reducible] noncomputable def ec60404_3596_1_6899 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37289530032526462980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) ec60404_3596_1_135) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37289530032526462980) ec60404_3596_1_135 (ec60404_3596_1_6691 z) ec60404_3596_1_1497

@[reducible] noncomputable def ec60404_3596_1_6902 :
    (Nat → Real) → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3576) :=
  fun (V : Nat → Real) (z : Nat) ↦ ec60404_3596_1_3641 (ec60404_3596_1_6833 V z)

@[reducible] noncomputable def ec60404_3596_1_6904 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_97) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_97 (ec60404_3596_1_6686 z) ec60404_3596_1_1259

@[reducible] noncomputable def ec60404_3596_1_6907 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) ec60404_3596_1_646) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_892 (ec60404_3596_1_6804 c z) ec60404_3596_1_3426

@[reducible] noncomputable def ec60404_3596_1_6918 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_3596_1_70) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_284 (ec60404_3596_1_6856 c z) ec60404_3596_1_1188

@[reducible] noncomputable def ec60404_3596_1_6923 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec60404_3596_1_6646 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec60404_3596_1_6927 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_184) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_227 (ec60404_3596_1_6856 c z) ec60404_3596_1_1310

@[reducible] noncomputable def ec60404_3596_1_6932 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_287) :=
  fun (z : Nat) ↦ ec60404_3596_1_508 (ec60404_3596_1_6838 z) ec60404_3596_1_3046

@[reducible] noncomputable def ec60404_3596_1_6945 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_76 (ec60404_3596_1_6866 c z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_6949 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_606) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_606 ec60404_3596_1_2280 (ec60404_3596_1_6801 z)

@[reducible] noncomputable def ec60404_3596_1_6956 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_3596_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (z : Nat) ↦ ec60404_3596_1_603 (ec60404_3596_1_6934 z)

@[reducible] noncomputable def ec60404_3596_1_6959 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_3596_1_457) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_3596_1_457 (ec60404_3596_1_6813 z) ec60404_3596_1_3429

@[reducible] noncomputable def ec60404_3596_1_6970 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_3596_1_341) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) ec60404_3596_1_341 (ec60404_3596_1_6813 z) ec60404_3596_1_2707

@[reducible] noncomputable def ec60404_3596_1_6988 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_623) :=
  fun (z : Nat) ↦ ec60404_3596_1_1100 (ec60404_3596_1_6575 z) (ec60404_3596_1_6793 z)

@[reducible] noncomputable def ec60404_3596_1_6994 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29136835838168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29136835838168) ec60404_3596_1_268) :=
  fun (z : Nat) ↦ ec60404_3596_1_571 (ec60404_3596_1_6575 z) (ec60404_3596_1_6820 z)

@[reducible] noncomputable def ec60404_3596_1_6995 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_525) :=
  fun (z : Nat) ↦ ec60404_3596_1_899 (ec60404_3596_1_6575 z) (ec60404_3596_1_6788 z)

@[reducible] noncomputable def ec60404_3596_1_6997 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066778521620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) ec60404_3596_1_383) :=
  fun (z : Nat) ↦ ec60404_3596_1_481 (ec60404_3596_1_6575 z) (ec60404_3596_1_6798 z)

@[reducible] noncomputable def ec60404_3596_1_7000 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_244) :=
  fun (z : Nat) ↦ ec60404_3596_1_509 (ec60404_3596_1_6654 z) (ec60404_3596_1_6700 z)

@[reducible] noncomputable def ec60404_3596_1_7004 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_3596_1_280) :=
  fun (z : Nat) ↦ ec60404_3596_1_510 (ec60404_3596_1_6654 z) (ec60404_3596_1_6667 z)

@[reducible] noncomputable def ec60404_3596_1_7014 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_296) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_296 ec60404_3596_1_699 (ec60404_3596_1_6904 z)

@[reducible] noncomputable def ec60404_3596_1_7015 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  fun (z : Nat) ↦ ec60404_3596_1_377 (ec60404_3596_1_6960 z) ec60404_3596_1_2859

@[reducible] noncomputable def ec60404_3596_1_7035 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2445) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2544 (ec60404_3596_1_6999 c z)

@[reducible] noncomputable def ec60404_3596_1_7036 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2484) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2552 (ec60404_3596_1_6999 c z)

@[reducible] noncomputable def ec60404_3596_1_7038 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216) ec60404_3596_1_164) :=
  fun (z : Nat) ↦ ec60404_3596_1_257 (ec60404_3596_1_6575 z) (ec60404_3596_1_6853 z)

@[reducible] noncomputable def ec60404_3596_1_7042 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_3596_1_76 (ec60404_3596_1_6934 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_7049 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512584547516602769630822412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) ec60404_3596_1_99) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512584547516602769630822412) ec60404_3596_1_99 (ec60404_3596_1_6934 z) ec60404_3596_1_1237

@[reducible] noncomputable def ec60404_3596_1_7051 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_146) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_264 (ec60404_3596_1_6999 c z) ec60404_3596_1_1262

@[reducible] noncomputable def ec60404_3596_1_7053 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1105) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_1414 (ec60404_3596_1_6575 z) (ec60404_3596_1_6894 c z)

@[reducible] noncomputable def ec60404_3596_1_7056 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_3596_1_293) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) ec60404_3596_1_293 (ec60404_3596_1_6578 z) (ec60404_3596_1_6768 z)

@[reducible] noncomputable def ec60404_3596_1_7067 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_504) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_504 (ec60404_3596_1_3010 c) (ec60404_3596_1_6891 c z)

@[reducible] noncomputable def ec60404_3596_1_7075 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_527) :=
  fun (z : Nat) ↦ ec60404_3596_1_852 (ec60404_3596_1_6646 z) (ec60404_3596_1_6824 z)

@[reducible] noncomputable def ec60404_3596_1_7077 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_3596_1_302) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232008) ec60404_3596_1_302 (ec60404_3596_1_6632 z) (ec60404_3596_1_6749 z)

@[reducible] noncomputable def ec60404_3596_1_7089 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_3596_1_372) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) ec60404_3596_1_372 (ec60404_3596_1_6578 z) (ec60404_3596_1_6852 z)

@[reducible] noncomputable def ec60404_3596_1_7092 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_365) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2585 (ec60404_3596_1_7051 c z)

@[reducible] noncomputable def ec60404_3596_1_7098 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256292273758301384815411416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) ec60404_3596_1_331) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256292273758301384815411416) ec60404_3596_1_331 (ec60404_3596_1_6575 z) (ec60404_3596_1_6878 z)

@[reducible] noncomputable def ec60404_3596_1_7099 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec60404_3596_1_232) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec60404_3596_1_232 (ec60404_3596_1_6654 z) (ec60404_3596_1_6816 z)

@[reducible] noncomputable def ec60404_3596_1_7104 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_529) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_529 (ec60404_3596_1_6691 z) (ec60404_3596_1_6782 z)

@[reducible] noncomputable def ec60404_3596_1_7106 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_468) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_468 (ec60404_3596_1_6654 z) (ec60404_3596_1_6785 z)

@[reducible] noncomputable def ec60404_3596_1_7108 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec60404_3596_1_244) :=
  fun (z : Nat) ↦ ec60404_3596_1_509 (ec60404_3596_1_6813 z) (ec60404_3596_1_6795 z)

@[reducible] noncomputable def ec60404_3596_1_7110 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_3596_1_252) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) ec60404_3596_1_252 (ec60404_3596_1_6686 z) (ec60404_3596_1_6805 z)

@[reducible] noncomputable def ec60404_3596_1_7112 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72057044273725452) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72057044273725452) ec60404_3596_1_339) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72057044273725452) ec60404_3596_1_339 (ec60404_3596_1_6575 z) (ec60404_3596_1_6877 z)

@[reducible] noncomputable def ec60404_3596_1_7114 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_3596_1_225) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) ec60404_3596_1_225 (ec60404_3596_1_6575 z) (ec60404_3596_1_6879 z)

@[reducible] noncomputable def ec60404_3596_1_7116 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_3596_1_338) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) ec60404_3596_1_338 (ec60404_3596_1_6654 z) (ec60404_3596_1_6783 z)

@[reducible] noncomputable def ec60404_3596_1_7117 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_258) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_258 (ec60404_3596_1_6691 z) (ec60404_3596_1_6787 z)

@[reducible] noncomputable def ec60404_3596_1_7119 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37289530032526462980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37289530032526462980) ec60404_3596_1_316) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37289530032526462980) ec60404_3596_1_316 (ec60404_3596_1_6575 z) (ec60404_3596_1_6899 z)

@[reducible] noncomputable def ec60404_3596_1_7123 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_570) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_570 ec60404_3596_1_2280 (ec60404_3596_1_7014 z)

@[reducible] noncomputable def ec60404_3596_1_7135 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_3596_1_322) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_534 (ec60404_3596_1_6668 c z) (ec60404_3596_1_6918 c z)

@[reducible] noncomputable def ec60404_3596_1_7139 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_3596_1_173) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec60404_3596_1_173 (ec60404_3596_1_6575 z) (ec60404_3596_1_6923 z)

@[reducible] noncomputable def ec60404_3596_1_7141 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_1928) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_1928 (ec60404_3596_1_6654 z) (ec60404_3596_1_6857 c z)

@[reducible] noncomputable def ec60404_3596_1_7156 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_535) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_896 (ec60404_3596_1_7137 c z)

@[reducible] noncomputable def ec60404_3596_1_7167 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) ec60404_3596_1_292) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232108) ec60404_3596_1_292 (ec60404_3596_1_6719 z) (ec60404_3596_1_6846 z)

@[reducible] noncomputable def ec60404_3596_1_7174 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477172300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) ec60404_3596_1_956) :=
  fun (z : Nat) ↦ ec60404_3596_1_1316 (ec60404_3596_1_6654 z) (ec60404_3596_1_6995 z)

@[reducible] noncomputable def ec60404_3596_1_7178 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_309) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_309 (ec60404_3596_1_7094 c z) ec60404_3596_1_2401

@[reducible] noncomputable def ec60404_3596_1_7190 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1044) :=
  fun (z : Nat) ↦ ec60404_3596_1_1476 (ec60404_3596_1_6575 z) (ec60404_3596_1_7075 z)

@[reducible] noncomputable def ec60404_3596_1_7193 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_332 (ec60404_3596_1_6742 c z) (ec60404_3596_1_6945 c z)

@[reducible] noncomputable def ec60404_3596_1_7210 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_815) :=
  fun (z : Nat) ↦ ec60404_3596_1_1212 (ec60404_3596_1_6654 z) (ec60404_3596_1_6988 z)

@[reducible] noncomputable def ec60404_3596_1_7224 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_935) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_935 (ec60404_3596_1_6686 z) (ec60404_3596_1_6949 z)

@[reducible] noncomputable def ec60404_3596_1_7242 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_3596_1_362) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) ec60404_3596_1_362 (ec60404_3596_1_6813 z) (ec60404_3596_1_6874 z)

@[reducible] noncomputable def ec60404_3596_1_7252 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_838) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_838 ec60404_3596_1_2280 (ec60404_3596_1_7104 z)

@[reducible] noncomputable def ec60404_3596_1_7253 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_564) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_564 ec60404_3596_1_2280 (ec60404_3596_1_7117 z)

@[reducible] noncomputable def ec60404_3596_1_7255 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z : Nat) ↦ ec60404_3596_1_332 (ec60404_3596_1_6682 z) (ec60404_3596_1_7042 z)

@[reducible] noncomputable def ec60404_3596_1_7258 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_972) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_972 (ec60404_3596_1_6575 z) (ec60404_3596_1_7067 c z)

@[reducible] noncomputable def ec60404_3596_1_7261 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1191) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_1687 (ec60404_3596_1_6654 z) (ec60404_3596_1_7053 c z)

@[reducible] noncomputable def ec60404_3596_1_7264 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_356) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_465 (ec60404_3596_1_6999 c z) (ec60404_3596_1_6808 z)

@[reducible] noncomputable def ec60404_3596_1_7281 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_349) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_469 (ec60404_3596_1_6930 c z) (ec60404_3596_1_6927 c z)

@[reducible] noncomputable def ec60404_3596_1_7291 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_1666) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2268 c (ec60404_3596_1_7261 c z)

@[reducible] noncomputable def ec60404_3596_1_7296 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_478) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_478 ec60404_3596_1_2280 (ec60404_3596_1_7178 c z)

@[reducible] noncomputable def ec60404_3596_1_7302 :
    (Nat → Real) → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2453) :=
  fun (V : Nat → Real) (z : Nat) ↦ ec60404_3596_1_2517 (ec60404_3596_1_7275 V z)

@[reducible] noncomputable def ec60404_3596_1_7303 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512584547516602769630822412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) ec60404_3596_1_359) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512584547516602769630822412) ec60404_3596_1_359 (ec60404_3596_1_6682 z) (ec60404_3596_1_7049 z)

@[reducible] noncomputable def ec60404_3596_1_7304 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_3596_1_485) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_1671 (ec60404_3596_1_7281 c z)

@[reducible] noncomputable def ec60404_3596_1_7316 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_3596_1_377 (ec60404_3596_1_7276 a0 z) ec60404_3596_1_2245

@[reducible] noncomputable def ec60404_3596_1_7321 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760) ec60404_3596_1_598) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_1092 (ec60404_3596_1_6804 c z) (ec60404_3596_1_7092 c z)

@[reducible] noncomputable def ec60404_3596_1_7347 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  fun (z : Nat) ↦ ec60404_3596_1_377 (ec60404_3596_1_7297 z) ec60404_3596_1_2254

@[reducible] noncomputable def ec60404_3596_1_7371 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4352132950612665029178168200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) ec60404_3596_1_1275) :=
  fun (z : Nat) ↦ ec60404_3596_1_1630 (ec60404_3596_1_6691 z) (ec60404_3596_1_7210 z)

@[reducible] noncomputable def ec60404_3596_1_7374 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1206) :=
  fun (z : Nat) ↦ ec60404_3596_1_1850 (ec60404_3596_1_6654 z) (ec60404_3596_1_7190 z)

@[reducible] noncomputable def ec60404_3596_1_7380 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (z : Nat) ↦ ec60404_3596_1_6752 z (ec60404_3596_1_7255 z)

@[reducible] noncomputable def ec60404_3596_1_7388 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1382) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1382 (ec60404_3596_1_6575 z) (ec60404_3596_1_7224 z)

@[reducible] noncomputable def ec60404_3596_1_7392 :
    (Nat → Real) → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  fun (V : Nat → Real) (z : Nat) ↦ ec60404_3596_1_377 (ec60404_3596_1_7275 V z) (ec60404_3596_1_6605 V z)

@[reducible] noncomputable def ec60404_3596_1_7394 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2145) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2145 (ec60404_3596_1_6813 z) (ec60404_3596_1_7141 c z)

@[reducible] noncomputable def ec60404_3596_1_7414 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_1287) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_1287 (ec60404_3596_1_6686 z) (ec60404_3596_1_7252 z)

@[reducible] noncomputable def ec60404_3596_1_7424 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1094) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1094 (ec60404_3596_1_6686 z) (ec60404_3596_1_7253 z)

@[reducible] noncomputable def ec60404_3596_1_7426 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_1198) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_1198 (ec60404_3596_1_6654 z) (ec60404_3596_1_7258 c z)

@[reducible] noncomputable def ec60404_3596_1_7429 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1023) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1023 (ec60404_3596_1_6575 z) (ec60404_3596_1_7296 c z)

@[reducible] noncomputable def ec60404_3596_1_7446 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2010) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2074 (ec60404_3596_1_6823 c z) (ec60404_3596_1_7291 c z)

@[reducible] noncomputable def ec60404_3596_1_7447 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512584547516602769630822412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) ec60404_3596_1_616) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512584547516602769630822412) ec60404_3596_1_616 (ec60404_3596_1_6686 z) (ec60404_3596_1_7303 z)

@[reducible] noncomputable def ec60404_3596_1_7458 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_1649) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_1649 (ec60404_3596_1_431 c) (ec60404_3596_1_7426 c z)

@[reducible] noncomputable def ec60404_3596_1_7460 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_1699) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_1699 (ec60404_3596_1_6575 z) (ec60404_3596_1_7414 z)

@[reducible] noncomputable def ec60404_3596_1_7464 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1521) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1521 (ec60404_3596_1_6575 z) (ec60404_3596_1_7424 z)

@[reducible] noncomputable def ec60404_3596_1_7465 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1754) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1754 (ec60404_3596_1_6654 z) (ec60404_3596_1_7388 z)

@[reducible] noncomputable def ec60404_3596_1_7477 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_3596_1_88) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_377 (ec60404_3596_1_7451 c z) (ec60404_3596_1_3205 c)

@[reducible] noncomputable def ec60404_3596_1_7487 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1214) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1214 (ec60404_3596_1_6654 z) (ec60404_3596_1_7429 c z)

@[reducible] noncomputable def ec60404_3596_1_7493 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608060) ec60404_3596_1_498) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_1107 (ec60404_3596_1_7137 c z) (ec60404_3596_1_7264 c z)

@[reducible] noncomputable def ec60404_3596_1_7499 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2224) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2224 (ec60404_3596_1_6856 c z) (ec60404_3596_1_7394 c z)

@[reducible] noncomputable def ec60404_3596_1_7519 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30552186775620550660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30552186775620550660) ec60404_3596_1_219) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_542 (ec60404_3596_1_7451 c z) (ec60404_3596_1_6806 z)

@[reducible] noncomputable def ec60404_3596_1_7520 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2162) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2223 (ec60404_3596_1_6930 c z) (ec60404_3596_1_7446 c z)

@[reducible] noncomputable def ec60404_3596_1_7530 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2037) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2037 (ec60404_3596_1_6654 z) (ec60404_3596_1_7460 z)

@[reducible] noncomputable def ec60404_3596_1_7531 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1758) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1758 (ec60404_3596_1_6654 z) (ec60404_3596_1_7464 z)

@[reducible] noncomputable def ec60404_3596_1_7536 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2190) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2399 c (ec60404_3596_1_7520 c z)

@[reducible] noncomputable def ec60404_3596_1_7537 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2017) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2017 (ec60404_3596_1_6823 c z) (ec60404_3596_1_7458 c z)

@[reducible] noncomputable def ec60404_3596_1_7546 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2287) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2287 (ec60404_3596_1_6668 c z) (ec60404_3596_1_7499 c z)

@[reducible] noncomputable def ec60404_3596_1_7558 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2342) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2342 (ec60404_3596_1_431 c) (ec60404_3596_1_7546 c z)

@[reducible] noncomputable def ec60404_3596_1_7563 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2293) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2363 (ec60404_3596_1_6856 c z) (ec60404_3596_1_7536 c z)

@[reducible] noncomputable def ec60404_3596_1_7571 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2471) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2471 (ec60404_3596_1_116 c) (ec60404_3596_1_7558 c z)

@[reducible] noncomputable def ec60404_3596_1_7576 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2073) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2073 (ec60404_3596_1_6930 c z) (ec60404_3596_1_7537 c z)

@[reducible] noncomputable def ec60404_3596_1_7581 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1909) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_1909 (ec60404_3596_1_7297 z) (ec60404_3596_1_7465 z)

@[reducible] noncomputable def ec60404_3596_1_7583 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2217) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2217 (ec60404_3596_1_116 c) (ec60404_3596_1_7576 c z)

@[reducible] noncomputable def ec60404_3596_1_7584 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2381) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2441 (ec60404_3596_1_6767 c z) (ec60404_3596_1_7563 c z)

@[reducible] noncomputable def ec60404_3596_1_7587 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2532) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2532 (ec60404_3596_1_6691 z) (ec60404_3596_1_7571 c z)

@[reducible] noncomputable def ec60404_3596_1_7591 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2474) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2564 (ec60404_3596_1_6668 c z) (ec60404_3596_1_7584 c z)

@[reducible] noncomputable def ec60404_3596_1_7593 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1890) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_1890 (ec60404_3596_1_7297 z) (ec60404_3596_1_7531 z)

@[reducible] noncomputable def ec60404_3596_1_7594 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2092) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2092 (ec60404_3596_1_7297 z) (ec60404_3596_1_7530 z)

@[reducible] noncomputable def ec60404_3596_1_7605 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2274) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2274 (ec60404_3596_1_6856 c z) (ec60404_3596_1_7583 c z)

@[reducible] noncomputable def ec60404_3596_1_7606 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2650) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2650 (ec60404_3596_1_6660 c z) (ec60404_3596_1_7587 c z)

@[reducible] noncomputable def ec60404_3596_1_7608 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1625) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1625 (ec60404_3596_1_7451 c z) (ec60404_3596_1_7487 c z)

@[reducible] noncomputable def ec60404_3596_1_7612 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2538) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2603 (ec60404_3596_1_6691 z) (ec60404_3596_1_7591 c z)

@[reducible] noncomputable def ec60404_3596_1_7615 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969886500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969886500) ec60404_3596_1_2652) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_2866 (ec60404_3596_1_7612 c z)

@[reducible] noncomputable def ec60404_3596_1_7641 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2323) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2323 (ec60404_3596_1_6767 c z) (ec60404_3596_1_7605 c z)

@[reducible] noncomputable def ec60404_3596_1_7643 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2716) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2716 (ec60404_3596_1_6767 c z) (ec60404_3596_1_7606 c z)

@[reducible] noncomputable def ec60404_3596_1_7650 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2436) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2436 (ec60404_3596_1_6668 c z) (ec60404_3596_1_7641 c z)

@[reducible] noncomputable def ec60404_3596_1_7652 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2782) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2782 (ec60404_3596_1_6823 c z) (ec60404_3596_1_7643 c z)

@[reducible] noncomputable def ec60404_3596_1_7656 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507643839294400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507643839294400) ec60404_3596_1_2854) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507643839294400) ec60404_3596_1_2854 ec60404_3596_1_2932 (ec60404_3596_1_7652 c z)

@[reducible] noncomputable def ec60404_3596_1_7662 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2541) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2541 (ec60404_3596_1_6691 z) (ec60404_3596_1_7650 c z)

@[reducible] noncomputable def ec60404_3596_1_7678 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602280020335644798777969878500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2605) :=
  fun (c : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602280020335644798777969878500) ec60404_3596_1_2605 ec60404_3596_1_211 (ec60404_3596_1_7662 c z)

@[reducible] noncomputable def ec60404_3596_1_7894 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_309) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7178 c z

@[reducible] noncomputable def ec60404_3596_1_7896 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_478) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7296 c z

@[reducible] noncomputable def ec60404_3596_1_7901 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1214) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7487 c z

@[reducible] noncomputable def ec60404_3596_1_7916 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1023) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7429 c z

@[reducible] noncomputable def ec60404_3596_1_7954 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1625) :=
  fun (c : Real) (z : Nat) ↦ ec60404_3596_1_7608 c z

@[reducible] noncomputable def ec60404_3596_1_8071 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_203) :=
  fun (m : Nat) ↦ ec60404_3596_1_266 (ec60404_3596_1_7988 m) ec60404_3596_1_1415

@[reducible] noncomputable def ec60404_3596_1_8075 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_124) :=
  fun (m : Nat) ↦ ec60404_3596_1_334 (ec60404_3596_1_7996 m) ec60404_3596_1_1494

@[reducible] noncomputable def ec60404_3596_1_8091 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_55) :=
  fun (m : Nat) ↦ ec60404_3596_1_364 (ec60404_3596_1_7988 m) ec60404_3596_1_1467

@[reducible] noncomputable def ec60404_3596_1_8111 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_3596_1_68) :=
  fun (z m : Nat) ↦ ec60404_3596_1_313 (ec60404_3596_1_8049 z m) ec60404_3596_1_1384

@[reducible] noncomputable def ec60404_3596_1_8115 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_3596_1_134 (ec60404_3596_1_7996 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85996760611262261165843915043766312))

@[reducible] noncomputable def ec60404_3596_1_8118 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_3596_1_76 (ec60404_3596_1_7988 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_8125 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_3596_1_45 (ec60404_3596_1_7988 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131220643022555940499644219396))

@[reducible] noncomputable def ec60404_3596_1_8127 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_3596_1_189) :=
  fun (z m : Nat) ↦ ec60404_3596_1_351 (ec60404_3596_1_8049 z m) ec60404_3596_1_1474

@[reducible] noncomputable def ec60404_3596_1_8137 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2186) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2186 (ec60404_3596_1_92 m) (ec60404_3596_1_7594 z)

@[reducible] noncomputable def ec60404_3596_1_8150 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_332 (ec60404_3596_1_8049 z m) ec60404_3596_1_1405

@[reducible] noncomputable def ec60404_3596_1_8171 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_3596_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (m : Nat) ↦ ec60404_3596_1_332 (ec60404_3596_1_8141 m)

@[reducible] noncomputable def ec60404_3596_1_8181 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) ec60404_3596_1_195) :=
  fun (m : Nat) ↦ ec60404_3596_1_1523 (ec60404_3596_1_8125 m)

@[reducible] noncomputable def ec60404_3596_1_8186 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499639762956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) ec60404_3596_1_38) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022555940499639762956) ec60404_3596_1_38 (ec60404_3596_1_7988 m) ec60404_3596_1_1311

@[reducible] noncomputable def ec60404_3596_1_8192 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_40) :=
  fun (m : Nat) ↦ ec60404_3596_1_1353 (ec60404_3596_1_8115 m)

@[reducible] noncomputable def ec60404_3596_1_8218 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2002268112526793530146820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2002268112526793530146820) ec60404_3596_1_54) :=
  fun (m : Nat) ↦ ec60404_3596_1_289 (ec60404_3596_1_8078 m) ec60404_3596_1_1219

@[reducible] noncomputable def ec60404_3596_1_8237 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2133) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2133 (ec60404_3596_1_7988 m) (ec60404_3596_1_7593 z)

@[reducible] noncomputable def ec60404_3596_1_8240 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2132) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2132 (ec60404_3596_1_7988 m) (ec60404_3596_1_7581 z)

@[reducible] noncomputable def ec60404_3596_1_8246 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330803142676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) ec60404_3596_1_154) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330803142676) ec60404_3596_1_154 (ec60404_3596_1_8040 z m) ec60404_3596_1_1194

@[reducible] noncomputable def ec60404_3596_1_8262 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_3596_1_283) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) ec60404_3596_1_283 (ec60404_3596_1_7963 m) (ec60404_3596_1_6875 z)

@[reducible] noncomputable def ec60404_3596_1_8268 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_3596_1_189) :=
  fun (z m : Nat) ↦ ec60404_3596_1_351 (ec60404_3596_1_8112 z m) ec60404_3596_1_1474

@[reducible] noncomputable def ec60404_3596_1_8278 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_345) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_345 (ec60404_3596_1_8047 z m) ec60404_3596_1_2955

@[reducible] noncomputable def ec60404_3596_1_8280 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860476) ec60404_3596_1_41) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860476) ec60404_3596_1_41 (ec60404_3596_1_8049 z m) ec60404_3596_1_1209

@[reducible] noncomputable def ec60404_3596_1_8284 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_3596_1_151 (ec60404_3596_1_8102 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_3596_1_8289 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_3596_1_91 (ec60404_3596_1_8092 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600))

@[reducible] noncomputable def ec60404_3596_1_8310 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_86) :=
  fun (m : Nat) ↦ ec60404_3596_1_1332 (ec60404_3596_1_8289 m)

@[reducible] noncomputable def ec60404_3596_1_8320 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_121) :=
  fun (m : Nat) ↦ ec60404_3596_1_228 (ec60404_3596_1_8164 m) ec60404_3596_1_1307

@[reducible] noncomputable def ec60404_3596_1_8340 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1977) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_1977 (ec60404_3596_1_7963 m) (ec60404_3596_1_7954 c z)

@[reducible] noncomputable def ec60404_3596_1_8347 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42998380305631130582921957499600936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42998380305631130582921957499600936) ec60404_3596_1_282) :=
  fun (m : Nat) ↦ ec60404_3596_1_629 (ec60404_3596_1_7963 m) (ec60404_3596_1_8075 m)

@[reducible] noncomputable def ec60404_3596_1_8351 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_3596_1_76 (ec60404_3596_1_8164 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_8352 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_129) :=
  fun (z m : Nat) ↦ ec60404_3596_1_262 (ec60404_3596_1_8263 z m) ec60404_3596_1_1575

@[reducible] noncomputable def ec60404_3596_1_8361 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_317) :=
  fun (m : Nat) ↦ ec60404_3596_1_1892 (ec60404_3596_1_8310 m)

@[reducible] noncomputable def ec60404_3596_1_8363 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_33) :=
  fun (z m : Nat) ↦ ec60404_3596_1_387 (ec60404_3596_1_8285 z m) ec60404_3596_1_1637

@[reducible] noncomputable def ec60404_3596_1_8368 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_48) :=
  fun (z m : Nat) ↦ ec60404_3596_1_255 (ec60404_3596_1_8264 z m) ec60404_3596_1_1273

@[reducible] noncomputable def ec60404_3596_1_8370 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599992973776283173934490802454532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_180) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_180 (ec60404_3596_1_8152 z m) ec60404_3596_1_1553

@[reducible] noncomputable def ec60404_3596_1_8372 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) ec60404_3596_1_148) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291816) ec60404_3596_1_148 (ec60404_3596_1_8147 z m) ec60404_3596_1_1235

@[reducible] noncomputable def ec60404_3596_1_8380 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_96) :=
  fun (z m : Nat) ↦ ec60404_3596_1_250 (ec60404_3596_1_8263 z m) ec60404_3596_1_1398

@[reducible] noncomputable def ec60404_3596_1_8389 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022627997543913488396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_196) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022627997543913488396) ec60404_3596_1_196 (ec60404_3596_1_8164 m) ec60404_3596_1_1348

@[reducible] noncomputable def ec60404_3596_1_8391 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_591) :=
  fun (m : Nat) ↦ ec60404_3596_1_2764 (ec60404_3596_1_8361 m)

@[reducible] noncomputable def ec60404_3596_1_8397 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_344) :=
  fun (z m : Nat) ↦ ec60404_3596_1_2598 (ec60404_3596_1_8380 z m)

@[reducible] noncomputable def ec60404_3596_1_8398 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_3596_1_76 (ec60404_3596_1_8256 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_8406 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_30) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_30 (ec60404_3596_1_8164 m) ec60404_3596_1_1490

@[reducible] noncomputable def ec60404_3596_1_8408 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_234) :=
  fun (z m : Nat) ↦ ec60404_3596_1_2577 (ec60404_3596_1_8352 z m)

@[reducible] noncomputable def ec60404_3596_1_8417 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_3596_1_76 (ec60404_3596_1_8311 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_8418 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_198) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_260 (ec60404_3596_1_8359 c z m) ec60404_3596_1_1281

@[reducible] noncomputable def ec60404_3596_1_8419 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1027) :=
  fun (m : Nat) ↦ ec60404_3596_1_2760 (ec60404_3596_1_8391 m)

@[reducible] noncomputable def ec60404_3596_1_8420 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599676061130948447037914374995972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_24) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_24 (ec60404_3596_1_8288 z m) ec60404_3596_1_1456

@[reducible] noncomputable def ec60404_3596_1_8421 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637300891668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637300891668) ec60404_3596_1_120) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_353 (ec60404_3596_1_8378 c z m) ec60404_3596_1_1380

@[reducible] noncomputable def ec60404_3596_1_8426 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_89) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_379 (ec60404_3596_1_8359 c z m) ec60404_3596_1_1447

@[reducible] noncomputable def ec60404_3596_1_8427 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_3596_1_76 (ec60404_3596_1_8332 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_3596_1_8433 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_901) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_901 (ec60404_3596_1_8164 m) (ec60404_3596_1_7106 z)

@[reducible] noncomputable def ec60404_3596_1_8435 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_326) :=
  fun (m : Nat) ↦ ec60404_3596_1_610 (ec60404_3596_1_8092 m) (ec60404_3596_1_8091 m)

@[reducible] noncomputable def ec60404_3596_1_8439 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1135) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1135 (ec60404_3596_1_8220 z m) (ec60404_3596_1_7123 z)

@[reducible] noncomputable def ec60404_3596_1_8441 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_3596_1_287) :=
  fun (z m : Nat) ↦ ec60404_3596_1_508 ec60404_3596_1_2280 (ec60404_3596_1_8363 z m)

@[reducible] noncomputable def ec60404_3596_1_8446 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637323173908) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_21) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_273 (ec60404_3596_1_8378 c z m) ec60404_3596_1_1318

@[reducible] noncomputable def ec60404_3596_1_8452 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2283) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2283 (ec60404_3596_1_7988 m) (ec60404_3596_1_8137 z m)

@[reducible] noncomputable def ec60404_3596_1_8453 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (nat_lit 1)) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (nat_lit 1) (ec60404_3596_1_8264 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 526158104339377675214286983432180447505677883701902448167647990272))

@[reducible] noncomputable def ec60404_3596_1_8457 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312206430225559404996397629560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) ec60404_3596_1_625) :=
  fun (m : Nat) ↦ ec60404_3596_1_2761 (ec60404_3596_1_8435 m)

@[reducible] noncomputable def ec60404_3596_1_8460 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2100) (nat_lit 1)) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2100) (nat_lit 1) (ec60404_3596_1_8256 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2100))

@[reducible] noncomputable def ec60404_3596_1_8461 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (nat_lit 1)) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (nat_lit 1) (ec60404_3596_1_8264 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 526158104339377675214286983432180447505677883701902448167647990208))

@[reducible] noncomputable def ec60404_3596_1_8463 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_368) :=
  fun (m : Nat) ↦ ec60404_3596_1_648 (ec60404_3596_1_8141 m) (ec60404_3596_1_8071 m)

@[reducible] noncomputable def ec60404_3596_1_8468 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_489) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_3321 c (ec60404_3596_1_8408 z m)

@[reducible] noncomputable def ec60404_3596_1_8471 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131225478725834399016334393356) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_243) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131225478725834399016334393356) ec60404_3596_1_243 (ec60404_3596_1_8279 z m) (ec60404_3596_1_6792 z)

@[reducible] noncomputable def ec60404_3596_1_8472 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_565) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_3317 c (ec60404_3596_1_8397 z m)

@[reducible] noncomputable def ec60404_3596_1_8473 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17199669034907231620972405168537612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17199669034907231620972405168537612) ec60404_3596_1_42) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17199669034907231620972405168537612) ec60404_3596_1_42 (ec60404_3596_1_8331 z m) ec60404_3596_1_1334

@[reducible] noncomputable def ec60404_3596_1_8475 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_163) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954344400) ec60404_3596_1_163 (ec60404_3596_1_8327 z m) ec60404_3596_1_1342

@[reducible] noncomputable def ec60404_3596_1_8478 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) ec60404_3596_1_340) :=
  fun (m : Nat) ↦ ec60404_3596_1_499 (ec60404_3596_1_8078 m) (ec60404_3596_1_8181 m)

@[reducible] noncomputable def ec60404_3596_1_8480 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) (ec60404_3596_1_8324 c z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def ec60404_3596_1_8482 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (m : Nat) ↦ ec60404_3596_1_8171 m (ec60404_3596_1_8118 m)

@[reducible] noncomputable def ec60404_3596_1_8484 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (z m : Nat) ↦ ec60404_3596_1_603 (ec60404_3596_1_8112 z m) (ec60404_3596_1_8150 z m)

@[reducible] noncomputable def ec60404_3596_1_8487 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860456) ec60404_3596_1_347) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860456) ec60404_3596_1_347 (ec60404_3596_1_8040 z m) (ec60404_3596_1_8127 z m)

@[reducible] noncomputable def ec60404_3596_1_8490 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_22) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_22 (ec60404_3596_1_8350 z m) ec60404_3596_1_1511

@[reducible] noncomputable def ec60404_3596_1_8492 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_3596_1_251) :=
  fun (z m : Nat) ↦ ec60404_3596_1_593 (ec60404_3596_1_8112 z m) (ec60404_3596_1_8111 z m)

@[reducible] noncomputable def ec60404_3596_1_8498 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_584) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_584 (ec60404_3596_1_7911 a0 z) (ec60404_3596_1_8278 z m)

@[reducible] noncomputable def ec60404_3596_1_8501 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85996760611262261165843915043766312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) ec60404_3596_1_265) :=
  fun (m : Nat) ↦ ec60404_3596_1_600 (ec60404_3596_1_8092 m) (ec60404_3596_1_8192 m)

@[reducible] noncomputable def ec60404_3596_1_8509 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_332 (ec60404_3596_1_6646 z) (ec60404_3596_1_8427 z m)

@[reducible] noncomputable def ec60404_3596_1_8538 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2111) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2111 (ec60404_3596_1_7996 m) (ec60404_3596_1_8340 c z m)

@[reducible] noncomputable def ec60404_3596_1_8539 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022627997543913488396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_319) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022627997543913488396) ec60404_3596_1_319 (ec60404_3596_1_6702 z) (ec60404_3596_1_8389 m)

@[reducible] noncomputable def ec60404_3596_1_8541 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_94) :=
  fun (z m : Nat) ↦ ec60404_3596_1_236 (ec60404_3596_1_8477 z m) ec60404_3596_1_1515

@[reducible] noncomputable def ec60404_3596_1_8548 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_820) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6865 c z (ec60404_3596_1_8472 c z m)

@[reducible] noncomputable def ec60404_3596_1_8551 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2002268112526793530146820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2002268112526793530146820) ec60404_3596_1_222) :=
  fun (m : Nat) ↦ ec60404_3596_1_547 (ec60404_3596_1_8177 m) (ec60404_3596_1_8218 m)

@[reducible] noncomputable def ec60404_3596_1_8552 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_858) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6847 c z (ec60404_3596_1_8468 c z m)

@[reducible] noncomputable def ec60404_3596_1_8557 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2238) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2238 (ec60404_3596_1_8078 m) (ec60404_3596_1_8237 z m)

@[reducible] noncomputable def ec60404_3596_1_8559 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_161) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_161 ec60404_3596_1_414 (ec60404_3596_1_8461 z m)

@[reducible] noncomputable def ec60404_3596_1_8561 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415656) ec60404_3596_1_350) :=
  fun (m : Nat) ↦ ec60404_3596_1_522 (ec60404_3596_1_8141 m) (ec60404_3596_1_8320 m)

@[reducible] noncomputable def ec60404_3596_1_8563 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_288) :=
  fun (z m : Nat) ↦ ec60404_3596_1_515 (ec60404_3596_1_8090 z m) (ec60404_3596_1_8368 z m)

@[reducible] noncomputable def ec60404_3596_1_8565 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_239) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954344400) ec60404_3596_1_239 ec60404_3596_1_2280 (ec60404_3596_1_8475 z m)

@[reducible] noncomputable def ec60404_3596_1_8571 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_60) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_60 ec60404_3596_1_414 (ec60404_3596_1_8453 z m)

@[reducible] noncomputable def ec60404_3596_1_8572 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1285) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1285 (ec60404_3596_1_6575 z) (ec60404_3596_1_8439 z m)

@[reducible] noncomputable def ec60404_3596_1_8573 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2225) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2225 (ec60404_3596_1_8078 m) (ec60404_3596_1_8240 z m)

@[reducible] noncomputable def ec60404_3596_1_8577 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330780860476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860476) ec60404_3596_1_299) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330780860476) ec60404_3596_1_299 (ec60404_3596_1_8112 z m) (ec60404_3596_1_8280 z m)

@[reducible] noncomputable def ec60404_3596_1_8578 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1227) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6612 z (ec60404_3596_1_8548 c z m)

@[reducible] noncomputable def ec60404_3596_1_8581 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499639762956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) ec60404_3596_1_324) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022555940499639762956) ec60404_3596_1_324 (ec60404_3596_1_8164 m) (ec60404_3596_1_8186 m)

@[reducible] noncomputable def ec60404_3596_1_8582 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_561) :=
  fun (z m : Nat) ↦ ec60404_3596_1_2663 (ec60404_3596_1_8563 z m)

@[reducible] noncomputable def ec60404_3596_1_8587 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036408846243362624455698415676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036408846243362624455698415676) ec60404_3596_1_490) :=
  fun (m : Nat) ↦ ec60404_3596_1_829 (ec60404_3596_1_7963 m) (ec60404_3596_1_8463 m)

@[reducible] noncomputable def ec60404_3596_1_8589 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_847) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_847 ec60404_3596_1_1938 (ec60404_3596_1_8498 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_8591 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) ec60404_3596_1_460) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291836) ec60404_3596_1_460 (ec60404_3596_1_8129 z m) (ec60404_3596_1_8262 z m)

@[reducible] noncomputable def ec60404_3596_1_8595 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1571) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6611 z (ec60404_3596_1_8552 c z m)

@[reducible] noncomputable def ec60404_3596_1_8597 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 488761328042330803142676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330803142676) ec60404_3596_1_300) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 488761328042330803142676) ec60404_3596_1_300 (ec60404_3596_1_8147 z m) (ec60404_3596_1_8246 z m)

@[reducible] noncomputable def ec60404_3596_1_8601 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_376) :=
  fun (z m : Nat) ↦ ec60404_3596_1_592 ec60404_3596_1_2280 (ec60404_3596_1_8541 z m)

@[reducible] noncomputable def ec60404_3596_1_8609 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1039) :=
  fun (z m : Nat) ↦ ec60404_3596_1_4457 (ec60404_3596_1_8582 z m)

@[reducible] noncomputable def ec60404_3596_1_8612 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_1319) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_1319 (ec60404_3596_1_7988 m) (ec60404_3596_1_8433 z m)

@[reducible] noncomputable def ec60404_3596_1_8615 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (m : Nat) ↦ ec60404_3596_1_603 (ec60404_3596_1_7963 m) (ec60404_3596_1_8482 m)

@[reducible] noncomputable def ec60404_3596_1_8619 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1696) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6726 z (ec60404_3596_1_8578 c z m)

@[reducible] noncomputable def ec60404_3596_1_8622 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7457906006505291816) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291816) ec60404_3596_1_369) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7457906006505291816) ec60404_3596_1_369 (ec60404_3596_1_8129 z m) (ec60404_3596_1_8372 z m)

@[reducible] noncomputable def ec60404_3596_1_8623 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1439) :=
  fun (z m : Nat) ↦ ec60404_3596_1_4753 (ec60404_3596_1_8609 z m)

@[reducible] noncomputable def ec60404_3596_1_8625 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_1769) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6708 z (ec60404_3596_1_8595 c z m)

@[reducible] noncomputable def ec60404_3596_1_8626 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1487) :=
  fun (m : Nat) ↦ ec60404_3596_1_1845 (ec60404_3596_1_8135 m) (ec60404_3596_1_8419 m)

@[reducible] noncomputable def ec60404_3596_1_8627 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8171 m (ec60404_3596_1_8417 z m)

@[reducible] noncomputable def ec60404_3596_1_8642 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_229) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_597 (ec60404_3596_1_8164 m) (ec60404_3596_1_8418 c z m)

@[reducible] noncomputable def ec60404_3596_1_8655 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_332 (ec60404_3596_1_8317 z m) (ec60404_3596_1_8351 m)

@[reducible] noncomputable def ec60404_3596_1_8657 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1620) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1620 (ec60404_3596_1_6654 z) (ec60404_3596_1_8572 z m)

@[reducible] noncomputable def ec60404_3596_1_8658 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1635) :=
  fun (z m : Nat) ↦ ec60404_3596_1_6746 z (ec60404_3596_1_8626 m)

@[reducible] noncomputable def ec60404_3596_1_8661 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_577) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954344400) ec60404_3596_1_577 (ec60404_3596_1_6575 z) (ec60404_3596_1_8565 z m)

@[reducible] noncomputable def ec60404_3596_1_8662 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599676061130948447037914374995972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_371) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_371 (ec60404_3596_1_8145 z m) (ec60404_3596_1_8420 z m)

@[reducible] noncomputable def ec60404_3596_1_8664 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2038) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_2327 c (ec60404_3596_1_8625 c z m)

@[reducible] noncomputable def ec60404_3596_1_8667 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2389) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2389 (ec60404_3596_1_8078 m) (ec60404_3596_1_8452 z m)

@[reducible] noncomputable def ec60404_3596_1_8668 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_1972) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_2331 c (ec60404_3596_1_8619 c z m)

@[reducible] noncomputable def ec60404_3596_1_8669 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599992973776283173934490802454532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_311) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_311 (ec60404_3596_1_8279 z m) (ec60404_3596_1_8370 z m)

@[reducible] noncomputable def ec60404_3596_1_8673 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (z m : Nat) ↦ ec60404_3596_1_6752 z (ec60404_3596_1_8627 z m)

@[reducible] noncomputable def ec60404_3596_1_8679 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2187) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2187 (ec60404_3596_1_7988 m) (ec60404_3596_1_8538 c z m)

@[reducible] noncomputable def ec60404_3596_1_8680 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (z m : Nat) ↦ ec60404_3596_1_6956 z (ec60404_3596_1_8655 z m)

@[reducible] noncomputable def ec60404_3596_1_8683 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_318) :=
  fun (z m : Nat) ↦ ec60404_3596_1_603 (ec60404_3596_1_8141 m) (ec60404_3596_1_8509 z m)

@[reducible] noncomputable def ec60404_3596_1_8688 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_332 (ec60404_3596_1_8356 z m) (ec60404_3596_1_8398 z m)

@[reducible] noncomputable def ec60404_3596_1_8691 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131225478725834399016334393356) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_626) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131225478725834399016334393356) ec60404_3596_1_626 (ec60404_3596_1_8128 m) (ec60404_3596_1_8471 z m)

@[reducible] noncomputable def ec60404_3596_1_8694 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_1266) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_1266 (ec60404_3596_1_6579 z) (ec60404_3596_1_8589 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_8697 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_1720) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_1720 (ec60404_3596_1_6644 z) (ec60404_3596_1_8612 z m)

@[reducible] noncomputable def ec60404_3596_1_8698 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_245) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_245 (ec60404_3596_1_8317 z m) (ec60404_3596_1_8406 m)

@[reducible] noncomputable def ec60404_3596_1_8705 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2112) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6834 z (ec60404_3596_1_8668 c z m)

@[reducible] noncomputable def ec60404_3596_1_8710 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2093) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6841 z (ec60404_3596_1_8664 c z m)

@[reducible] noncomputable def ec60404_3596_1_8713 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 214995182527801544658973947955118240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 214995182527801544658973947955118240) ec60404_3596_1_535) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_7156 c z (ec60404_3596_1_8642 c z m)

@[reducible] noncomputable def ec60404_3596_1_8725 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2100) ec60404_3596_1_62) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2100) ec60404_3596_1_62 (ec60404_3596_1_8239 c z m) (ec60404_3596_1_8460 z m)

@[reducible] noncomputable def ec60404_3596_1_8743 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_363) :=
  fun (z m : Nat) ↦ ec60404_3596_1_541 (ec60404_3596_1_8317 z m) (ec60404_3596_1_8490 z m)

@[reducible] noncomputable def ec60404_3596_1_8756 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499639762956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) ec60404_3596_1_528) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022555940499639762956) ec60404_3596_1_528 (ec60404_3596_1_8027 m) (ec60404_3596_1_8581 m)

@[reducible] noncomputable def ec60404_3596_1_8760 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_342) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_342 (ec60404_3596_1_8090 z m) (ec60404_3596_1_8559 z m)

@[reducible] noncomputable def ec60404_3596_1_8763 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2205) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6710 z (ec60404_3596_1_8710 c z m)

@[reducible] noncomputable def ec60404_3596_1_8764 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2230) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6758 z (ec60404_3596_1_8705 c z m)

@[reducible] noncomputable def ec60404_3596_1_8771 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2817984856428400406154103330637323173908) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2817984856428400406154103330637323173908) ec60404_3596_1_348) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_480 (ec60404_3596_1_8444 c z m) (ec60404_3596_1_8446 c z m)

@[reducible] noncomputable def ec60404_3596_1_8773 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_367) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_367 (ec60404_3596_1_8090 z m) (ec60404_3596_1_8571 z m)

@[reducible] noncomputable def ec60404_3596_1_8782 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) ec60404_3596_1_363) :=
  fun (z m : Nat) ↦ ec60404_3596_1_541 (ec60404_3596_1_8355 z m) (ec60404_3596_1_8490 z m)

@[reducible] noncomputable def ec60404_3596_1_8787 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999036505560308931794789591023628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) ec60404_3596_1_240) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_456 (ec60404_3596_1_8444 c z m) (ec60404_3596_1_8426 c z m)

@[reducible] noncomputable def ec60404_3596_1_8811 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1965) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_1965 (ec60404_3596_1_6960 z) (ec60404_3596_1_8657 z m)

@[reducible] noncomputable def ec60404_3596_1_8820 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_1681) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_1681 (ec60404_3596_1_6648 z) (ec60404_3596_1_8694 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_8824 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2290) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2290 (ec60404_3596_1_8177 m) (ec60404_3596_1_8557 z m)

@[reducible] noncomputable def ec60404_3596_1_8827 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_144) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec60404_3596_1_144 (ec60404_3596_1_8378 c z m) (ec60404_3596_1_8480 c z m)

@[reducible] noncomputable def ec60404_3596_1_8832 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2310) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2310 (ec60404_3596_1_8177 m) (ec60404_3596_1_8573 z m)

@[reducible] noncomputable def ec60404_3596_1_8843 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1819) :=
  fun (z m : Nat) ↦ ec60404_3596_1_1979 (ec60404_3596_1_8221 m) (ec60404_3596_1_8623 z m)

@[reducible] noncomputable def ec60404_3596_1_8851 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022627997543913488396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_613) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022627997543913488396) ec60404_3596_1_613 (ec60404_3596_1_8333 z m) (ec60404_3596_1_8539 z m)

@[reducible] noncomputable def ec60404_3596_1_8853 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42999038971768980945638303852527676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_619) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42999038971768980945638303852527676) ec60404_3596_1_619 (ec60404_3596_1_6934 z) (ec60404_3596_1_8698 z m)

@[reducible] noncomputable def ec60404_3596_1_8858 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_1951) :=
  fun (z m : Nat) ↦ ec60404_3596_1_2147 (ec60404_3596_1_8116 m) (ec60404_3596_1_8658 z m)

@[reducible] noncomputable def ec60404_3596_1_8859 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_477) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_477 ec60404_3596_1_699 (ec60404_3596_1_8773 z m)

@[reducible] noncomputable def ec60404_3596_1_8860 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_461) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_461 ec60404_3596_1_699 (ec60404_3596_1_8760 z m)

@[reducible] noncomputable def ec60404_3596_1_8862 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_527) :=
  fun (z m : Nat) ↦ ec60404_3596_1_852 (ec60404_3596_1_8365 z m) (ec60404_3596_1_8601 z m)

@[reducible] noncomputable def ec60404_3596_1_8873 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_1982) :=
  fun (z m : Nat) ↦ ec60404_3596_1_6614 z (ec60404_3596_1_8843 z m)

@[reducible] noncomputable def ec60404_3596_1_8882 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2101) :=
  fun (z m : Nat) ↦ ec60404_3596_1_6615 z (ec60404_3596_1_8858 z m)

@[reducible] noncomputable def ec60404_3596_1_8883 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2299) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2299 (ec60404_3596_1_8078 m) (ec60404_3596_1_8679 c z m)

end OAI.NumberTheory.Transcendence.Exponential.ME
end


