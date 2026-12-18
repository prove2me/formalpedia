-- Prove2me | Definitions.hex_ce.hex_65.Def_OAIQ847CP057
-- name    : OAIQ847CP057
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:34:33.038039+00:00
-- url     : https://prove2.me/theorems/ce65bc3b-1cf9-5371-9446-d71bd9cd7ff4
-- title:
--   Definitions bundle OAIQ847CP057 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1503 declarations of OpenAI's Lean: 1503 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1000`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1001`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1002`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1003`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1004`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1005`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1006`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1007`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1008`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1009`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1010`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1011`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1012`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1013`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1014`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1015`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1016`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1017`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1019`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1020`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1021`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1022`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1023`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1024`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1025`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1026`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1027`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1028`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1029`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_103`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1030`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1031`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1032`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1033`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1035`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1036`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1037`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1038`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_1039`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_104` and 1463 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean).
--
--   **Imports.** It imports the bundle `OAIQ847CP056` of this split.
--
--   **Imported by** (directly, in this split): the statement `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3488_q847`; the proofs of `OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3488_q847`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3640_q847` and `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3709_q847`.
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
import Definitions.hex_60.hex_52.Def_OAIQ847CP056

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_5613_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_5613_1_43

@[reducible] noncomputable def ec60404_5613_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_14

@[reducible] noncomputable def ec60404_5613_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_5

@[reducible] noncomputable def ec60404_5613_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_48

@[reducible] noncomputable def ec60404_5613_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_26

@[reducible] noncomputable def ec60404_5613_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_5613_1_12

@[reducible] noncomputable def ec60404_5613_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_38

@[reducible] noncomputable def ec60404_5613_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_5613_1_44

@[reducible] noncomputable def ec60404_5613_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_19

@[reducible] noncomputable def ec60404_5613_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_5613_1_51

@[reducible] noncomputable def ec60404_5613_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec60404_5613_1_28

@[reducible] noncomputable def ec60404_5613_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_76

@[reducible] noncomputable def ec60404_5613_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_63

@[reducible] noncomputable def ec60404_5613_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71

@[reducible] noncomputable def ec60404_5613_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_96

@[reducible] noncomputable def ec60404_5613_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_59

@[reducible] noncomputable def ec60404_5613_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_59

@[reducible] noncomputable def ec60404_5613_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_63

@[reducible] noncomputable def ec60404_5613_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71

@[reducible] noncomputable def ec60404_5613_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_76

@[reducible] noncomputable def ec60404_5613_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_96

@[reducible] noncomputable def ec60404_5613_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_5613_1_85

@[reducible] noncomputable def ec60404_5613_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_65

@[reducible] noncomputable def ec60404_5613_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_94

@[reducible] noncomputable def ec60404_5613_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_77

@[reducible] noncomputable def ec60404_5613_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_62

@[reducible] noncomputable def ec60404_5613_1_137 :
    Nat :=
  ec60404_5613_1_117 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_142 :
    Nat :=
  ec60404_5613_1_114 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_144 :
    Nat :=
  ec60404_5613_1_123 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_95

@[reducible] noncomputable def ec60404_5613_1_147 :
    Nat :=
  ec60404_5613_1_104 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_148 :
    Nat :=
  ec60404_5613_1_105 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63

@[reducible] noncomputable def ec60404_5613_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_5613_1_88

@[reducible] noncomputable def ec60404_5613_1_153 :
    Nat :=
  ec60404_5613_1_126 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec60404_5613_1_103

@[reducible] noncomputable def ec60404_5613_1_156 :
    Nat :=
  ec60404_5613_1_118 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_158 :
    Nat :=
  ec60404_5613_1_107 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_159 :
    Nat :=
  ec60404_5613_1_124 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_160 :
    Nat :=
  ec60404_5613_1_116 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_70

@[reducible] noncomputable def ec60404_5613_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_66

@[reducible] noncomputable def ec60404_5613_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128

@[reducible] noncomputable def ec60404_5613_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_130

@[reducible] noncomputable def ec60404_5613_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150

@[reducible] noncomputable def ec60404_5613_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_130

@[reducible] noncomputable def ec60404_5613_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128

@[reducible] noncomputable def ec60404_5613_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150

@[reducible] noncomputable def ec60404_5613_1_188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130

@[reducible] noncomputable def ec60404_5613_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_5613_1_152

@[reducible] noncomputable def ec60404_5613_1_190 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_159

@[reducible] noncomputable def ec60404_5613_1_191 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_5613_1_156

@[reducible] noncomputable def ec60404_5613_1_192 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_148

@[reducible] noncomputable def ec60404_5613_1_193 :
    Nat :=
  ec60404_5613_1_107 ec60404_5613_1_34

@[reducible] noncomputable def ec60404_5613_1_194 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_137

@[reducible] noncomputable def ec60404_5613_1_196 :
    Nat :=
  ec60404_5613_1_185 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_197 :
    Nat :=
  ec60404_5613_1_104 ec60404_5613_1_12

@[reducible] noncomputable def ec60404_5613_1_198 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_5613_1_142

@[reducible] noncomputable def ec60404_5613_1_204 :
    Nat :=
  ec60404_5613_1_182 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_205 :
    Nat :=
  ec60404_5613_1_118 ec60404_5613_1_15

@[reducible] noncomputable def ec60404_5613_1_208 :
    Nat :=
  ec60404_5613_1_117 ec60404_5613_1_43

@[reducible] noncomputable def ec60404_5613_1_210 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_144

@[reducible] noncomputable def ec60404_5613_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_135

@[reducible] noncomputable def ec60404_5613_1_212 :
    Nat :=
  ec60404_5613_1_174 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_214 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_158

@[reducible] noncomputable def ec60404_5613_1_215 :
    Nat :=
  ec60404_5613_1_126 ec60404_5613_1_51

@[reducible] noncomputable def ec60404_5613_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_129

@[reducible] noncomputable def ec60404_5613_1_218 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_5613_1_160

@[reducible] noncomputable def ec60404_5613_1_220 :
    Nat :=
  ec60404_5613_1_123 ec60404_5613_1_34

@[reducible] noncomputable def ec60404_5613_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150

@[reducible] noncomputable def ec60404_5613_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_132

@[reducible] noncomputable def ec60404_5613_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_168

@[reducible] noncomputable def ec60404_5613_1_226 :
    Nat :=
  ec60404_5613_1_114 ec60404_5613_1_51

@[reducible] noncomputable def ec60404_5613_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_130

@[reducible] noncomputable def ec60404_5613_1_231 :
    Nat :=
  ec60404_5613_1_184 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_233 :
    Nat :=
  ec60404_5613_1_105 ec60404_5613_1_15

@[reducible] noncomputable def ec60404_5613_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_163

@[reducible] noncomputable def ec60404_5613_1_235 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_5613_1_152) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_5613_1_152

@[reducible] noncomputable def ec60404_5613_1_236 :
    Nat :=
  ec60404_5613_1_172 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_239 :
    Nat :=
  ec60404_5613_1_124 ec60404_5613_1_12

@[reducible] noncomputable def ec60404_5613_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec60404_5613_1_154

@[reducible] noncomputable def ec60404_5613_1_241 :
    Nat :=
  ec60404_5613_1_183 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_146

@[reducible] noncomputable def ec60404_5613_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128

@[reducible] noncomputable def ec60404_5613_1_246 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_5613_1_147

@[reducible] noncomputable def ec60404_5613_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_228

@[reducible] noncomputable def ec60404_5613_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_240

@[reducible] noncomputable def ec60404_5613_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_240

@[reducible] noncomputable def ec60404_5613_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189

@[reducible] noncomputable def ec60404_5613_1_253 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_204

@[reducible] noncomputable def ec60404_5613_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_189

@[reducible] noncomputable def ec60404_5613_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_228

@[reducible] noncomputable def ec60404_5613_1_258 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_196

@[reducible] noncomputable def ec60404_5613_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_234

@[reducible] noncomputable def ec60404_5613_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_225

@[reducible] noncomputable def ec60404_5613_1_264 :
    Nat :=
  ec60404_5613_1_251 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_265 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_220

@[reducible] noncomputable def ec60404_5613_1_267 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_215

@[reducible] noncomputable def ec60404_5613_1_268 :
    Nat :=
  ec60404_5613_1_183 ec60404_5613_1_22

@[reducible] noncomputable def ec60404_5613_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_5613_1_7 ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_5613_1_270 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_5613_1_231

@[reducible] noncomputable def ec60404_5613_1_271 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec60404_5613_1_236

@[reducible] noncomputable def ec60404_5613_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6718547818531869943907995018854700))

@[reducible] noncomputable def ec60404_5613_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_211

@[reducible] noncomputable def ec60404_5613_1_275 :
    Nat :=
  ec60404_5613_1_256 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_277 :
    Nat :=
  ec60404_5613_1_172 ec60404_5613_1_31

@[reducible] noncomputable def ec60404_5613_1_278 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (d : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_53 d)

@[reducible] noncomputable def ec60404_5613_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198614452666014365414300029997433841987532934065834793393200))

@[reducible] noncomputable def ec60404_5613_1_281 :
    Nat :=
  ec60404_5613_1_182 ec60404_5613_1_15

@[reducible] noncomputable def ec60404_5613_1_282 :
    Nat :=
  ec60404_5613_1_249 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_283 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400))

@[reducible] noncomputable def ec60404_5613_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189

@[reducible] noncomputable def ec60404_5613_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec60404_5613_1_287 :
    Nat :=
  ec60404_5613_1_250 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_228 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_228

@[reducible] noncomputable def ec60404_5613_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954352600))

@[reducible] noncomputable def ec60404_5613_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_216

@[reducible] noncomputable def ec60404_5613_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec60404_5613_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec60404_5613_1_297 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_193

@[reducible] noncomputable def ec60404_5613_1_298 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_239

@[reducible] noncomputable def ec60404_5613_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_242

@[reducible] noncomputable def ec60404_5613_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160))

@[reducible] noncomputable def ec60404_5613_1_301 :
    Nat :=
  ec60404_5613_1_253 (nat_lit 0)

@[reducible] noncomputable def ec60404_5613_1_302 :
    Nat :=
  ec60404_5613_1_254 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_224

@[reducible] noncomputable def ec60404_5613_1_304 :
    Nat :=
  ec60404_5613_1_184 ec60404_5613_1_31

@[reducible] noncomputable def ec60404_5613_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec60404_5613_1_308 :
    Nat :=
  ec60404_5613_1_185 ec60404_5613_1_15

@[reducible] noncomputable def ec60404_5613_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_5613_1_0 ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_5613_1_311 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_208

@[reducible] noncomputable def ec60404_5613_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec60404_5613_1_37 ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_5613_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec60404_5613_1_314 :
    Nat :=
  ec60404_5613_1_247 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10671255026640630214788821317000108858408960))

@[reducible] noncomputable def ec60404_5613_1_316 :
    Nat :=
  ec60404_5613_1_174 ec60404_5613_1_22

@[reducible] noncomputable def ec60404_5613_1_318 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 37)) ec60404_5613_1_190

@[reducible] noncomputable def ec60404_5613_1_319 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_281

@[reducible] noncomputable def ec60404_5613_1_320 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_316

@[reducible] noncomputable def ec60404_5613_1_321 :
    Nat :=
  ec60404_5613_1_40 ec60404_5613_1_192

@[reducible] noncomputable def ec60404_5613_1_322 :
    Nat :=
  ec60404_5613_1_30 ec60404_5613_1_210

@[reducible] noncomputable def ec60404_5613_1_325 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_314

@[reducible] noncomputable def ec60404_5613_1_326 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_258

@[reducible] noncomputable def ec60404_5613_1_327 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec60404_5613_1_194

@[reducible] noncomputable def ec60404_5613_1_329 :
    Nat :=
  ec60404_5613_1_254 ec60404_5613_1_44

@[reducible] noncomputable def ec60404_5613_1_330 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_303

@[reducible] noncomputable def ec60404_5613_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_291

@[reducible] noncomputable def ec60404_5613_1_332 :
    Nat :=
  ec60404_5613_1_185 ec60404_5613_1_63

@[reducible] noncomputable def ec60404_5613_1_333 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec60404_5613_1_302

@[reducible] noncomputable def ec60404_5613_1_334 :
    Nat :=
  ec60404_5613_1_174 ec60404_5613_1_94

@[reducible] noncomputable def ec60404_5613_1_335 :
    Nat :=
  Nat.mul (nat_lit 7) ec60404_5613_1_264

@[reducible] noncomputable def ec60404_5613_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  ec60404_5613_1_74 ec60404_5613_1_171

@[reducible] noncomputable def ec60404_5613_1_338 :
    Nat :=
  ec60404_5613_1_182 ec60404_5613_1_63

@[reducible] noncomputable def ec60404_5613_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_299

@[reducible] noncomputable def ec60404_5613_1_341 :
    Nat :=
  ec60404_5613_1_250 ec60404_5613_1_28

@[reducible] noncomputable def ec60404_5613_1_342 :
    Nat :=
  ec60404_5613_1_251 ec60404_5613_1_44

@[reducible] noncomputable def ec60404_5613_1_343 :
    Nat :=
  ec60404_5613_1_249 ec60404_5613_1_28

@[reducible] noncomputable def ec60404_5613_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_261

@[reducible] noncomputable def ec60404_5613_1_345 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_308

@[reducible] noncomputable def ec60404_5613_1_347 :
    Nat :=
  ec60404_5613_1_172 ec60404_5613_1_85

@[reducible] noncomputable def ec60404_5613_1_348 :
    Nat :=
  ec60404_5613_1_256 ec60404_5613_1_22

@[reducible] noncomputable def ec60404_5613_1_349 :
    Nat :=
  ec60404_5613_1_247 ec60404_5613_1_22

@[reducible] noncomputable def ec60404_5613_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_263

@[reducible] noncomputable def ec60404_5613_1_351 :
    Nat :=
  Nat.mul (nat_lit 7) ec60404_5613_1_282

@[reducible] noncomputable def ec60404_5613_1_352 :
    Nat :=
  ec60404_5613_1_183 ec60404_5613_1_94

@[reducible] noncomputable def ec60404_5613_1_353 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_264

@[reducible] noncomputable def ec60404_5613_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_273

@[reducible] noncomputable def ec60404_5613_1_355 :
    Nat :=
  ec60404_5613_1_184 ec60404_5613_1_85

@[reducible] noncomputable def ec60404_5613_1_356 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_304

@[reducible] noncomputable def ec60404_5613_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_5613_1_0 ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_5613_1_358 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_282

@[reducible] noncomputable def ec60404_5613_1_359 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_349

@[reducible] noncomputable def ec60404_5613_1_360 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_345

@[reducible] noncomputable def ec60404_5613_1_363 :
    Nat :=
  ec60404_5613_1_30 ec60404_5613_1_265

@[reducible] noncomputable def ec60404_5613_1_364 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_338

@[reducible] noncomputable def ec60404_5613_1_366 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_332

@[reducible] noncomputable def ec60404_5613_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_339

@[reducible] noncomputable def ec60404_5613_1_368 :
    Nat :=
  ec60404_5613_1_249 ec60404_5613_1_103

@[reducible] noncomputable def ec60404_5613_1_369 :
    Nat :=
  ec60404_5613_1_254 ec60404_5613_1_88

@[reducible] noncomputable def ec60404_5613_1_370 :
    Nat :=
  ec60404_5613_1_256 ec60404_5613_1_94

@[reducible] noncomputable def ec60404_5613_1_371 :
    Nat :=
  ec60404_5613_1_247 ec60404_5613_1_94

@[reducible] noncomputable def ec60404_5613_1_372 :
    Nat :=
  ec60404_5613_1_251 ec60404_5613_1_88

@[reducible] noncomputable def ec60404_5613_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_344

@[reducible] noncomputable def ec60404_5613_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_331

@[reducible] noncomputable def ec60404_5613_1_375 :
    Nat :=
  Nat.add ec60404_5613_1_329 (nat_lit 0)

@[reducible] noncomputable def ec60404_5613_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_330

@[reducible] noncomputable def ec60404_5613_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_350

@[reducible] noncomputable def ec60404_5613_1_378 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_348

@[reducible] noncomputable def ec60404_5613_1_379 :
    Nat :=
  ec60404_5613_1_250 ec60404_5613_1_103

@[reducible] noncomputable def ec60404_5613_1_381 :
    Nat :=
  Nat.add ec60404_5613_1_341 (nat_lit 0)

@[reducible] noncomputable def ec60404_5613_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_354

@[reducible] noncomputable def ec60404_5613_1_384 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_378

@[reducible] noncomputable def ec60404_5613_1_386 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20971071)) ec60404_5613_1_353

@[reducible] noncomputable def ec60404_5613_1_387 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_366

@[reducible] noncomputable def ec60404_5613_1_388 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec60404_5613_1_358

@[reducible] noncomputable def ec60404_5613_1_390 :
    Nat :=
  ec60404_5613_1_256 ec60404_5613_1_130

@[reducible] noncomputable def ec60404_5613_1_391 :
    Nat :=
  Nat.mul (nat_lit 64) ec60404_5613_1_372

@[reducible] noncomputable def ec60404_5613_1_393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_376

@[reducible] noncomputable def ec60404_5613_1_395 :
    Nat :=
  ec60404_5613_1_254 ec60404_5613_1_152

@[reducible] noncomputable def ec60404_5613_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_367

@[reducible] noncomputable def ec60404_5613_1_397 :
    Nat :=
  Nat.mul (nat_lit 10) ec60404_5613_1_369

@[reducible] noncomputable def ec60404_5613_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_374

@[reducible] noncomputable def ec60404_5613_1_399 :
    Nat :=
  ec60404_5613_1_247 ec60404_5613_1_130

@[reducible] noncomputable def ec60404_5613_1_400 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_5613_1_368

@[reducible] noncomputable def ec60404_5613_1_402 :
    Nat :=
  ec60404_5613_1_249 ec60404_5613_1_154

@[reducible] noncomputable def ec60404_5613_1_403 :
    Nat :=
  Nat.mul (nat_lit 10) ec60404_5613_1_379

@[reducible] noncomputable def ec60404_5613_1_404 :
    Nat :=
  ec60404_5613_1_251 ec60404_5613_1_152

@[reducible] noncomputable def ec60404_5613_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_382

@[reducible] noncomputable def ec60404_5613_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_373

@[reducible] noncomputable def ec60404_5613_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_377

@[reducible] noncomputable def ec60404_5613_1_410 :
    Nat :=
  ec60404_5613_1_35 ec60404_5613_1_381

@[reducible] noncomputable def ec60404_5613_1_411 :
    Nat :=
  ec60404_5613_1_35 ec60404_5613_1_375

@[reducible] noncomputable def ec60404_5613_1_413 :
    Nat :=
  Nat.add ec60404_5613_1_191 ec60404_5613_1_233

@[reducible] noncomputable def ec60404_5613_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_407

@[reducible] noncomputable def ec60404_5613_1_416 :
    Nat :=
  Nat.add ec60404_5613_1_214 ec60404_5613_1_220

@[reducible] noncomputable def ec60404_5613_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_396

@[reducible] noncomputable def ec60404_5613_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_398

@[reducible] noncomputable def ec60404_5613_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_393

@[reducible] noncomputable def ec60404_5613_1_422 :
    Nat :=
  Nat.add ec60404_5613_1_297 ec60404_5613_1_144

@[reducible] noncomputable def ec60404_5613_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_406

@[reducible] noncomputable def ec60404_5613_1_425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_405

@[reducible] noncomputable def ec60404_5613_1_428 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (d : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_53 d) ec60404_5613_1_309

@[reducible] noncomputable def ec60404_5613_1_429 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_424

@[reducible] noncomputable def ec60404_5613_1_432 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424

@[reducible] noncomputable def ec60404_5613_1_435 :
    Nat :=
  ec60404_5613_1_432 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_419

@[reducible] noncomputable def ec60404_5613_1_437 :
    Nat :=
  ec60404_5613_1_319 ec60404_5613_1_204

@[reducible] noncomputable def ec60404_5613_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_425

@[reducible] noncomputable def ec60404_5613_1_439 :
    Nat :=
  ec60404_5613_1_253 ec60404_5613_1_281

@[reducible] noncomputable def ec60404_5613_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_415

@[reducible] noncomputable def ec60404_5613_1_441 :
    Nat :=
  Nat.add ec60404_5613_1_246 ec60404_5613_1_298

@[reducible] noncomputable def ec60404_5613_1_442 :
    Nat :=
  Nat.add ec60404_5613_1_308 ec60404_5613_1_204

@[reducible] noncomputable def ec60404_5613_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_420

@[reducible] noncomputable def ec60404_5613_1_444 :
    Nat :=
  ec60404_5613_1_429 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_447 :
    Nat :=
  Nat.add ec60404_5613_1_218 ec60404_5613_1_311

@[reducible] noncomputable def ec60404_5613_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_418

@[reducible] noncomputable def ec60404_5613_1_453 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_22) :=
  fun (i : Nat) ↦ ec60404_5613_1_79 (ec60404_5613_1_125 i) ec60404_5613_1_312

@[reducible] noncomputable def ec60404_5613_1_454 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (i : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_54 i) ec60404_5613_1_357

@[reducible] noncomputable def ec60404_5613_1_457 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_436

@[reducible] noncomputable def ec60404_5613_1_458 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (d : Nat) ↦ ec60404_5613_1_0 (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_5613_1_459 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_436

@[reducible] noncomputable def ec60404_5613_1_460 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (K : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_52 K) ec60404_5613_1_357

@[reducible] noncomputable def ec60404_5613_1_461 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (d : Nat) ↦ ec60404_5613_1_37 (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_5613_1_463 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_5613_1_435

@[reducible] noncomputable def ec60404_5613_1_464 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_5613_1_444

@[reducible] noncomputable def ec60404_5613_1_465 :
    Nat :=
  Nat.add ec60404_5613_1_212 ec60404_5613_1_352

@[reducible] noncomputable def ec60404_5613_1_466 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_435

@[reducible] noncomputable def ec60404_5613_1_468 :
    Nat :=
  ec60404_5613_1_459 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_469 :
    Nat :=
  ec60404_5613_1_457 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_471 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_26

@[reducible] noncomputable def ec60404_5613_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_438

@[reducible] noncomputable def ec60404_5613_1_474 :
    Nat :=
  Nat.add ec60404_5613_1_270 ec60404_5613_1_277

@[reducible] noncomputable def ec60404_5613_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_440

@[reducible] noncomputable def ec60404_5613_1_476 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_26

@[reducible] noncomputable def ec60404_5613_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_443

@[reducible] noncomputable def ec60404_5613_1_479 :
    Nat :=
  ec60404_5613_1_253 ec60404_5613_1_338

@[reducible] noncomputable def ec60404_5613_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_448

@[reducible] noncomputable def ec60404_5613_1_485 :
    Nat :=
  ec60404_5613_1_364 ec60404_5613_1_204

@[reducible] noncomputable def ec60404_5613_1_487 :
    Nat :=
  Nat.add ec60404_5613_1_241 ec60404_5613_1_352

@[reducible] noncomputable def ec60404_5613_1_488 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_435

@[reducible] noncomputable def ec60404_5613_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  ec60404_5613_1_337 ec60404_5613_1_309

@[reducible] noncomputable def ec60404_5613_1_490 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (i : Nat) ↦ ec60404_5613_1_0 (ec60404_5613_1_412 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_5613_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_19 ec60404_5613_1_170 ec60404_5613_1_283

@[reducible] noncomputable def ec60404_5613_1_492 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K : Nat) ↦ ec60404_5613_1_0 (ec60404_5613_1_417 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_5613_1_493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_5613_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_5613_1_44 ec60404_5613_1_170 ec60404_5613_1_305

@[reducible] noncomputable def ec60404_5613_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec60404_5613_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec60404_5613_1_28 ec60404_5613_1_170 ec60404_5613_1_300

@[reducible] noncomputable def ec60404_5613_1_497 :
    Nat :=
  ec60404_5613_1_40 ec60404_5613_1_441

@[reducible] noncomputable def ec60404_5613_1_498 :
    Nat :=
  ec60404_5613_1_319 ec60404_5613_1_338

@[reducible] noncomputable def ec60404_5613_1_499 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_5613_1_471

@[reducible] noncomputable def ec60404_5613_1_500 :
    Nat :=
  ec60404_5613_1_320 ec60404_5613_1_352

@[reducible] noncomputable def ec60404_5613_1_501 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_70

@[reducible] noncomputable def ec60404_5613_1_502 :
    Nat :=
  Nat.add ec60404_5613_1_332 ec60404_5613_1_281

@[reducible] noncomputable def ec60404_5613_1_503 :
    Nat :=
  ec60404_5613_1_364 ec60404_5613_1_281

@[reducible] noncomputable def ec60404_5613_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_478

@[reducible] noncomputable def ec60404_5613_1_505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_475

@[reducible] noncomputable def ec60404_5613_1_506 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_476

@[reducible] noncomputable def ec60404_5613_1_508 :
    Nat :=
  Nat.add ec60404_5613_1_334 ec60404_5613_1_316

@[reducible] noncomputable def ec60404_5613_1_509 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_5

@[reducible] noncomputable def ec60404_5613_1_510 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_5

@[reducible] noncomputable def ec60404_5613_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_472

@[reducible] noncomputable def ec60404_5613_1_512 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_70

@[reducible] noncomputable def ec60404_5613_1_513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_480

@[reducible] noncomputable def ec60404_5613_1_514 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 60446290980731458682879929)) ec60404_5613_1_488

@[reducible] noncomputable def ec60404_5613_1_515 :
    Nat :=
  ec60404_5613_1_30 ec60404_5613_1_474

@[reducible] noncomputable def ec60404_5613_1_516 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_163

@[reducible] noncomputable def ec60404_5613_1_517 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_163

@[reducible] noncomputable def ec60404_5613_1_518 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_65

@[reducible] noncomputable def ec60404_5613_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_504

@[reducible] noncomputable def ec60404_5613_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_505

@[reducible] noncomputable def ec60404_5613_1_521 :
    Nat :=
  Nat.add ec60404_5613_1_356 ec60404_5613_1_347

@[reducible] noncomputable def ec60404_5613_1_522 :
    Nat :=
  ec60404_5613_1_325 ec60404_5613_1_370

@[reducible] noncomputable def ec60404_5613_1_523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_511

@[reducible] noncomputable def ec60404_5613_1_524 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_65

@[reducible] noncomputable def ec60404_5613_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_513

@[reducible] noncomputable def ec60404_5613_1_528 :
    Nat :=
  ec60404_5613_1_359 ec60404_5613_1_371

@[reducible] noncomputable def ec60404_5613_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_525

@[reducible] noncomputable def ec60404_5613_1_530 :
    Nat :=
  ec60404_5613_1_325 ec60404_5613_1_390

@[reducible] noncomputable def ec60404_5613_1_531 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_234

@[reducible] noncomputable def ec60404_5613_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_519

@[reducible] noncomputable def ec60404_5613_1_533 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_129

@[reducible] noncomputable def ec60404_5613_1_534 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_129

@[reducible] noncomputable def ec60404_5613_1_535 :
    Nat :=
  ec60404_5613_1_360 ec60404_5613_1_366

@[reducible] noncomputable def ec60404_5613_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_520

@[reducible] noncomputable def ec60404_5613_1_537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_523

@[reducible] noncomputable def ec60404_5613_1_538 :
    Nat :=
  Nat.add ec60404_5613_1_287 ec60404_5613_1_402

@[reducible] noncomputable def ec60404_5613_1_539 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_234

@[reducible] noncomputable def ec60404_5613_1_543 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_216

@[reducible] noncomputable def ec60404_5613_1_544 :
    Nat :=
  ec60404_5613_1_359 ec60404_5613_1_399

@[reducible] noncomputable def ec60404_5613_1_545 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_261

@[reducible] noncomputable def ec60404_5613_1_546 :
    Nat :=
  Nat.add ec60404_5613_1_403 ec60404_5613_1_351

@[reducible] noncomputable def ec60404_5613_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_536

@[reducible] noncomputable def ec60404_5613_1_548 :
    Nat :=
  Nat.add ec60404_5613_1_397 ec60404_5613_1_335

@[reducible] noncomputable def ec60404_5613_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_532

@[reducible] noncomputable def ec60404_5613_1_550 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_216

@[reducible] noncomputable def ec60404_5613_1_551 :
    Nat :=
  Nat.add ec60404_5613_1_333 ec60404_5613_1_404

@[reducible] noncomputable def ec60404_5613_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_529

@[reducible] noncomputable def ec60404_5613_1_553 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_261

@[reducible] noncomputable def ec60404_5613_1_555 :
    Nat :=
  Nat.add ec60404_5613_1_342 ec60404_5613_1_391

@[reducible] noncomputable def ec60404_5613_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_537

@[reducible] noncomputable def ec60404_5613_1_558 :
    Nat :=
  ec60404_5613_1_35 ec60404_5613_1_538

@[reducible] noncomputable def ec60404_5613_1_560 :
    Nat :=
  Nat.add ec60404_5613_1_322 ec60404_5613_1_416

@[reducible] noncomputable def ec60404_5613_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_556

@[reducible] noncomputable def ec60404_5613_1_562 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_549

@[reducible] noncomputable def ec60404_5613_1_563 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_291

@[reducible] noncomputable def ec60404_5613_1_564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_547

@[reducible] noncomputable def ec60404_5613_1_565 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_344

@[reducible] noncomputable def ec60404_5613_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_552

@[reducible] noncomputable def ec60404_5613_1_568 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_344

@[reducible] noncomputable def ec60404_5613_1_569 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_5613_1_553

@[reducible] noncomputable def ec60404_5613_1_570 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_22) :=
  fun (d : Nat) ↦ ec60404_5613_1_79 ec60404_5613_1_127 (ec60404_5613_1_461 d)

@[reducible] noncomputable def ec60404_5613_1_571 :
    Nat :=
  Nat.mul (nat_lit 44) ec60404_5613_1_545

@[reducible] noncomputable def ec60404_5613_1_572 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_291

@[reducible] noncomputable def ec60404_5613_1_573 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (d : Nat) ↦ ec60404_5613_1_74 ec60404_5613_1_127 (ec60404_5613_1_458 d)

@[reducible] noncomputable def ec60404_5613_1_574 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_48) :=
  fun (d : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_48 (ec60404_5613_1_401 d) ec60404_5613_1_315

@[reducible] noncomputable def ec60404_5613_1_575 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (d : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_401 d) ec60404_5613_1_309

@[reducible] noncomputable def ec60404_5613_1_576 :
    Nat :=
  ec60404_5613_1_35 ec60404_5613_1_551

@[reducible] noncomputable def ec60404_5613_1_577 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec60404_5613_1_548

@[reducible] noncomputable def ec60404_5613_1_578 :
    Nat :=
  Nat.add ec60404_5613_1_437 ec60404_5613_1_332

@[reducible] noncomputable def ec60404_5613_1_579 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_561

@[reducible] noncomputable def ec60404_5613_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_567

@[reducible] noncomputable def ec60404_5613_1_582 :
    Nat :=
  Nat.add ec60404_5613_1_503 ec60404_5613_1_196

@[reducible] noncomputable def ec60404_5613_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_5613_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_5613_1_31 ec60404_5613_1_426 ec60404_5613_1_292

@[reducible] noncomputable def ec60404_5613_1_584 :
    Nat :=
  Nat.add ec60404_5613_1_485 ec60404_5613_1_308

@[reducible] noncomputable def ec60404_5613_1_585 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_331

@[reducible] noncomputable def ec60404_5613_1_586 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_373

@[reducible] noncomputable def ec60404_5613_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_564

@[reducible] noncomputable def ec60404_5613_1_588 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_331

@[reducible] noncomputable def ec60404_5613_1_589 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (d : Nat) ↦ ec60404_5613_1_278 d ec60404_5613_1_489

@[reducible] noncomputable def ec60404_5613_1_590 :
    Nat :=
  Nat.add ec60404_5613_1_498 ec60404_5613_1_196

@[reducible] noncomputable def ec60404_5613_1_591 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_373

@[reducible] noncomputable def ec60404_5613_1_592 :
    Nat :=
  Nat.add ec60404_5613_1_439 ec60404_5613_1_332

@[reducible] noncomputable def ec60404_5613_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_562

@[reducible] noncomputable def ec60404_5613_1_594 :
    Nat :=
  Nat.add ec60404_5613_1_508 ec60404_5613_1_241

@[reducible] noncomputable def ec60404_5613_1_595 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  ec60404_5613_1_74 ec60404_5613_1_426 ec60404_5613_1_309

@[reducible] noncomputable def ec60404_5613_1_596 :
    Nat :=
  Nat.add ec60404_5613_1_479 ec60404_5613_1_308

@[reducible] noncomputable def ec60404_5613_1_597 :
    Nat :=
  ec60404_5613_1_364 ec60404_5613_1_442

@[reducible] noncomputable def ec60404_5613_1_598 :
    Nat :=
  ec60404_5613_1_320 ec60404_5613_1_487

@[reducible] noncomputable def ec60404_5613_1_599 :
    Nat :=
  ec60404_5613_1_253 ec60404_5613_1_502

@[reducible] noncomputable def ec60404_5613_1_600 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (i : Nat) ↦ ec60404_5613_1_337 (ec60404_5613_1_490 i)

@[reducible] noncomputable def ec60404_5613_1_601 :
    Nat :=
  ec60404_5613_1_429 ec60404_5613_1_406

@[reducible] noncomputable def ec60404_5613_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_593

@[reducible] noncomputable def ec60404_5613_1_603 :
    Nat :=
  ec60404_5613_1_432 ec60404_5613_1_406

@[reducible] noncomputable def ec60404_5613_1_604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_5613_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec60404_5613_1_12 ec60404_5613_1_445 ec60404_5613_1_295

@[reducible] noncomputable def ec60404_5613_1_605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_587

@[reducible] noncomputable def ec60404_5613_1_606 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_374

@[reducible] noncomputable def ec60404_5613_1_607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_5613_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec60404_5613_1_43 ec60404_5613_1_445 ec60404_5613_1_313

@[reducible] noncomputable def ec60404_5613_1_608 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_5613_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec60404_5613_1_51 ec60404_5613_1_445 ec60404_5613_1_285

@[reducible] noncomputable def ec60404_5613_1_609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_579

@[reducible] noncomputable def ec60404_5613_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_26 ec60404_5613_1_445 ec60404_5613_1_290

@[reducible] noncomputable def ec60404_5613_1_612 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (K : Nat) ↦ ec60404_5613_1_337 (ec60404_5613_1_492 K)

@[reducible] noncomputable def ec60404_5613_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_581

@[reducible] noncomputable def ec60404_5613_1_614 :
    Nat :=
  Nat.add ec60404_5613_1_585 (nat_lit 0)

@[reducible] noncomputable def ec60404_5613_1_615 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_374

@[reducible] noncomputable def ec60404_5613_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_613

@[reducible] noncomputable def ec60404_5613_1_617 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_601

@[reducible] noncomputable def ec60404_5613_1_618 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_5613_1_606

@[reducible] noncomputable def ec60404_5613_1_619 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_398

@[reducible] noncomputable def ec60404_5613_1_620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_605

@[reducible] noncomputable def ec60404_5613_1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_609

@[reducible] noncomputable def ec60404_5613_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_602

@[reducible] noncomputable def ec60404_5613_1_623 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_398

@[reducible] noncomputable def ec60404_5613_1_624 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_622

@[reducible] noncomputable def ec60404_5613_1_625 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_622

@[reducible] noncomputable def ec60404_5613_1_626 :
    Nat :=
  ec60404_5613_1_40 ec60404_5613_1_614

@[reducible] noncomputable def ec60404_5613_1_627 :
    Nat :=
  ec60404_5613_1_459 ec60404_5613_1_419

@[reducible] noncomputable def ec60404_5613_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_621

@[reducible] noncomputable def ec60404_5613_1_629 :
    Nat :=
  ec60404_5613_1_625 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_620

@[reducible] noncomputable def ec60404_5613_1_631 :
    Nat :=
  ec60404_5613_1_457 ec60404_5613_1_419

@[reducible] noncomputable def ec60404_5613_1_632 :
    Nat :=
  ec60404_5613_1_624 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_616

@[reducible] noncomputable def ec60404_5613_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_5613_1_165 ec60404_5613_1_595

@[reducible] noncomputable def ec60404_5613_1_638 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_38

@[reducible] noncomputable def ec60404_5613_1_639 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_5613_1_632

@[reducible] noncomputable def ec60404_5613_1_640 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_630

@[reducible] noncomputable def ec60404_5613_1_641 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_38

@[reducible] noncomputable def ec60404_5613_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_628

@[reducible] noncomputable def ec60404_5613_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_633

@[reducible] noncomputable def ec60404_5613_1_644 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_629

@[reducible] noncomputable def ec60404_5613_1_645 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_629

@[reducible] noncomputable def ec60404_5613_1_646 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_5613_1_629

@[reducible] noncomputable def ec60404_5613_1_647 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_94) :=
  fun (d : Nat) ↦ ec60404_5613_1_167 (ec60404_5613_1_53 d) (ec60404_5613_1_570 d)

@[reducible] noncomputable def ec60404_5613_1_649 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607

@[reducible] noncomputable def ec60404_5613_1_651 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (d : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_401 d) (ec60404_5613_1_428 d)

@[reducible] noncomputable def ec60404_5613_1_657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608

@[reducible] noncomputable def ec60404_5613_1_661 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_589 d)

@[reducible] noncomputable def ec60404_5613_1_662 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604

@[reducible] noncomputable def ec60404_5613_1_663 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (d : Nat) ↦ ec60404_5613_1_278 d (ec60404_5613_1_573 d)

@[reducible] noncomputable def ec60404_5613_1_667 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (d : Nat) ↦ ec60404_5613_1_278 d (ec60404_5613_1_575 d)

@[reducible] noncomputable def ec60404_5613_1_668 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_77

@[reducible] noncomputable def ec60404_5613_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_640

@[reducible] noncomputable def ec60404_5613_1_675 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_77

@[reducible] noncomputable def ec60404_5613_1_676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_642

@[reducible] noncomputable def ec60404_5613_1_678 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_643

@[reducible] noncomputable def ec60404_5613_1_680 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1679636954632967484429090797649919)) ec60404_5613_1_644

@[reducible] noncomputable def ec60404_5613_1_681 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_5613_1_675

@[reducible] noncomputable def ec60404_5613_1_682 :
    Nat :=
  Nat.add ec60404_5613_1_544 ec60404_5613_1_370

@[reducible] noncomputable def ec60404_5613_1_683 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_132

@[reducible] noncomputable def ec60404_5613_1_685 :
    Nat :=
  ec60404_5613_1_326 ec60404_5613_1_578

@[reducible] noncomputable def ec60404_5613_1_686 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_668

@[reducible] noncomputable def ec60404_5613_1_687 :
    Nat :=
  ec60404_5613_1_326 ec60404_5613_1_599

@[reducible] noncomputable def ec60404_5613_1_688 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_676

@[reducible] noncomputable def ec60404_5613_1_689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_678

@[reducible] noncomputable def ec60404_5613_1_690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_669

@[reducible] noncomputable def ec60404_5613_1_691 :
    Nat :=
  ec60404_5613_1_326 ec60404_5613_1_584

@[reducible] noncomputable def ec60404_5613_1_692 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_132

@[reducible] noncomputable def ec60404_5613_1_693 :
    Nat :=
  Nat.add ec60404_5613_1_301 ec60404_5613_1_590

@[reducible] noncomputable def ec60404_5613_1_694 :
    Nat :=
  Nat.add ec60404_5613_1_528 ec60404_5613_1_390

@[reducible] noncomputable def ec60404_5613_1_695 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (i : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i)

@[reducible] noncomputable def ec60404_5613_1_696 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (K : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_417 K) (ec60404_5613_1_460 K)

@[reducible] noncomputable def ec60404_5613_1_697 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (K : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_52 K) (ec60404_5613_1_612 K)

@[reducible] noncomputable def ec60404_5613_1_698 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (i : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_54 i) (ec60404_5613_1_600 i)

@[reducible] noncomputable def ec60404_5613_1_699 :
    Nat :=
  ec60404_5613_1_360 ec60404_5613_1_592

@[reducible] noncomputable def ec60404_5613_1_700 :
    Nat :=
  Nat.add ec60404_5613_1_558 ec60404_5613_1_388

@[reducible] noncomputable def ec60404_5613_1_701 :
    Nat :=
  Nat.add ec60404_5613_1_506 ec60404_5613_1_463

@[reducible] noncomputable def ec60404_5613_1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_690

@[reducible] noncomputable def ec60404_5613_1_703 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_224

@[reducible] noncomputable def ec60404_5613_1_704 :
    Nat :=
  ec60404_5613_1_360 ec60404_5613_1_582

@[reducible] noncomputable def ec60404_5613_1_705 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_224

@[reducible] noncomputable def ec60404_5613_1_706 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_689

@[reducible] noncomputable def ec60404_5613_1_707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_688

@[reducible] noncomputable def ec60404_5613_1_708 :
    Nat :=
  Nat.add ec60404_5613_1_410 ec60404_5613_1_546

@[reducible] noncomputable def ec60404_5613_1_709 :
    Nat :=
  ec60404_5613_1_387 ec60404_5613_1_596

@[reducible] noncomputable def ec60404_5613_1_710 :
    Nat :=
  Nat.add ec60404_5613_1_576 ec60404_5613_1_386

@[reducible] noncomputable def ec60404_5613_1_711 :
    Nat :=
  ec60404_5613_1_387 ec60404_5613_1_597

@[reducible] noncomputable def ec60404_5613_1_712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_707

@[reducible] noncomputable def ec60404_5613_1_713 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_706

@[reducible] noncomputable def ec60404_5613_1_714 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_303

@[reducible] noncomputable def ec60404_5613_1_715 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_702

@[reducible] noncomputable def ec60404_5613_1_716 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_303

@[reducible] noncomputable def ec60404_5613_1_717 :
    Nat :=
  Nat.add ec60404_5613_1_518 ec60404_5613_1_469

@[reducible] noncomputable def ec60404_5613_1_718 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_5613_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_5613_1_88 ec60404_5613_1_445 ec60404_5613_1_493

@[reducible] noncomputable def ec60404_5613_1_719 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec60404_5613_1_103) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec60404_5613_1_103 ec60404_5613_1_445 ec60404_5613_1_495

@[reducible] noncomputable def ec60404_5613_1_720 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_667 d)

@[reducible] noncomputable def ec60404_5613_1_721 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_715

@[reducible] noncomputable def ec60404_5613_1_723 :
    Nat :=
  Nat.add ec60404_5613_1_468 ec60404_5613_1_533

@[reducible] noncomputable def ec60404_5613_1_727 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_663 d)

@[reducible] noncomputable def ec60404_5613_1_733 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec60404_5613_1_188 (ec60404_5613_1_647 d)

@[reducible] noncomputable def ec60404_5613_1_735 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_330

@[reducible] noncomputable def ec60404_5613_1_737 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_713

@[reducible] noncomputable def ec60404_5613_1_738 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_330

@[reducible] noncomputable def ec60404_5613_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_712

@[reducible] noncomputable def ec60404_5613_1_743 :
    Nat :=
  Nat.add ec60404_5613_1_411 ec60404_5613_1_577

@[reducible] noncomputable def ec60404_5613_1_744 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_651 d)

@[reducible] noncomputable def ec60404_5613_1_747 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_721

@[reducible] noncomputable def ec60404_5613_1_750 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_721

@[reducible] noncomputable def ec60404_5613_1_755 :
    Nat :=
  Nat.add ec60404_5613_1_515 ec60404_5613_1_521

@[reducible] noncomputable def ec60404_5613_1_757 :
    Nat :=
  Nat.add ec60404_5613_1_539 ec60404_5613_1_499

@[reducible] noncomputable def ec60404_5613_1_758 :
    Nat :=
  Nat.add ec60404_5613_1_553 ec60404_5613_1_466

@[reducible] noncomputable def ec60404_5613_1_759 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_376

@[reducible] noncomputable def ec60404_5613_1_760 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_739

@[reducible] noncomputable def ec60404_5613_1_761 :
    Nat :=
  ec60404_5613_1_750 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_762 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_376

@[reducible] noncomputable def ec60404_5613_1_763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_737

@[reducible] noncomputable def ec60404_5613_1_764 :
    Nat :=
  ec60404_5613_1_747 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_765 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_759

@[reducible] noncomputable def ec60404_5613_1_768 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_696 K)

@[reducible] noncomputable def ec60404_5613_1_769 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_48

@[reducible] noncomputable def ec60404_5613_1_770 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_763

@[reducible] noncomputable def ec60404_5613_1_771 :
    Nat :=
  Nat.add ec60404_5613_1_509 ec60404_5613_1_543

@[reducible] noncomputable def ec60404_5613_1_774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_760

@[reducible] noncomputable def ec60404_5613_1_777 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_48

@[reducible] noncomputable def ec60404_5613_1_779 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_697 K)

@[reducible] noncomputable def ec60404_5613_1_783 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_695 i)

@[reducible] noncomputable def ec60404_5613_1_784 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_698 i)

@[reducible] noncomputable def ec60404_5613_1_785 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_393

@[reducible] noncomputable def ec60404_5613_1_786 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_761

@[reducible] noncomputable def ec60404_5613_1_789 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_761

@[reducible] noncomputable def ec60404_5613_1_790 :
    Nat :=
  Nat.mul (nat_lit 54) ec60404_5613_1_762

@[reducible] noncomputable def ec60404_5613_1_793 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_5613_1_764

@[reducible] noncomputable def ec60404_5613_1_794 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_393

@[reducible] noncomputable def ec60404_5613_1_797 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_5613_1_761

@[reducible] noncomputable def ec60404_5613_1_806 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_420

@[reducible] noncomputable def ec60404_5613_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_770

@[reducible] noncomputable def ec60404_5613_1_808 :
    Nat :=
  Nat.add ec60404_5613_1_571 ec60404_5613_1_501

@[reducible] noncomputable def ec60404_5613_1_810 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_769

@[reducible] noncomputable def ec60404_5613_1_811 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_66

@[reducible] noncomputable def ec60404_5613_1_812 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_785

@[reducible] noncomputable def ec60404_5613_1_813 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_66

@[reducible] noncomputable def ec60404_5613_1_814 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_420

@[reducible] noncomputable def ec60404_5613_1_815 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_774

@[reducible] noncomputable def ec60404_5613_1_816 :
    Nat :=
  ec60404_5613_1_40 ec60404_5613_1_771

@[reducible] noncomputable def ec60404_5613_1_817 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2667813756660157551238619484820926916198399)) ec60404_5613_1_786

@[reducible] noncomputable def ec60404_5613_1_818 :
    Nat :=
  ec60404_5613_1_360 ec60404_5613_1_687

@[reducible] noncomputable def ec60404_5613_1_819 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_814

@[reducible] noncomputable def ec60404_5613_1_820 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_168

@[reducible] noncomputable def ec60404_5613_1_821 :
    Nat :=
  Nat.add ec60404_5613_1_464 ec60404_5613_1_603

@[reducible] noncomputable def ec60404_5613_1_822 :
    Nat :=
  Nat.add ec60404_5613_1_512 ec60404_5613_1_591

@[reducible] noncomputable def ec60404_5613_1_823 :
    Nat :=
  Nat.add ec60404_5613_1_516 ec60404_5613_1_569

@[reducible] noncomputable def ec60404_5613_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_807

@[reducible] noncomputable def ec60404_5613_1_825 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_815

@[reducible] noncomputable def ec60404_5613_1_826 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_168

@[reducible] noncomputable def ec60404_5613_1_827 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_443

@[reducible] noncomputable def ec60404_5613_1_828 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_443

@[reducible] noncomputable def ec60404_5613_1_829 :
    Nat :=
  ec60404_5613_1_50 ec60404_5613_1_808

@[reducible] noncomputable def ec60404_5613_1_830 :
    Nat :=
  Nat.add ec60404_5613_1_534 ec60404_5613_1_563

@[reducible] noncomputable def ec60404_5613_1_831 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_820

@[reducible] noncomputable def ec60404_5613_1_832 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_225

@[reducible] noncomputable def ec60404_5613_1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_824

@[reducible] noncomputable def ec60404_5613_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_825

@[reducible] noncomputable def ec60404_5613_1_835 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_478

@[reducible] noncomputable def ec60404_5613_1_836 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_225

@[reducible] noncomputable def ec60404_5613_1_837 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_5613_1_826

@[reducible] noncomputable def ec60404_5613_1_838 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_5613_1_826

@[reducible] noncomputable def ec60404_5613_1_839 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_478

@[reducible] noncomputable def ec60404_5613_1_840 :
    Nat :=
  Nat.add ec60404_5613_1_517 ec60404_5613_1_586

@[reducible] noncomputable def ec60404_5613_1_841 :
    Nat :=
  ec60404_5613_1_326 ec60404_5613_1_711

@[reducible] noncomputable def ec60404_5613_1_842 :
    Nat :=
  ec60404_5613_1_50 ec60404_5613_1_823

@[reducible] noncomputable def ec60404_5613_1_843 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799)) ec60404_5613_1_821

@[reducible] noncomputable def ec60404_5613_1_844 :
    Nat :=
  Nat.add ec60404_5613_1_623 ec60404_5613_1_510

@[reducible] noncomputable def ec60404_5613_1_845 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_263

@[reducible] noncomputable def ec60404_5613_1_846 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_839

@[reducible] noncomputable def ec60404_5613_1_847 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_836

@[reducible] noncomputable def ec60404_5613_1_848 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_504

@[reducible] noncomputable def ec60404_5613_1_849 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_504

@[reducible] noncomputable def ec60404_5613_1_850 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_263

@[reducible] noncomputable def ec60404_5613_1_851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_833

@[reducible] noncomputable def ec60404_5613_1_852 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_834

@[reducible] noncomputable def ec60404_5613_1_853 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_519

@[reducible] noncomputable def ec60404_5613_1_854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_851

@[reducible] noncomputable def ec60404_5613_1_855 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_845

@[reducible] noncomputable def ec60404_5613_1_856 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_519

@[reducible] noncomputable def ec60404_5613_1_857 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_350

@[reducible] noncomputable def ec60404_5613_1_858 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_350

@[reducible] noncomputable def ec60404_5613_1_859 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_852

@[reducible] noncomputable def ec60404_5613_1_860 :
    Nat :=
  Nat.add ec60404_5613_1_627 ec60404_5613_1_510

@[reducible] noncomputable def ec60404_5613_1_861 :
    Nat :=
  Nat.add ec60404_5613_1_618 ec60404_5613_1_524

@[reducible] noncomputable def ec60404_5613_1_864 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_859

@[reducible] noncomputable def ec60404_5613_1_865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_854

@[reducible] noncomputable def ec60404_5613_1_866 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_377

@[reducible] noncomputable def ec60404_5613_1_867 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_532

@[reducible] noncomputable def ec60404_5613_1_868 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_532

@[reducible] noncomputable def ec60404_5613_1_869 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_858

@[reducible] noncomputable def ec60404_5613_1_870 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_377

@[reducible] noncomputable def ec60404_5613_1_871 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_856

@[reducible] noncomputable def ec60404_5613_1_879 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 687194767359)) ec60404_5613_1_855

@[reducible] noncomputable def ec60404_5613_1_880 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_549

@[reducible] noncomputable def ec60404_5613_1_881 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_407

@[reducible] noncomputable def ec60404_5613_1_882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_865

@[reducible] noncomputable def ec60404_5613_1_883 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_864

@[reducible] noncomputable def ec60404_5613_1_885 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_407

@[reducible] noncomputable def ec60404_5613_1_887 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_562

@[reducible] noncomputable def ec60404_5613_1_888 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_881

@[reducible] noncomputable def ec60404_5613_1_889 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_562

@[reducible] noncomputable def ec60404_5613_1_890 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_5613_1_34) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_82 (ec60404_5613_1_862 i K d B)

@[reducible] noncomputable def ec60404_5613_1_891 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_415

@[reducible] noncomputable def ec60404_5613_1_892 :
    Nat :=
  Nat.add ec60404_5613_1_588 ec60404_5613_1_615

@[reducible] noncomputable def ec60404_5613_1_893 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_882

@[reducible] noncomputable def ec60404_5613_1_894 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_883

@[reducible] noncomputable def ec60404_5613_1_895 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_415

@[reducible] noncomputable def ec60404_5613_1_896 :
    Nat :=
  Nat.add ec60404_5613_1_522 ec60404_5613_1_694

@[reducible] noncomputable def ec60404_5613_1_897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_894

@[reducible] noncomputable def ec60404_5613_1_898 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_593

@[reducible] noncomputable def ec60404_5613_1_899 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_893

@[reducible] noncomputable def ec60404_5613_1_900 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_440

@[reducible] noncomputable def ec60404_5613_1_901 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_593

@[reducible] noncomputable def ec60404_5613_1_903 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_440

@[reducible] noncomputable def ec60404_5613_1_905 :
    Nat :=
  ec60404_5613_1_624 ec60404_5613_1_602

@[reducible] noncomputable def ec60404_5613_1_906 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_475

@[reducible] noncomputable def ec60404_5613_1_907 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_475

@[reducible] noncomputable def ec60404_5613_1_908 :
    Nat :=
  ec60404_5613_1_625 ec60404_5613_1_602

@[reducible] noncomputable def ec60404_5613_1_909 :
    Nat :=
  Nat.add ec60404_5613_1_530 ec60404_5613_1_682

@[reducible] noncomputable def ec60404_5613_1_910 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_897

@[reducible] noncomputable def ec60404_5613_1_911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_899

@[reducible] noncomputable def ec60404_5613_1_912 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911

@[reducible] noncomputable def ec60404_5613_1_913 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911

@[reducible] noncomputable def ec60404_5613_1_914 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_505

@[reducible] noncomputable def ec60404_5613_1_915 :
    Nat :=
  ec60404_5613_1_913 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_916 :
    Nat :=
  Nat.mul (nat_lit 44) ec60404_5613_1_907

@[reducible] noncomputable def ec60404_5613_1_917 :
    Nat :=
  ec60404_5613_1_912 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_918 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_505

@[reducible] noncomputable def ec60404_5613_1_919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_910

@[reducible] noncomputable def ec60404_5613_1_920 :
    Nat :=
  Nat.mul (nat_lit 54) ec60404_5613_1_907

@[reducible] noncomputable def ec60404_5613_1_921 :
    Nat :=
  Nat.add ec60404_5613_1_619 ec60404_5613_1_631

@[reducible] noncomputable def ec60404_5613_1_922 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_917

@[reducible] noncomputable def ec60404_5613_1_923 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_520

@[reducible] noncomputable def ec60404_5613_1_924 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_917

@[reducible] noncomputable def ec60404_5613_1_925 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_19

@[reducible] noncomputable def ec60404_5613_1_926 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_520

@[reducible] noncomputable def ec60404_5613_1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_919

@[reducible] noncomputable def ec60404_5613_1_928 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_5613_1_915

@[reducible] noncomputable def ec60404_5613_1_929 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_19

@[reducible] noncomputable def ec60404_5613_1_930 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_5613_1_917

@[reducible] noncomputable def ec60404_5613_1_931 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_918

@[reducible] noncomputable def ec60404_5613_1_933 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_95

@[reducible] noncomputable def ec60404_5613_1_934 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_536

@[reducible] noncomputable def ec60404_5613_1_935 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_925

@[reducible] noncomputable def ec60404_5613_1_936 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_95

@[reducible] noncomputable def ec60404_5613_1_937 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_923

@[reducible] noncomputable def ec60404_5613_1_938 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_536

@[reducible] noncomputable def ec60404_5613_1_939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_927

@[reducible] noncomputable def ec60404_5613_1_940 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 111809996877132163885887804841181966148697455260540107675627746495493570559)) ec60404_5613_1_924

@[reducible] noncomputable def ec60404_5613_1_941 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_5613_1_34) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_890 i K d B ec60404_5613_1_269

@[reducible] noncomputable def ec60404_5613_1_942 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_146

@[reducible] noncomputable def ec60404_5613_1_943 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_146

@[reducible] noncomputable def ec60404_5613_1_945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_939

@[reducible] noncomputable def ec60404_5613_1_946 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_5613_1_933

@[reducible] noncomputable def ec60404_5613_1_947 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_547

@[reducible] noncomputable def ec60404_5613_1_948 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_547

@[reducible] noncomputable def ec60404_5613_1_952 :
    Nat :=
  ec60404_5613_1_10 ec60404_5613_1_935

@[reducible] noncomputable def ec60404_5613_1_953 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_564

@[reducible] noncomputable def ec60404_5613_1_954 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_5613_1_942

@[reducible] noncomputable def ec60404_5613_1_957 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_564

@[reducible] noncomputable def ec60404_5613_1_959 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_945

@[reducible] noncomputable def ec60404_5613_1_962 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_242

@[reducible] noncomputable def ec60404_5613_1_963 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_242

@[reducible] noncomputable def ec60404_5613_1_964 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_943

@[reducible] noncomputable def ec60404_5613_1_966 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_299

@[reducible] noncomputable def ec60404_5613_1_967 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_587

@[reducible] noncomputable def ec60404_5613_1_968 :
    Nat :=
  Nat.add ec60404_5613_1_568 ec60404_5613_1_757

@[reducible] noncomputable def ec60404_5613_1_969 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_587

@[reducible] noncomputable def ec60404_5613_1_970 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_959

@[reducible] noncomputable def ec60404_5613_1_971 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_299

@[reducible] noncomputable def ec60404_5613_1_972 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_963

@[reducible] noncomputable def ec60404_5613_1_973 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_7 (ec60404_5613_1_944 i K d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_5613_1_975 :
    Nat :=
  Nat.add ec60404_5613_1_686 ec60404_5613_1_646

@[reducible] noncomputable def ec60404_5613_1_976 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_339

@[reducible] noncomputable def ec60404_5613_1_977 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_970

@[reducible] noncomputable def ec60404_5613_1_978 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_136 (ec60404_5613_1_941 i K d B)

@[reducible] noncomputable def ec60404_5613_1_979 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_605

@[reducible] noncomputable def ec60404_5613_1_980 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_339

@[reducible] noncomputable def ec60404_5613_1_982 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_966

@[reducible] noncomputable def ec60404_5613_1_985 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_605

@[reducible] noncomputable def ec60404_5613_1_986 :
    Nat :=
  ec60404_5613_1_50 ec60404_5613_1_968

@[reducible] noncomputable def ec60404_5613_1_987 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_367

@[reducible] noncomputable def ec60404_5613_1_988 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_620

@[reducible] noncomputable def ec60404_5613_1_990 :
    Nat :=
  Nat.add ec60404_5613_1_531 ec60404_5613_1_840

@[reducible] noncomputable def ec60404_5613_1_991 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_977

@[reducible] noncomputable def ec60404_5613_1_992 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_620

@[reducible] noncomputable def ec60404_5613_1_993 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_367

@[reducible] noncomputable def ec60404_5613_1_994 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991

@[reducible] noncomputable def ec60404_5613_1_995 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143)) ec60404_5613_1_975

@[reducible] noncomputable def ec60404_5613_1_996 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991

@[reducible] noncomputable def ec60404_5613_1_997 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_630

@[reducible] noncomputable def ec60404_5613_1_998 :
    Nat :=
  Nat.add ec60404_5613_1_617 ec60404_5613_1_758

@[reducible] noncomputable def ec60404_5613_1_1000 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_396

@[reducible] noncomputable def ec60404_5613_1_1001 :
    Nat :=
  ec60404_5613_1_996 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_1002 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_396

@[reducible] noncomputable def ec60404_5613_1_1003 :
    Nat :=
  ec60404_5613_1_994 (nat_lit 1)

@[reducible] noncomputable def ec60404_5613_1_1004 :
    Nat :=
  Nat.add ec60404_5613_1_822 ec60404_5613_1_565

@[reducible] noncomputable def ec60404_5613_1_1005 :
    Nat :=
  ec60404_5613_1_50 ec60404_5613_1_990

@[reducible] noncomputable def ec60404_5613_1_1006 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_14

@[reducible] noncomputable def ec60404_5613_1_1007 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_418

@[reducible] noncomputable def ec60404_5613_1_1008 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_5613_1_1003

@[reducible] noncomputable def ec60404_5613_1_1009 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_640

@[reducible] noncomputable def ec60404_5613_1_1010 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_5613_1_1001

@[reducible] noncomputable def ec60404_5613_1_1011 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_418

@[reducible] noncomputable def ec60404_5613_1_1012 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_1003

@[reducible] noncomputable def ec60404_5613_1_1013 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_1003

@[reducible] noncomputable def ec60404_5613_1_1014 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_14

@[reducible] noncomputable def ec60404_5613_1_1015 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_640

@[reducible] noncomputable def ec60404_5613_1_1016 :
    Nat :=
  ec60404_5613_1_50 ec60404_5613_1_1004

@[reducible] noncomputable def ec60404_5613_1_1017 :
    Nat :=
  ec60404_5613_1_50 ec60404_5613_1_998

@[reducible] noncomputable def ec60404_5613_1_1019 :
    Nat :=
  ec60404_5613_1_765 ec60404_5613_1_645

@[reducible] noncomputable def ec60404_5613_1_1020 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_448

@[reducible] noncomputable def ec60404_5613_1_1021 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_62

@[reducible] noncomputable def ec60404_5613_1_1022 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_62

@[reducible] noncomputable def ec60404_5613_1_1023 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_669

@[reducible] noncomputable def ec60404_5613_1_1024 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_669

@[reducible] noncomputable def ec60404_5613_1_1025 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_448

@[reducible] noncomputable def ec60404_5613_1_1026 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_5613_1_1014

@[reducible] noncomputable def ec60404_5613_1_1027 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1009

@[reducible] noncomputable def ec60404_5613_1_1028 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_1021

@[reducible] noncomputable def ec60404_5613_1_1029 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49653613166503591307815581519760946238005707824823145595079)) ec60404_5613_1_1013

@[reducible] noncomputable def ec60404_5613_1_1030 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_5613_1_1022

@[reducible] noncomputable def ec60404_5613_1_1031 :
    Nat :=
  Nat.add ec60404_5613_1_639 ec60404_5613_1_794

@[reducible] noncomputable def ec60404_5613_1_1032 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_135

@[reducible] noncomputable def ec60404_5613_1_1033 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_5613_1_34) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_82 (ec60404_5613_1_944 i K d) ec60404_5613_1_269

@[reducible] noncomputable def ec60404_5613_1_1035 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_135

@[reducible] noncomputable def ec60404_5613_1_1036 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_690

@[reducible] noncomputable def ec60404_5613_1_1037 :
    Nat :=
  Nat.add ec60404_5613_1_703 ec60404_5613_1_714

@[reducible] noncomputable def ec60404_5613_1_1038 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_480

@[reducible] noncomputable def ec60404_5613_1_1039 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_690

@[reducible] noncomputable def ec60404_5613_1_1040 :
    Nat :=
  Nat.mul (nat_lit 54) ec60404_5613_1_1020

@[reducible] noncomputable def ec60404_5613_1_1041 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_480

@[reducible] noncomputable def ec60404_5613_1_1042 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1038

@[reducible] noncomputable def ec60404_5613_1_1043 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_211

@[reducible] noncomputable def ec60404_5613_1_1044 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_211

@[reducible] noncomputable def ec60404_5613_1_1045 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_5613_1_1032

@[reducible] noncomputable def ec60404_5613_1_1046 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_5613_1_1035

@[reducible] noncomputable def ec60404_5613_1_1047 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_702

@[reducible] noncomputable def ec60404_5613_1_1048 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_702

@[reducible] noncomputable def ec60404_5613_1_1049 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_513

@[reducible] noncomputable def ec60404_5613_1_1050 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_513

@[reducible] noncomputable def ec60404_5613_1_1051 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 91053301759999)) ec60404_5613_1_1031

@[reducible] noncomputable def ec60404_5613_1_1052 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2576980377799)) ec60404_5613_1_1030

@[reducible] noncomputable def ec60404_5613_1_1053 :
    Nat :=
  Nat.add ec60404_5613_1_550 ec60404_5613_1_892

@[reducible] noncomputable def ec60404_5613_1_1054 :
    Nat :=
  ec60404_5613_1_747 ec60404_5613_1_715

@[reducible] noncomputable def ec60404_5613_1_1055 :
    Nat :=
  Nat.add ec60404_5613_1_743 ec60404_5613_1_710

@[reducible] noncomputable def ec60404_5613_1_1056 :
    Nat :=
  Nat.add ec60404_5613_1_723 ec60404_5613_1_717

@[reducible] noncomputable def ec60404_5613_1_1057 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_273

@[reducible] noncomputable def ec60404_5613_1_1058 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1047

@[reducible] noncomputable def ec60404_5613_1_1059 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_273

@[reducible] noncomputable def ec60404_5613_1_1060 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_525

@[reducible] noncomputable def ec60404_5613_1_1061 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_525

@[reducible] noncomputable def ec60404_5613_1_1062 :
    Nat :=
  ec60404_5613_1_750 ec60404_5613_1_715

@[reducible] noncomputable def ec60404_5613_1_1063 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_354

@[reducible] noncomputable def ec60404_5613_1_1064 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_354

@[reducible] noncomputable def ec60404_5613_1_1065 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_529

@[reducible] noncomputable def ec60404_5613_1_1066 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1061

@[reducible] noncomputable def ec60404_5613_1_1067 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_529

@[reducible] noncomputable def ec60404_5613_1_1068 :
    Nat :=
  ec60404_5613_1_40 ec60404_5613_1_1053

@[reducible] noncomputable def ec60404_5613_1_1072 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) ↦ ec60404_5613_1_136 (ec60404_5613_1_1033 i K d)

@[reducible] noncomputable def ec60404_5613_1_1073 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_552

@[reducible] noncomputable def ec60404_5613_1_1074 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_382

@[reducible] noncomputable def ec60404_5613_1_1075 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_382

@[reducible] noncomputable def ec60404_5613_1_1076 :
    Nat :=
  Nat.add ec60404_5613_1_828 ec60404_5613_1_683

@[reducible] noncomputable def ec60404_5613_1_1077 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_552

@[reducible] noncomputable def ec60404_5613_1_1078 :
    Nat :=
  Nat.add ec60404_5613_1_738 ec60404_5613_1_759

@[reducible] noncomputable def ec60404_5613_1_1079 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_5613_1_85) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_141 (ec60404_5613_1_862 i K d B) ec60404_5613_1_583

@[reducible] noncomputable def ec60404_5613_1_1080 :
    Nat :=
  Nat.add ec60404_5613_1_638 ec60404_5613_1_853

@[reducible] noncomputable def ec60404_5613_1_1081 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_1073

@[reducible] noncomputable def ec60404_5613_1_1082 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_405

@[reducible] noncomputable def ec60404_5613_1_1083 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_567

@[reducible] noncomputable def ec60404_5613_1_1084 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_567

@[reducible] noncomputable def ec60404_5613_1_1085 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_405

@[reducible] noncomputable def ec60404_5613_1_1086 :
    Nat :=
  ec60404_5613_1_42 ec60404_5613_1_1078

@[reducible] noncomputable def ec60404_5613_1_1087 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1076

@[reducible] noncomputable def ec60404_5613_1_1088 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_581

@[reducible] noncomputable def ec60404_5613_1_1089 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_581

@[reducible] noncomputable def ec60404_5613_1_1090 :
    Nat :=
  Nat.mul (nat_lit 54) ec60404_5613_1_1085

@[reducible] noncomputable def ec60404_5613_1_1091 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_425

@[reducible] noncomputable def ec60404_5613_1_1092 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_425

@[reducible] noncomputable def ec60404_5613_1_1093 :
    Nat :=
  Nat.add ec60404_5613_1_701 ec60404_5613_1_842

@[reducible] noncomputable def ec60404_5613_1_1094 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1089

@[reducible] noncomputable def ec60404_5613_1_1095 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1091

@[reducible] noncomputable def ec60404_5613_1_1096 :
    Nat :=
  Nat.add ec60404_5613_1_777 ec60404_5613_1_789

@[reducible] noncomputable def ec60404_5613_1_1097 :
    Nat :=
  Nat.add ec60404_5613_1_819 ec60404_5613_1_735

@[reducible] noncomputable def ec60404_5613_1_1098 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_613

@[reducible] noncomputable def ec60404_5613_1_1099 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_613

@[reducible] noncomputable def ec60404_5613_1_1100 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_438

@[reducible] noncomputable def ec60404_5613_1_1101 :
    Nat :=
  Nat.add ec60404_5613_1_572 ec60404_5613_1_921

@[reducible] noncomputable def ec60404_5613_1_1102 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_438

@[reducible] noncomputable def ec60404_5613_1_1103 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_472

@[reducible] noncomputable def ec60404_5613_1_1104 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_616

@[reducible] noncomputable def ec60404_5613_1_1105 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_472

@[reducible] noncomputable def ec60404_5613_1_1106 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1098

@[reducible] noncomputable def ec60404_5613_1_1108 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_616

@[reducible] noncomputable def ec60404_5613_1_1109 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_1104

@[reducible] noncomputable def ec60404_5613_1_1110 :
    Nat :=
  ec60404_5613_1_46 ec60404_5613_1_1097

@[reducible] noncomputable def ec60404_5613_1_1112 :
    Nat :=
  Nat.add ec60404_5613_1_846 ec60404_5613_1_735

@[reducible] noncomputable def ec60404_5613_1_1113 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_633

@[reducible] noncomputable def ec60404_5613_1_1114 :
    Nat :=
  Nat.add ec60404_5613_1_986 ec60404_5613_1_514

@[reducible] noncomputable def ec60404_5613_1_1115 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_511

@[reducible] noncomputable def ec60404_5613_1_1117 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_511

@[reducible] noncomputable def ec60404_5613_1_1119 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_243 (ec60404_5613_1_1079 i K d B)

@[reducible] noncomputable def ec60404_5613_1_1120 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_633

@[reducible] noncomputable def ec60404_5613_1_1124 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_643

@[reducible] noncomputable def ec60404_5613_1_1125 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_523

@[reducible] noncomputable def ec60404_5613_1_1126 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_643

@[reducible] noncomputable def ec60404_5613_1_1127 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_523

@[reducible] noncomputable def ec60404_5613_1_1128 :
    Nat :=
  Nat.add ec60404_5613_1_831 ec60404_5613_1_797

@[reducible] noncomputable def ec60404_5613_1_1129 :
    Nat :=
  Nat.add ec60404_5613_1_806 ec60404_5613_1_827

@[reducible] noncomputable def ec60404_5613_1_1131 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_5613_1_1117

@[reducible] noncomputable def ec60404_5613_1_1132 :
    Nat :=
  ec60404_5613_1_46 ec60404_5613_1_1112

@[reducible] noncomputable def ec60404_5613_1_1133 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1126

@[reducible] noncomputable def ec60404_5613_1_1135 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_537

@[reducible] noncomputable def ec60404_5613_1_1136 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_537

@[reducible] noncomputable def ec60404_5613_1_1137 :
    Nat :=
  Nat.add ec60404_5613_1_871 ec60404_5613_1_735

@[reducible] noncomputable def ec60404_5613_1_1139 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_678

@[reducible] noncomputable def ec60404_5613_1_1141 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_678

@[reducible] noncomputable def ec60404_5613_1_1142 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1125899906842623)) ec60404_5613_1_1128

@[reducible] noncomputable def ec60404_5613_1_1143 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1136

@[reducible] noncomputable def ec60404_5613_1_1144 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_556

@[reducible] noncomputable def ec60404_5613_1_1145 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1141

@[reducible] noncomputable def ec60404_5613_1_1146 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_689

@[reducible] noncomputable def ec60404_5613_1_1147 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_556

@[reducible] noncomputable def ec60404_5613_1_1148 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_689

@[reducible] noncomputable def ec60404_5613_1_1149 :
    Nat :=
  Nat.add ec60404_5613_1_844 ec60404_5613_1_816

@[reducible] noncomputable def ec60404_5613_1_1150 :
    Nat :=
  ec60404_5613_1_46 ec60404_5613_1_1137

@[reducible] noncomputable def ec60404_5613_1_1151 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_561

@[reducible] noncomputable def ec60404_5613_1_1152 :
    Nat :=
  Nat.add ec60404_5613_1_790 ec60404_5613_1_867

@[reducible] noncomputable def ec60404_5613_1_1153 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_561

@[reducible] noncomputable def ec60404_5613_1_1154 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_706

@[reducible] noncomputable def ec60404_5613_1_1155 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_5613_1_85) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_141 (ec60404_5613_1_944 i K d) ec60404_5613_1_583

@[reducible] noncomputable def ec60404_5613_1_1156 :
    Nat :=
  Nat.add ec60404_5613_1_898 ec60404_5613_1_716

@[reducible] noncomputable def ec60404_5613_1_1157 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_706

@[reducible] noncomputable def ec60404_5613_1_1158 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1144

@[reducible] noncomputable def ec60404_5613_1_1159 :
    Nat → Nat :=
  Nat.add ec60404_5613_1_1153

@[reducible] noncomputable def ec60404_5613_1_1160 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_713

@[reducible] noncomputable def ec60404_5613_1_1161 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_579

@[reducible] noncomputable def ec60404_5613_1_1162 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_579

@[reducible] noncomputable def ec60404_5613_1_1163 :
    Nat :=
  Nat.add ec60404_5613_1_835 ec60404_5613_1_848

@[reducible] noncomputable def ec60404_5613_1_1164 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_713

@[reducible] noncomputable def ec60404_5613_1_1165 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1152

@[reducible] noncomputable def ec60404_5613_1_1166 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_609

@[reducible] noncomputable def ec60404_5613_1_1167 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_737

@[reducible] noncomputable def ec60404_5613_1_1168 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_609

@[reducible] noncomputable def ec60404_5613_1_1169 :
    Nat :=
  ec60404_5613_1_765 ec60404_5613_1_901

@[reducible] noncomputable def ec60404_5613_1_1170 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_737

@[reducible] noncomputable def ec60404_5613_1_1171 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_763

@[reducible] noncomputable def ec60404_5613_1_1172 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_763

@[reducible] noncomputable def ec60404_5613_1_1173 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_621

@[reducible] noncomputable def ec60404_5613_1_1174 :
    Nat :=
  Nat.add ec60404_5613_1_1170 (nat_lit 0)

@[reducible] noncomputable def ec60404_5613_1_1175 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1168

@[reducible] noncomputable def ec60404_5613_1_1176 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_621

@[reducible] noncomputable def ec60404_5613_1_1177 :
    Nat :=
  Nat.add ec60404_5613_1_857 ec60404_5613_1_850

@[reducible] noncomputable def ec60404_5613_1_1178 :
    Nat :=
  Nat.add ec60404_5613_1_810 ec60404_5613_1_891

@[reducible] noncomputable def ec60404_5613_1_1179 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1169

@[reducible] noncomputable def ec60404_5613_1_1180 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_770

@[reducible] noncomputable def ec60404_5613_1_1181 :
    Nat :=
  Nat.add ec60404_5613_1_906 ec60404_5613_1_789

@[reducible] noncomputable def ec60404_5613_1_1182 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_770

@[reducible] noncomputable def ec60404_5613_1_1183 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_5613_1_1172

@[reducible] noncomputable def ec60404_5613_1_1184 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_628

@[reducible] noncomputable def ec60404_5613_1_1185 :
    Nat :=
  Nat.add ec60404_5613_1_849 ec60404_5613_1_868

@[reducible] noncomputable def ec60404_5613_1_1186 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_628

@[reducible] noncomputable def ec60404_5613_1_1187 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1176

@[reducible] noncomputable def ec60404_5613_1_1188 :
    Nat :=
  Nat.add ec60404_5613_1_861 ec60404_5613_1_860

@[reducible] noncomputable def ec60404_5613_1_1189 :
    Nat :=
  ec60404_5613_1_45 ec60404_5613_1_1178

@[reducible] noncomputable def ec60404_5613_1_1193 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) ↦ ec60404_5613_1_243 (ec60404_5613_1_1155 i K d)

@[reducible] noncomputable def ec60404_5613_1_1194 :
    Nat :=
  ec60404_5613_1_13 ec60404_5613_1_1174

@[reducible] noncomputable def ec60404_5613_1_1197 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_807

@[reducible] noncomputable def ec60404_5613_1_1198 :
    Nat :=
  Nat.add ec60404_5613_1_793 ec60404_5613_1_914

@[reducible] noncomputable def ec60404_5613_1_1200 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_807

@[reducible] noncomputable def ec60404_5613_1_1201 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_642

@[reducible] noncomputable def ec60404_5613_1_1202 :
    Nat :=
  Nat.add ec60404_5613_1_914 ec60404_5613_1_789

@[reducible] noncomputable def ec60404_5613_1_1203 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_642

@[reducible] noncomputable def ec60404_5613_1_1204 :
    Nat :=
  Nat.add ec60404_5613_1_885 ec60404_5613_1_850

@[reducible] noncomputable def ec60404_5613_1_1205 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1185

@[reducible] noncomputable def ec60404_5613_1_1206 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_824

@[reducible] noncomputable def ec60404_5613_1_1207 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_676

@[reducible] noncomputable def ec60404_5613_1_1208 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_824

@[reducible] noncomputable def ec60404_5613_1_1209 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_676

@[reducible] noncomputable def ec60404_5613_1_1210 :
    Nat :=
  Nat.add ec60404_5613_1_832 ec60404_5613_1_900

@[reducible] noncomputable def ec60404_5613_1_1211 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 144622473537882884669424)) ec60404_5613_1_1198

@[reducible] noncomputable def ec60404_5613_1_1212 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_833

@[reducible] noncomputable def ec60404_5613_1_1213 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_688

@[reducible] noncomputable def ec60404_5613_1_1214 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_833

@[reducible] noncomputable def ec60404_5613_1_1215 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_688

@[reducible] noncomputable def ec60404_5613_1_1216 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_707

@[reducible] noncomputable def ec60404_5613_1_1217 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_707

@[reducible] noncomputable def ec60404_5613_1_1218 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_851

@[reducible] noncomputable def ec60404_5613_1_1219 :
    Nat :=
  Nat.add ec60404_5613_1_948 ec60404_5613_1_789

@[reducible] noncomputable def ec60404_5613_1_1220 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1212

@[reducible] noncomputable def ec60404_5613_1_1221 :
    Nat :=
  Nat.add ec60404_5613_1_869 ec60404_5613_1_891

@[reducible] noncomputable def ec60404_5613_1_1222 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_851

@[reducible] noncomputable def ec60404_5613_1_1224 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_854

@[reducible] noncomputable def ec60404_5613_1_1225 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_854

@[reducible] noncomputable def ec60404_5613_1_1226 :
    Nat :=
  Nat.add ec60404_5613_1_953 ec60404_5613_1_789

@[reducible] noncomputable def ec60404_5613_1_1227 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_712

@[reducible] noncomputable def ec60404_5613_1_1228 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_712

@[reducible] noncomputable def ec60404_5613_1_1229 :
    Nat :=
  ec60404_5613_1_45 ec60404_5613_1_1221

@[reducible] noncomputable def ec60404_5613_1_1230 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_739

@[reducible] noncomputable def ec60404_5613_1_1231 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_865

@[reducible] noncomputable def ec60404_5613_1_1232 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_739

@[reducible] noncomputable def ec60404_5613_1_1233 :
    Nat :=
  Nat.add ec60404_5613_1_888 ec60404_5613_1_891

@[reducible] noncomputable def ec60404_5613_1_1234 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_865

@[reducible] noncomputable def ec60404_5613_1_1239 :
    Nat :=
  Nat.add ec60404_5613_1_692 ec60404_5613_1_1037

@[reducible] noncomputable def ec60404_5613_1_1240 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_882

@[reducible] noncomputable def ec60404_5613_1_1241 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1234

@[reducible] noncomputable def ec60404_5613_1_1242 :
    Nat :=
  Nat.add ec60404_5613_1_813 ec60404_5613_1_969

@[reducible] noncomputable def ec60404_5613_1_1243 :
    Nat :=
  Nat.add ec60404_5613_1_916 ec60404_5613_1_866

@[reducible] noncomputable def ec60404_5613_1_1244 :
    Nat :=
  Nat.add ec60404_5613_1_905 ec60404_5613_1_880

@[reducible] noncomputable def ec60404_5613_1_1245 :
    Nat :=
  Nat.add ec60404_5613_1_1068 ec60404_5613_1_626

@[reducible] noncomputable def ec60404_5613_1_1246 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_882

@[reducible] noncomputable def ec60404_5613_1_1247 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_760

@[reducible] noncomputable def ec60404_5613_1_1248 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_760

@[reducible] noncomputable def ec60404_5613_1_1249 :
    Nat :=
  ec60404_5613_1_45 ec60404_5613_1_1233

@[reducible] noncomputable def ec60404_5613_1_1250 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_893

@[reducible] noncomputable def ec60404_5613_1_1251 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_893

@[reducible] noncomputable def ec60404_5613_1_1252 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_774

@[reducible] noncomputable def ec60404_5613_1_1253 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_774

@[reducible] noncomputable def ec60404_5613_1_1254 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1239

@[reducible] noncomputable def ec60404_5613_1_1255 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1242

@[reducible] noncomputable def ec60404_5613_1_1256 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1244

@[reducible] noncomputable def ec60404_5613_1_1257 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1243

@[reducible] noncomputable def ec60404_5613_1_1258 :
    Nat :=
  ec60404_5613_1_913 ec60404_5613_1_899

@[reducible] noncomputable def ec60404_5613_1_1259 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_815

@[reducible] noncomputable def ec60404_5613_1_1260 :
    Nat :=
  ec60404_5613_1_912 ec60404_5613_1_899

@[reducible] noncomputable def ec60404_5613_1_1261 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_815

@[reducible] noncomputable def ec60404_5613_1_1262 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_825

@[reducible] noncomputable def ec60404_5613_1_1264 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_825

@[reducible] noncomputable def ec60404_5613_1_1265 :
    Nat :=
  Nat.add ec60404_5613_1_895 ec60404_5613_1_926

@[reducible] noncomputable def ec60404_5613_1_1266 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_834

@[reducible] noncomputable def ec60404_5613_1_1267 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_834

@[reducible] noncomputable def ec60404_5613_1_1268 :
    Nat :=
  Nat.add ec60404_5613_1_811 ec60404_5613_1_1015

@[reducible] noncomputable def ec60404_5613_1_1269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 983039)) ec60404_5613_1_1265

@[reducible] noncomputable def ec60404_5613_1_1270 :
    Nat :=
  Nat.add ec60404_5613_1_812 ec60404_5613_1_1019

@[reducible] noncomputable def ec60404_5613_1_1271 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_852

@[reducible] noncomputable def ec60404_5613_1_1272 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_852

@[reducible] noncomputable def ec60404_5613_1_1273 :
    Nat :=
  Nat.add ec60404_5613_1_903 ec60404_5613_1_934

@[reducible] noncomputable def ec60404_5613_1_1274 :
    Nat :=
  Nat.add ec60404_5613_1_1086 ec60404_5613_1_680

@[reducible] noncomputable def ec60404_5613_1_1279 :
    Nat :=
  Nat.add ec60404_5613_1_829 ec60404_5613_1_1017

@[reducible] noncomputable def ec60404_5613_1_1280 :
    Nat :=
  Nat.add ec60404_5613_1_1272 (nat_lit 0)

@[reducible] noncomputable def ec60404_5613_1_1281 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_859

@[reducible] noncomputable def ec60404_5613_1_1282 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_859

@[reducible] noncomputable def ec60404_5613_1_1283 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1389363124)) ec60404_5613_1_1270

@[reducible] noncomputable def ec60404_5613_1_1284 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1273

@[reducible] noncomputable def ec60404_5613_1_1285 :
    Nat :=
  Nat.add ec60404_5613_1_1016 ec60404_5613_1_843

@[reducible] noncomputable def ec60404_5613_1_1286 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_5613_1_1282

@[reducible] noncomputable def ec60404_5613_1_1287 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_864

@[reducible] noncomputable def ec60404_5613_1_1288 :
    Nat :=
  Nat.add ec60404_5613_1_920 ec60404_5613_1_938

@[reducible] noncomputable def ec60404_5613_1_1289 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_864

@[reducible] noncomputable def ec60404_5613_1_1290 :
    Nat :=
  ec60404_5613_1_25 ec60404_5613_1_1280

@[reducible] noncomputable def ec60404_5613_1_1291 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_883

@[reducible] noncomputable def ec60404_5613_1_1292 :
    Nat :=
  Nat.add ec60404_5613_1_1039 ec60404_5613_1_837

@[reducible] noncomputable def ec60404_5613_1_1293 :
    Nat :=
  Nat.add ec60404_5613_1_641 ec60404_5613_1_1129

@[reducible] noncomputable def ec60404_5613_1_1294 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_883

@[reducible] noncomputable def ec60404_5613_1_1295 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1288

@[reducible] noncomputable def ec60404_5613_1_1296 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_894

@[reducible] noncomputable def ec60404_5613_1_1297 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_894

@[reducible] noncomputable def ec60404_5613_1_1298 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1293

@[reducible] noncomputable def ec60404_5613_1_1299 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_897

@[reducible] noncomputable def ec60404_5613_1_1300 :
    Nat :=
  Nat.add ec60404_5613_1_962 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1301 :
    Nat :=
  Nat.add ec60404_5613_1_964 ec60404_5613_1_930

@[reducible] noncomputable def ec60404_5613_1_1302 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_897

@[reducible] noncomputable def ec60404_5613_1_1303 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_910

@[reducible] noncomputable def ec60404_5613_1_1304 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_910

@[reducible] noncomputable def ec60404_5613_1_1305 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58028439342628100292739071)) ec60404_5613_1_1301

@[reducible] noncomputable def ec60404_5613_1_1306 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_919

@[reducible] noncomputable def ec60404_5613_1_1307 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_5613_1_1304

@[reducible] noncomputable def ec60404_5613_1_1308 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_919

@[reducible] noncomputable def ec60404_5613_1_1309 :
    Nat :=
  Nat.add ec60404_5613_1_870 ec60404_5613_1_1054

@[reducible] noncomputable def ec60404_5613_1_1310 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_927

@[reducible] noncomputable def ec60404_5613_1_1311 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_927

@[reducible] noncomputable def ec60404_5613_1_1313 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_939

@[reducible] noncomputable def ec60404_5613_1_1314 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_939

@[reducible] noncomputable def ec60404_5613_1_1315 :
    Nat :=
  Nat.add ec60404_5613_1_705 ec60404_5613_1_1163

@[reducible] noncomputable def ec60404_5613_1_1316 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_945

@[reducible] noncomputable def ec60404_5613_1_1317 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_945

@[reducible] noncomputable def ec60404_5613_1_1318 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_959

@[reducible] noncomputable def ec60404_5613_1_1319 :
    Nat :=
  Nat.add ec60404_5613_1_1025 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1320 :
    Nat :=
  Nat.add ec60404_5613_1_847 ec60404_5613_1_1096

@[reducible] noncomputable def ec60404_5613_1_1321 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_959

@[reducible] noncomputable def ec60404_5613_1_1322 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_5613_1_34) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_82 (ec60404_5613_1_956 i K d) (ec60404_5613_1_973 i K d)

@[reducible] noncomputable def ec60404_5613_1_1323 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1315

@[reducible] noncomputable def ec60404_5613_1_1324 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_970

@[reducible] noncomputable def ec60404_5613_1_1325 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_970

@[reducible] noncomputable def ec60404_5613_1_1326 :
    Nat :=
  Nat.add ec60404_5613_1_993 ec60404_5613_1_971

@[reducible] noncomputable def ec60404_5613_1_1327 :
    Nat :=
  Nat.add ec60404_5613_1_1041 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1328 :
    Nat :=
  Nat.add ec60404_5613_1_928 ec60404_5613_1_1041

@[reducible] noncomputable def ec60404_5613_1_1329 :
    Nat :=
  ec60404_5613_1_24 ec60404_5613_1_1320

@[reducible] noncomputable def ec60404_5613_1_1330 :
    Nat :=
  ec60404_5613_1_996 ec60404_5613_1_977

@[reducible] noncomputable def ec60404_5613_1_1331 :
    Nat :=
  Nat.add ec60404_5613_1_972 ec60404_5613_1_1000

@[reducible] noncomputable def ec60404_5613_1_1332 :
    Nat :=
  ec60404_5613_1_994 ec60404_5613_1_977

@[reducible] noncomputable def ec60404_5613_1_1333 :
    Nat :=
  Nat.add ec60404_5613_1_817 ec60404_5613_1_1142

@[reducible] noncomputable def ec60404_5613_1_1334 :
    Nat :=
  Nat.add ec60404_5613_1_976 ec60404_5613_1_987

@[reducible] noncomputable def ec60404_5613_1_1335 :
    Nat :=
  Nat.add ec60404_5613_1_887 ec60404_5613_1_1080

@[reducible] noncomputable def ec60404_5613_1_1336 :
    Nat :=
  ec60404_5613_1_21 ec60404_5613_1_1326

@[reducible] noncomputable def ec60404_5613_1_1337 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6061232075989207928574614001818216822290038960368844774)) ec60404_5613_1_1328

@[reducible] noncomputable def ec60404_5613_1_1338 :
    Nat :=
  Nat.add ec60404_5613_1_982 ec60404_5613_1_1000

@[reducible] noncomputable def ec60404_5613_1_1340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec60404_5613_1_1331

@[reducible] noncomputable def ec60404_5613_1_1341 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1335

@[reducible] noncomputable def ec60404_5613_1_1344 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) ↦ ec60404_5613_1_136 (ec60404_5613_1_1322 i K d)

@[reducible] noncomputable def ec60404_5613_1_1345 :
    Nat :=
  Nat.add ec60404_5613_1_1067 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1347 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182399)) ec60404_5613_1_1338

@[reducible] noncomputable def ec60404_5613_1_1348 :
    Nat :=
  Nat.add ec60404_5613_1_830 ec60404_5613_1_1149

@[reducible] noncomputable def ec60404_5613_1_1349 :
    Nat :=
  Nat.add ec60404_5613_1_1077 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1350 :
    Nat :=
  Nat.add ec60404_5613_1_985 ec60404_5613_1_1062

@[reducible] noncomputable def ec60404_5613_1_1351 :
    Nat :=
  Nat.add ec60404_5613_1_1108 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1352 :
    Nat :=
  Nat.add ec60404_5613_1_997 ec60404_5613_1_1048

@[reducible] noncomputable def ec60404_5613_1_1353 :
    Nat :=
  Nat.add ec60404_5613_1_1001 ec60404_5613_1_1044

@[reducible] noncomputable def ec60404_5613_1_1354 :
    Nat :=
  Nat.add ec60404_5613_1_1046 ec60404_5613_1_1008

@[reducible] noncomputable def ec60404_5613_1_1355 :
    Nat :=
  Nat.add ec60404_5613_1_1002 ec60404_5613_1_1060

@[reducible] noncomputable def ec60404_5613_1_1356 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1353

@[reducible] noncomputable def ec60404_5613_1_1357 :
    Nat :=
  Nat.add ec60404_5613_1_1124 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1358 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25769803775)) ec60404_5613_1_1354

@[reducible] noncomputable def ec60404_5613_1_1359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107375820799)) ec60404_5613_1_1355

@[reducible] noncomputable def ec60404_5613_1_1360 :
    Nat :=
  Nat.add ec60404_5613_1_1156 ec60404_5613_1_908

@[reducible] noncomputable def ec60404_5613_1_1364 :
    Nat :=
  Nat.add ec60404_5613_1_1120 ec60404_5613_1_954

@[reducible] noncomputable def ec60404_5613_1_1365 :
    Nat :=
  ec60404_5613_1_32 ec60404_5613_1_1360

@[reducible] noncomputable def ec60404_5613_1_1366 :
    Nat :=
  Nat.add ec60404_5613_1_1157 ec60404_5613_1_922

@[reducible] noncomputable def ec60404_5613_1_1367 :
    Nat :=
  Nat.add ec60404_5613_1_1082 ec60404_5613_1_1012

@[reducible] noncomputable def ec60404_5613_1_1368 :
    Nat :=
  Nat.add ec60404_5613_1_1010 ec60404_5613_1_1092

@[reducible] noncomputable def ec60404_5613_1_1369 :
    Nat :=
  Nat.add ec60404_5613_1_1043 ec60404_5613_1_1063

@[reducible] noncomputable def ec60404_5613_1_1370 :
    Nat :=
  Nat.add ec60404_5613_1_1065 ec60404_5613_1_1049

@[reducible] noncomputable def ec60404_5613_1_1371 :
    Nat :=
  Nat.add ec60404_5613_1_1088 ec60404_5613_1_1007

@[reducible] noncomputable def ec60404_5613_1_1372 :
    Nat :=
  Nat.add ec60404_5613_1_1154 ec60404_5613_1_936

@[reducible] noncomputable def ec60404_5613_1_1373 :
    Nat :=
  Nat.add ec60404_5613_1_1059 ec60404_5613_1_1064

@[reducible] noncomputable def ec60404_5613_1_1374 :
    Nat :=
  ec60404_5613_1_17 ec60404_5613_1_1372

@[reducible] noncomputable def ec60404_5613_1_1375 :
    Nat :=
  ec60404_5613_1_8 ec60404_5613_1_1370

@[reducible] noncomputable def ec60404_5613_1_1376 :
    Nat :=
  ec60404_5613_1_8 ec60404_5613_1_1371

@[reducible] noncomputable def ec60404_5613_1_1377 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1369

@[reducible] noncomputable def ec60404_5613_1_1378 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2691727763343902037262817651094611558399)) ec60404_5613_1_1368

@[reducible] noncomputable def ec60404_5613_1_1379 :
    Nat :=
  Nat.add ec60404_5613_1_1040 ec60404_5613_1_1088

@[reducible] noncomputable def ec60404_5613_1_1380 :
    Nat :=
  Nat.add ec60404_5613_1_1103 ec60404_5613_1_1012

@[reducible] noncomputable def ec60404_5613_1_1381 :
    Nat :=
  Nat.add ec60404_5613_1_931 ec60404_5613_1_1181

@[reducible] noncomputable def ec60404_5613_1_1382 :
    Nat :=
  Nat.add ec60404_5613_1_1115 ec60404_5613_1_1012

@[reducible] noncomputable def ec60404_5613_1_1383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1712723364932931385343937061964873369652088012799)) ec60404_5613_1_1379

@[reducible] noncomputable def ec60404_5613_1_1385 :
    Nat :=
  Nat.add ec60404_5613_1_947 ec60404_5613_1_1177

@[reducible] noncomputable def ec60404_5613_1_1386 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2206763817411543039)) ec60404_5613_1_1381

@[reducible] noncomputable def ec60404_5613_1_1387 :
    Nat :=
  ec60404_5613_1_1109 ec60404_5613_1_1050

@[reducible] noncomputable def ec60404_5613_1_1388 :
    Nat :=
  Nat.add ec60404_5613_1_937 ec60404_5613_1_1202

@[reducible] noncomputable def ec60404_5613_1_1389 :
    Nat :=
  ec60404_5613_1_24 ec60404_5613_1_1385

@[reducible] noncomputable def ec60404_5613_1_1390 :
    Nat :=
  Nat.add ec60404_5613_1_1081 ec60404_5613_1_1084

@[reducible] noncomputable def ec60404_5613_1_1391 :
    Nat :=
  Nat.add ec60404_5613_1_879 ec60404_5613_1_1257

@[reducible] noncomputable def ec60404_5613_1_1392 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14)) ec60404_5613_1_1388

@[reducible] noncomputable def ec60404_5613_1_1393 :
    Nat :=
  Nat.add ec60404_5613_1_957 ec60404_5613_1_1204

@[reducible] noncomputable def ec60404_5613_1_1394 :
    Nat :=
  Nat.add ec60404_5613_1_1151 ec60404_5613_1_1012

@[reducible] noncomputable def ec60404_5613_1_1395 :
    Nat :=
  ec60404_5613_1_9 ec60404_5613_1_1390

@[reducible] noncomputable def ec60404_5613_1_1396 :
    Nat :=
  ec60404_5613_1_24 ec60404_5613_1_1393

@[reducible] noncomputable def ec60404_5613_1_1397 :
    Nat :=
  Nat.add ec60404_5613_1_1166 ec60404_5613_1_1012

@[reducible] noncomputable def ec60404_5613_1_1398 :
    Nat :=
  Nat.add ec60404_5613_1_995 ec60404_5613_1_1179

@[reducible] noncomputable def ec60404_5613_1_1399 :
    Nat :=
  Nat.add ec60404_5613_1_979 ec60404_5613_1_1210

@[reducible] noncomputable def ec60404_5613_1_1400 :
    Nat :=
  Nat.add ec60404_5613_1_1087 ec60404_5613_1_1110

@[reducible] noncomputable def ec60404_5613_1_1401 :
    Nat :=
  Nat.add ec60404_5613_1_946 ec60404_5613_1_1224

@[reducible] noncomputable def ec60404_5613_1_1406 :
    Nat :=
  Nat.add ec60404_5613_1_1162 ec60404_5613_1_1045

@[reducible] noncomputable def ec60404_5613_1_1407 :
    Nat :=
  Nat.add ec60404_5613_1_1105 ec60404_5613_1_1100

@[reducible] noncomputable def ec60404_5613_1_1408 :
    Nat :=
  Nat.add ec60404_5613_1_1135 ec60404_5613_1_1074

@[reducible] noncomputable def ec60404_5613_1_1409 :
    Nat :=
  ec60404_5613_1_20 ec60404_5613_1_1401

@[reducible] noncomputable def ec60404_5613_1_1410 :
    Nat :=
  Nat.add ec60404_5613_1_1114 ec60404_5613_1_1093

@[reducible] noncomputable def ec60404_5613_1_1411 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1399

@[reducible] noncomputable def ec60404_5613_1_1412 :
    Nat :=
  Nat.add ec60404_5613_1_1083 ec60404_5613_1_1139

@[reducible] noncomputable def ec60404_5613_1_1413 :
    Nat :=
  ec60404_5613_1_36 ec60404_5613_1_1408

@[reducible] noncomputable def ec60404_5613_1_1414 :
    Nat :=
  ec60404_5613_1_36 ec60404_5613_1_1407

@[reducible] noncomputable def ec60404_5613_1_1415 :
    Nat :=
  Nat.add ec60404_5613_1_1090 ec60404_5613_1_1135

@[reducible] noncomputable def ec60404_5613_1_1417 :
    Nat :=
  ec60404_5613_1_1109 ec60404_5613_1_1113

@[reducible] noncomputable def ec60404_5613_1_1419 :
    Nat :=
  Nat.add ec60404_5613_1_1240 ec60404_5613_1_954

@[reducible] noncomputable def ec60404_5613_1_1420 :
    Nat :=
  ec60404_5613_1_9 ec60404_5613_1_1412

@[reducible] noncomputable def ec60404_5613_1_1421 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 760601965824805941338099063193599)) ec60404_5613_1_1415

@[reducible] noncomputable def ec60404_5613_1_1422 :
    Nat :=
  Nat.add ec60404_5613_1_1228 ec60404_5613_1_1012

@[reducible] noncomputable def ec60404_5613_1_1423 :
    Nat :=
  Nat.add ec60404_5613_1_1227 ec60404_5613_1_1006

@[reducible] noncomputable def ec60404_5613_1_1424 :
    Nat :=
  Nat.add ec60404_5613_1_1131 ec60404_5613_1_1125

@[reducible] noncomputable def ec60404_5613_1_1425 :
    Nat :=
  Nat.add ec60404_5613_1_1027 ec60404_5613_1_1219

@[reducible] noncomputable def ec60404_5613_1_1426 :
    Nat :=
  ec60404_5613_1_1159 ec60404_5613_1_1102

@[reducible] noncomputable def ec60404_5613_1_1427 :
    Nat :=
  ec60404_5613_1_23 ec60404_5613_1_1424

@[reducible] noncomputable def ec60404_5613_1_1428 :
    Nat :=
  ec60404_5613_1_49 ec60404_5613_1_1423

@[reducible] noncomputable def ec60404_5613_1_1429 :
    Nat :=
  ec60404_5613_1_24 ec60404_5613_1_1425

@[reducible] noncomputable def ec60404_5613_1_1430 :
    Nat :=
  Nat.add ec60404_5613_1_1132 ec60404_5613_1_1150

@[reducible] noncomputable def ec60404_5613_1_1431 :
    Nat :=
  Nat.add ec60404_5613_1_1101 ec60404_5613_1_1188

@[reducible] noncomputable def ec60404_5613_1_1432 :
    Nat :=
  Nat.add ec60404_5613_1_1058 ec60404_5613_1_1226

@[reducible] noncomputable def ec60404_5613_1_1433 :
    Nat :=
  Nat.add ec60404_5613_1_1011 ec60404_5613_1_1258

@[reducible] noncomputable def ec60404_5613_1_1436 :
    Nat :=
  ec60404_5613_1_24 ec60404_5613_1_1432

@[reducible] noncomputable def ec60404_5613_1_1437 :
    Nat :=
  Nat.add ec60404_5613_1_1127 ec60404_5613_1_1173

@[reducible] noncomputable def ec60404_5613_1_1440 :
    Nat :=
  Nat.add ec60404_5613_1_1024 ec60404_5613_1_1268

@[reducible] noncomputable def ec60404_5613_1_1441 :
    Nat :=
  ec60404_5613_1_1159 ec60404_5613_1_1161

@[reducible] noncomputable def ec60404_5613_1_1442 :
    Nat :=
  ec60404_5613_1_23 ec60404_5613_1_1437

@[reducible] noncomputable def ec60404_5613_1_1443 :
    Nat :=
  Nat.add ec60404_5613_1_952 ec60404_5613_1_1305

@[reducible] noncomputable def ec60404_5613_1_1444 :
    Nat :=
  Nat.add ec60404_5613_1_988 ec60404_5613_1_1292

@[reducible] noncomputable def ec60404_5613_1_1445 :
    Nat :=
  Nat.add ec60404_5613_1_1005 ec60404_5613_1_1285

@[reducible] noncomputable def ec60404_5613_1_1446 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1440

@[reducible] noncomputable def ec60404_5613_1_1447 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1444

@[reducible] noncomputable def ec60404_5613_1_1448 :
    Nat :=
  Nat.add ec60404_5613_1_1197 ec60404_5613_1_1148

@[reducible] noncomputable def ec60404_5613_1_1450 :
    Nat :=
  Nat.add ec60404_5613_1_1167 ec60404_5613_1_1171

@[reducible] noncomputable def ec60404_5613_1_1451 :
    Nat :=
  ec60404_5613_1_13 ec60404_5613_1_1448

@[reducible] noncomputable def ec60404_5613_1_1452 :
    Nat :=
  Nat.add ec60404_5613_1_1164 ec60404_5613_1_1200

@[reducible] noncomputable def ec60404_5613_1_1453 :
    Nat :=
  Nat.add ec60404_5613_1_1309 ec60404_5613_1_992

@[reducible] noncomputable def ec60404_5613_1_1454 :
    Nat :=
  Nat.add ec60404_5613_1_1205 ec60404_5613_1_1165

@[reducible] noncomputable def ec60404_5613_1_1455 :
    Nat :=
  ec60404_5613_1_21 ec60404_5613_1_1452

@[reducible] noncomputable def ec60404_5613_1_1456 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1453

@[reducible] noncomputable def ec60404_5613_1_1457 :
    Nat :=
  Nat.add ec60404_5613_1_1160 ec60404_5613_1_1222

@[reducible] noncomputable def ec60404_5613_1_1458 :
    Nat :=
  Nat.add ec60404_5613_1_1026 ec60404_5613_1_1311

@[reducible] noncomputable def ec60404_5613_1_1459 :
    Nat :=
  Nat.add ec60404_5613_1_1347 ec60404_5613_1_940

@[reducible] noncomputable def ec60404_5613_1_1460 :
    Nat :=
  Nat.add ec60404_5613_1_1183 ec60404_5613_1_1206

@[reducible] noncomputable def ec60404_5613_1_1461 :
    Nat :=
  ec60404_5613_1_1028 ec60404_5613_1_1313

@[reducible] noncomputable def ec60404_5613_1_1462 :
    Nat :=
  Nat.add ec60404_5613_1_1207 ec60404_5613_1_1203

@[reducible] noncomputable def ec60404_5613_1_1463 :
    Nat :=
  ec60404_5613_1_21 ec60404_5613_1_1460

@[reducible] noncomputable def ec60404_5613_1_1464 :
    Nat :=
  ec60404_5613_1_25 ec60404_5613_1_1458

@[reducible] noncomputable def ec60404_5613_1_1465 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1462

@[reducible] noncomputable def ec60404_5613_1_1466 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1461

@[reducible] noncomputable def ec60404_5613_1_1467 :
    Nat :=
  Nat.add ec60404_5613_1_1218 ec60404_5613_1_1200

@[reducible] noncomputable def ec60404_5613_1_1468 :
    Nat :=
  Nat.add ec60404_5613_1_1201 ec60404_5613_1_1216

@[reducible] noncomputable def ec60404_5613_1_1469 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 788129934789836799)) ec60404_5613_1_1467

@[reducible] noncomputable def ec60404_5613_1_1470 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1468

@[reducible] noncomputable def ec60404_5613_1_1471 :
    Nat :=
  Nat.add ec60404_5613_1_1042 ec60404_5613_1_1319

@[reducible] noncomputable def ec60404_5613_1_1472 :
    Nat :=
  Nat.add ec60404_5613_1_1253 ec60404_5613_1_1184

@[reducible] noncomputable def ec60404_5613_1_1473 :
    Nat :=
  Nat.add ec60404_5613_1_967 ec60404_5613_1_1350

@[reducible] noncomputable def ec60404_5613_1_1474 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 92487061706378294808572601346103161961212752691199)) ec60404_5613_1_1471

@[reducible] noncomputable def ec60404_5613_1_1475 :
    Nat :=
  Nat.add ec60404_5613_1_1225 ec60404_5613_1_1222

@[reducible] noncomputable def ec60404_5613_1_1476 :
    Nat :=
  Nat.add ec60404_5613_1_1182 ec60404_5613_1_1260

@[reducible] noncomputable def ec60404_5613_1_1477 :
    Nat :=
  Nat.add ec60404_5613_1_929 ec60404_5613_1_1364

@[reducible] noncomputable def ec60404_5613_1_1478 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1473

@[reducible] noncomputable def ec60404_5613_1_1479 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1472

@[reducible] noncomputable def ec60404_5613_1_1480 :
    Nat :=
  Nat.add ec60404_5613_1_1066 ec60404_5613_1_1327

@[reducible] noncomputable def ec60404_5613_1_1481 :
    Nat :=
  Nat.add ec60404_5613_1_1252 ec60404_5613_1_1209

@[reducible] noncomputable def ec60404_5613_1_1482 :
    Nat :=
  ec60404_5613_1_20 ec60404_5613_1_1475

@[reducible] noncomputable def ec60404_5613_1_1483 :
    Nat :=
  ec60404_5613_1_8 ec60404_5613_1_1476

@[reducible] noncomputable def ec60404_5613_1_1484 :
    Nat :=
  ec60404_5613_1_10 ec60404_5613_1_1477

@[reducible] noncomputable def ec60404_5613_1_1485 :
    Nat :=
  Nat.add ec60404_5613_1_1341 ec60404_5613_1_1051

@[reducible] noncomputable def ec60404_5613_1_1486 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1481

@[reducible] noncomputable def ec60404_5613_1_1487 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638424)) ec60404_5613_1_1480

@[reducible] noncomputable def ec60404_5613_1_1488 :
    Nat :=
  Nat.add ec60404_5613_1_1075 ec60404_5613_1_1330

@[reducible] noncomputable def ec60404_5613_1_1489 :
    Nat :=
  Nat.add ec60404_5613_1_1056 ec60404_5613_1_1348

@[reducible] noncomputable def ec60404_5613_1_1490 :
    Nat :=
  Nat.add ec60404_5613_1_1230 ec60404_5613_1_1247

@[reducible] noncomputable def ec60404_5613_1_1491 :
    Nat :=
  Nat.add ec60404_5613_1_1231 ec60404_5613_1_1251

@[reducible] noncomputable def ec60404_5613_1_1492 :
    Nat :=
  Nat.add ec60404_5613_1_1036 ec60404_5613_1_1352

@[reducible] noncomputable def ec60404_5613_1_1494 :
    Nat :=
  Nat.add ec60404_5613_1_1356 ec60404_5613_1_1029

@[reducible] noncomputable def ec60404_5613_1_1495 :
    Nat :=
  ec60404_5613_1_11 ec60404_5613_1_1492

@[reducible] noncomputable def ec60404_5613_1_1496 :
    Nat :=
  Nat.add ec60404_5613_1_1286 ec60404_5613_1_1213

@[reducible] noncomputable def ec60404_5613_1_1497 :
    Nat :=
  Nat.add ec60404_5613_1_1248 ec60404_5613_1_1266

@[reducible] noncomputable def ec60404_5613_1_1498 :
    Nat :=
  Nat.add ec60404_5613_1_1106 ec60404_5613_1_1345

@[reducible] noncomputable def ec60404_5613_1_1499 :
    Nat :=
  Nat.add ec60404_5613_1_1094 ec60404_5613_1_1349

@[reducible] noncomputable def ec60404_5613_1_1500 :
    Nat :=
  ec60404_5613_1_42 ec60404_5613_1_1496

@[reducible] noncomputable def ec60404_5613_1_1501 :
    Nat :=
  Nat.add ec60404_5613_1_1259 ec60404_5613_1_1262

@[reducible] noncomputable def ec60404_5613_1_1502 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26134084547926809468749040992877882743193599)) ec60404_5613_1_1499

@[reducible] noncomputable def ec60404_5613_1_1503 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1497

@[reducible] noncomputable def ec60404_5613_1_1505 :
    Nat :=
  ec60404_5613_1_8 ec60404_5613_1_1498

@[reducible] noncomputable def ec60404_5613_1_1508 :
    Nat :=
  Nat.add ec60404_5613_1_1291 ec60404_5613_1_1259

@[reducible] noncomputable def ec60404_5613_1_1509 :
    Nat :=
  Nat.add ec60404_5613_1_1241 ec60404_5613_1_1300

@[reducible] noncomputable def ec60404_5613_1_1510 :
    Nat :=
  Nat.add ec60404_5613_1_1295 ec60404_5613_1_1255

@[reducible] noncomputable def ec60404_5613_1_1511 :
    Nat :=
  Nat.add ec60404_5613_1_1271 ec60404_5613_1_1281

@[reducible] noncomputable def ec60404_5613_1_1512 :
    Nat :=
  Nat.add ec60404_5613_1_1215 ec60404_5613_1_1317

@[reducible] noncomputable def ec60404_5613_1_1513 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1717986918399)) ec60404_5613_1_1509

@[reducible] noncomputable def ec60404_5613_1_1514 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1508

@[reducible] noncomputable def ec60404_5613_1_1515 :
    Nat :=
  Nat.add ec60404_5613_1_1264 ec60404_5613_1_1297

@[reducible] noncomputable def ec60404_5613_1_1516 :
    Nat :=
  Nat.add ec60404_5613_1_1133 ec60404_5613_1_1351

@[reducible] noncomputable def ec60404_5613_1_1517 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1512

@[reducible] noncomputable def ec60404_5613_1_1518 :
    Nat :=
  Nat.add ec60404_5613_1_1095 ec60404_5613_1_1367

@[reducible] noncomputable def ec60404_5613_1_1519 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5802932478521773844437401599)) ec60404_5613_1_1516

@[reducible] noncomputable def ec60404_5613_1_1520 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1515

@[reducible] noncomputable def ec60404_5613_1_1521 :
    Nat :=
  Nat.add ec60404_5613_1_1299 ec60404_5613_1_1266

@[reducible] noncomputable def ec60404_5613_1_1522 :
    Nat :=
  Nat.add ec60404_5613_1_1261 ec60404_5613_1_1306

@[reducible] noncomputable def ec60404_5613_1_1523 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41072506154539520832257349412454399)) ec60404_5613_1_1518

@[reducible] noncomputable def ec60404_5613_1_1524 :
    Nat :=
  Nat.add ec60404_5613_1_1145 ec60404_5613_1_1357

@[reducible] noncomputable def ec60404_5613_1_1525 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1521

@[reducible] noncomputable def ec60404_5613_1_1526 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 380300982912402970669049551257599)) ec60404_5613_1_1524

@[reducible] noncomputable def ec60404_5613_1_1527 :
    Nat :=
  ec60404_5613_1_1028 ec60404_5613_1_1406

@[reducible] noncomputable def ec60404_5613_1_1528 :
    Nat :=
  Nat.add ec60404_5613_1_1323 ec60404_5613_1_1254

@[reducible] noncomputable def ec60404_5613_1_1529 :
    Nat :=
  Nat.add ec60404_5613_1_1249 ec60404_5613_1_1333

@[reducible] noncomputable def ec60404_5613_1_1530 :
    Nat :=
  ec60404_5613_1_47 ec60404_5613_1_1527

@[reducible] noncomputable def ec60404_5613_1_1531 :
    Nat :=
  Nat.add ec60404_5613_1_1250 ec60404_5613_1_1334

@[reducible] noncomputable def ec60404_5613_1_1532 :
    Nat :=
  Nat.add ec60404_5613_1_1306 ec60404_5613_1_1294

@[reducible] noncomputable def ec60404_5613_1_1533 :
    Nat :=
  ec60404_5613_1_21 ec60404_5613_1_1531

@[reducible] noncomputable def ec60404_5613_1_1534 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1532

@[reducible] noncomputable def ec60404_5613_1_1535 :
    Nat :=
  Nat.add ec60404_5613_1_1143 ec60404_5613_1_1382

@[reducible] noncomputable def ec60404_5613_1_1536 :
    Nat :=
  Nat.add ec60404_5613_1_1158 ec60404_5613_1_1380

@[reducible] noncomputable def ec60404_5613_1_1537 :
    Nat :=
  ec60404_5613_1_36 ec60404_5613_1_1536

@[reducible] noncomputable def ec60404_5613_1_1539 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11605864957043547688874803199)) ec60404_5613_1_1535

@[reducible] noncomputable def ec60404_5613_1_1540 :
    Nat :=
  Nat.add ec60404_5613_1_1296 ec60404_5613_1_1316

@[reducible] noncomputable def ec60404_5613_1_1541 :
    Nat :=
  Nat.add ec60404_5613_1_1310 ec60404_5613_1_1308

@[reducible] noncomputable def ec60404_5613_1_1542 :
    Nat :=
  Nat.add ec60404_5613_1_1289 ec60404_5613_1_1332

@[reducible] noncomputable def ec60404_5613_1_1543 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1540

@[reducible] noncomputable def ec60404_5613_1_1544 :
    Nat :=
  Nat.add ec60404_5613_1_1318 ec60404_5613_1_1302

@[reducible] noncomputable def ec60404_5613_1_1545 :
    Nat :=
  ec60404_5613_1_36 ec60404_5613_1_1542

@[reducible] noncomputable def ec60404_5613_1_1546 :
    Nat :=
  ec60404_5613_1_25 ec60404_5613_1_1541

@[reducible] noncomputable def ec60404_5613_1_1547 :
    Nat :=
  Nat.add ec60404_5613_1_1220 ec60404_5613_1_1366

@[reducible] noncomputable def ec60404_5613_1_1548 :
    Nat :=
  Nat.add ec60404_5613_1_1417 ec60404_5613_1_1099

@[reducible] noncomputable def ec60404_5613_1_1549 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1544

@[reducible] noncomputable def ec60404_5613_1_1550 :
    Nat :=
  ec60404_5613_1_10 ec60404_5613_1_1548

@[reducible] noncomputable def ec60404_5613_1_1551 :
    Nat :=
  ec60404_5613_1_17 ec60404_5613_1_1547

@[reducible] noncomputable def ec60404_5613_1_1552 :
    Nat :=
  Nat.add ec60404_5613_1_1387 ec60404_5613_1_1180

@[reducible] noncomputable def ec60404_5613_1_1553 :
    Nat :=
  Nat.add ec60404_5613_1_1175 ec60404_5613_1_1394

@[reducible] noncomputable def ec60404_5613_1_1554 :
    Nat :=
  ec60404_5613_1_8 ec60404_5613_1_1552

@[reducible] noncomputable def ec60404_5613_1_1555 :
    Nat :=
  Nat.add ec60404_5613_1_1314 ec60404_5613_1_1324

@[reducible] noncomputable def ec60404_5613_1_1556 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2577019699199)) ec60404_5613_1_1553

@[reducible] noncomputable def ec60404_5613_1_1557 :
    Nat :=
  Nat.add ec60404_5613_1_980 ec60404_5613_1_1457

@[reducible] noncomputable def ec60404_5613_1_1558 :
    Nat :=
  Nat.add ec60404_5613_1_1187 ec60404_5613_1_1397

@[reducible] noncomputable def ec60404_5613_1_1559 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 168887563006771199)) ec60404_5613_1_1558

@[reducible] noncomputable def ec60404_5613_1_1560 :
    Nat :=
  ec60404_5613_1_21 ec60404_5613_1_1557

@[reducible] noncomputable def ec60404_5613_1_1561 :
    Nat :=
  Nat.add ec60404_5613_1_1283 ec60404_5613_1_1365

@[reducible] noncomputable def ec60404_5613_1_1562 :
    Nat :=
  Nat.add ec60404_5613_1_1396 ec60404_5613_1_1229

@[reducible] noncomputable def ec60404_5613_1_1563 :
    Nat :=
  Nat.add ec60404_5613_1_1208 ec60404_5613_1_1419

@[reducible] noncomputable def ec60404_5613_1_1564 :
    Nat :=
  ec60404_5613_1_21 ec60404_5613_1_1563

@[reducible] noncomputable def ec60404_5613_1_1565 :
    Nat :=
  Nat.add ec60404_5613_1_1269 ec60404_5613_1_1391

@[reducible] noncomputable def ec60404_5613_1_1566 :
    Nat :=
  Nat.add ec60404_5613_1_1441 ec60404_5613_1_1147

@[reducible] noncomputable def ec60404_5613_1_1567 :
    Nat :=
  Nat.add ec60404_5613_1_1256 ec60404_5613_1_1400

@[reducible] noncomputable def ec60404_5613_1_1568 :
    Nat :=
  ec60404_5613_1_47 ec60404_5613_1_1566

@[reducible] noncomputable def ec60404_5613_1_1569 :
    Nat :=
  Nat.add ec60404_5613_1_1274 ec60404_5613_1_1398

@[reducible] noncomputable def ec60404_5613_1_1570 :
    Nat :=
  Nat.add ec60404_5613_1_1146 ec60404_5613_1_1450

@[reducible] noncomputable def ec60404_5613_1_1571 :
    Nat :=
  Nat.add ec60404_5613_1_1433 ec60404_5613_1_1214

@[reducible] noncomputable def ec60404_5613_1_1572 :
    Nat :=
  ec60404_5613_1_13 ec60404_5613_1_1570

@[reducible] noncomputable def ec60404_5613_1_1574 :
    Nat :=
  ec60404_5613_1_8 ec60404_5613_1_1571

@[reducible] noncomputable def ec60404_5613_1_1575 :
    Nat :=
  Nat.add ec60404_5613_1_1373 ec60404_5613_1_1325

@[reducible] noncomputable def ec60404_5613_1_1577 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1575

@[reducible] noncomputable def ec60404_5613_1_1578 :
    Nat :=
  Nat.add ec60404_5613_1_1446 ec60404_5613_1_1211

@[reducible] noncomputable def ec60404_5613_1_1579 :
    Nat :=
  Nat.add ec60404_5613_1_1245 ec60404_5613_1_1431

@[reducible] noncomputable def ec60404_5613_1_1580 :
    Nat :=
  Nat.add ec60404_5613_1_1426 ec60404_5613_1_1287

@[reducible] noncomputable def ec60404_5613_1_1581 :
    Nat :=
  ec60404_5613_1_36 ec60404_5613_1_1580

@[reducible] noncomputable def ec60404_5613_1_1582 :
    Nat :=
  Nat.add ec60404_5613_1_1290 ec60404_5613_1_1427

@[reducible] noncomputable def ec60404_5613_1_1583 :
    Nat :=
  Nat.add ec60404_5613_1_1340 ec60404_5613_1_1395

@[reducible] noncomputable def ec60404_5613_1_1584 :
    Nat :=
  Nat.add ec60404_5613_1_1307 ec60404_5613_1_1422

@[reducible] noncomputable def ec60404_5613_1_1585 :
    Nat :=
  ec60404_5613_1_49 ec60404_5613_1_1584

@[reducible] noncomputable def ec60404_5613_1_1586 :
    Nat :=
  Nat.add ec60404_5613_1_1279 ec60404_5613_1_1445

@[reducible] noncomputable def ec60404_5613_1_1587 :
    Nat :=
  Nat.add ec60404_5613_1_1375 ec60404_5613_1_1376

@[reducible] noncomputable def ec60404_5613_1_1588 :
    Nat :=
  Nat.add ec60404_5613_1_1329 ec60404_5613_1_1429

@[reducible] noncomputable def ec60404_5613_1_1589 :
    Nat :=
  Nat.add ec60404_5613_1_1522 ec60404_5613_1_1057

@[reducible] noncomputable def ec60404_5613_1_1590 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1589

@[reducible] noncomputable def ec60404_5613_1_1591 :
    Nat :=
  Nat.add ec60404_5613_1_1217 ec60404_5613_1_1490

@[reducible] noncomputable def ec60404_5613_1_1592 :
    Nat :=
  Nat.add ec60404_5613_1_1359 ec60404_5613_1_1420

@[reducible] noncomputable def ec60404_5613_1_1593 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1591

@[reducible] noncomputable def ec60404_5613_1_1594 :
    Nat :=
  Nat.add ec60404_5613_1_1386 ec60404_5613_1_1392

@[reducible] noncomputable def ec60404_5613_1_1595 :
    Nat :=
  Nat.add ec60404_5613_1_1246 ec60404_5613_1_1491

@[reducible] noncomputable def ec60404_5613_1_1596 :
    Nat :=
  Nat.add ec60404_5613_1_1377 ec60404_5613_1_1414

@[reducible] noncomputable def ec60404_5613_1_1597 :
    Nat :=
  ec60404_5613_1_21 ec60404_5613_1_1595

@[reducible] noncomputable def ec60404_5613_1_1598 :
    Nat :=
  Nat.add ec60404_5613_1_1232 ec60404_5613_1_1501

@[reducible] noncomputable def ec60404_5613_1_1599 :
    Nat :=
  ec60404_5613_1_3 ec60404_5613_1_1598

@[reducible] noncomputable def ec60404_5613_1_1600 :
    Nat :=
  Nat.add ec60404_5613_1_1298 ec60404_5613_1_1485

@[reducible] noncomputable def ec60404_5613_1_1601 :
    Nat :=
  Nat.add ec60404_5613_1_1358 ec60404_5613_1_1442

@[reducible] noncomputable def ec60404_5613_1_1602 :
    Nat :=
  Nat.add ec60404_5613_1_1488 ec60404_5613_1_1303

@[reducible] noncomputable def ec60404_5613_1_1603 :
    Nat :=
  ec60404_5613_1_36 ec60404_5613_1_1602

@[reducible] noncomputable def ec60404_5613_1_1604 :
    Nat :=
  Nat.add ec60404_5613_1_1482 ec60404_5613_1_1336

@[reducible] noncomputable def ec60404_5613_1_1605 :
    Nat :=
  Nat.add ec60404_5613_1_1267 ec60404_5613_1_1511

@[reducible] noncomputable def ec60404_5613_1_1607 :
    Nat :=
  ec60404_5613_1_25 ec60404_5613_1_1605

@[reducible] noncomputable def ec60404_5613_1_1608 :
    Nat :=
  Nat.add ec60404_5613_1_1284 ec60404_5613_1_1510

@[reducible] noncomputable def ec60404_5613_1_1610 :
    Nat :=
  Nat.add ec60404_5613_1_1411 ec60404_5613_1_1478

@[reducible] noncomputable def ec60404_5613_1_1611 :
    Nat :=
  Nat.add ec60404_5613_1_1421 ec60404_5613_1_1479

@[reducible] noncomputable def ec60404_5613_1_1612 :
    Nat :=
  Nat.add ec60404_5613_1_1459 ec60404_5613_1_1443

@[reducible] noncomputable def ec60404_5613_1_1613 :
    Nat :=
  Nat.add ec60404_5613_1_1555 ec60404_5613_1_1321

@[reducible] noncomputable def ec60404_5613_1_1614 :
    Nat :=
  ec60404_5613_1_1 ec60404_5613_1_1613

@[reducible] noncomputable def ec60404_5613_1_1615 :
    Nat :=
  Nat.add ec60404_5613_1_1194 ec60404_5613_1_1583

@[reducible] noncomputable def ec60404_5613_1_1617 :
    Nat :=
  Nat.add ec60404_5613_1_1451 ec60404_5613_1_1483

@[reducible] noncomputable def ec60404_5613_1_1618 :
    Nat :=
  Nat.add ec60404_5613_1_1469 ec60404_5613_1_1463

@[reducible] noncomputable def ec60404_5613_1_1620 :
    Nat :=
  Nat.add ec60404_5613_1_1495 ec60404_5613_1_1447

@[reducible] noncomputable def ec60404_5613_1_1621 :
    Nat :=
  Nat.add ec60404_5613_1_1337 ec60404_5613_1_1564

@[reducible] noncomputable def ec60404_5613_1_1622 :
    Nat :=
  Nat.add ec60404_5613_1_1189 ec60404_5613_1_1588

@[reducible] noncomputable def ec60404_5613_1_1623 :
    Nat :=
  Nat.add ec60404_5613_1_1052 ec60404_5613_1_1601

@[reducible] noncomputable def ec60404_5613_1_1624 :
    Nat :=
  Nat.add ec60404_5613_1_1517 ec60404_5613_1_1428

@[reducible] noncomputable def ec60404_5613_1_1625 :
    Nat :=
  Nat.add ec60404_5613_1_1389 ec60404_5613_1_1562

@[reducible] noncomputable def ec60404_5613_1_1626 :
    Nat :=
  Nat.add ec60404_5613_1_1486 ec60404_5613_1_1503

@[reducible] noncomputable def ec60404_5613_1_1627 :
    Nat :=
  Nat.add ec60404_5613_1_1525 ec60404_5613_1_1464

@[reducible] noncomputable def ec60404_5613_1_1628 :
    Nat :=
  Nat.add ec60404_5613_1_1374 ec60404_5613_1_1572

@[reducible] noncomputable def ec60404_5613_1_1629 :
    Nat :=
  Nat.add ec60404_5613_1_1430 ec60404_5613_1_1561

@[reducible] noncomputable def ec60404_5613_1_1630 :
    Nat :=
  Nat.add ec60404_5613_1_1487 ec60404_5613_1_1519

@[reducible] noncomputable def ec60404_5613_1_1631 :
    Nat :=
  Nat.add ec60404_5613_1_1470 ec60404_5613_1_1539

@[reducible] noncomputable def ec60404_5613_1_1632 :
    Nat :=
  Nat.add ec60404_5613_1_1513 ec60404_5613_1_1502

@[reducible] noncomputable def ec60404_5613_1_1633 :
    Nat :=
  Nat.add ec60404_5613_1_1454 ec60404_5613_1_1567

@[reducible] noncomputable def ec60404_5613_1_1634 :
    Nat :=
  Nat.add ec60404_5613_1_1549 ec60404_5613_1_1500

@[reducible] noncomputable def ec60404_5613_1_1635 :
    Nat :=
  Nat.add ec60404_5613_1_1505 ec60404_5613_1_1554

@[reducible] noncomputable def ec60404_5613_1_1636 :
    Nat :=
  Nat.add ec60404_5613_1_1520 ec60404_5613_1_1546

@[reducible] noncomputable def ec60404_5613_1_1637 :
    Nat :=
  Nat.add ec60404_5613_1_1574 ec60404_5613_1_1484

@[reducible] noncomputable def ec60404_5613_1_1638 :
    Nat :=
  Nat.add ec60404_5613_1_1523 ec60404_5613_1_1556

@[reducible] noncomputable def ec60404_5613_1_1639 :
    Nat :=
  Nat.add ec60404_5613_1_1436 ec60404_5613_1_1594

@[reducible] noncomputable def ec60404_5613_1_1640 :
    Nat :=
  Nat.add ec60404_5613_1_1526 ec60404_5613_1_1560

@[reducible] noncomputable def ec60404_5613_1_1641 :
    Nat :=
  Nat.add ec60404_5613_1_1529 ec60404_5613_1_1565

@[reducible] noncomputable def ec60404_5613_1_1642 :
    Nat :=
  Nat.add ec60404_5613_1_1455 ec60404_5613_1_1604

@[reducible] noncomputable def ec60404_5613_1_1643 :
    Nat :=
  Nat.add ec60404_5613_1_1413 ec60404_5613_1_1611

@[reducible] noncomputable def ec60404_5613_1_1644 :
    Nat :=
  Nat.add ec60404_5613_1_1383 ec60404_5613_1_1617

@[reducible] noncomputable def ec60404_5613_1_1645 :
    Nat :=
  Nat.add ec60404_5613_1_1456 ec60404_5613_1_1610

@[reducible] noncomputable def ec60404_5613_1_1646 :
    Nat :=
  Nat.add ec60404_5613_1_1409 ec60404_5613_1_1618

@[reducible] noncomputable def ec60404_5613_1_1647 :
    Nat :=
  Nat.add ec60404_5613_1_1528 ec60404_5613_1_1600

@[reducible] noncomputable def ec60404_5613_1_1648 :
    Nat :=
  Nat.add ec60404_5613_1_1543 ec60404_5613_1_1596

@[reducible] noncomputable def ec60404_5613_1_1649 :
    Nat :=
  Nat.add ec60404_5613_1_1603 ec60404_5613_1_1530

@[reducible] noncomputable def ec60404_5613_1_1650 :
    Nat :=
  Nat.add ec60404_5613_1_1551 ec60404_5613_1_1597

@[reducible] noncomputable def ec60404_5613_1_1651 :
    Nat :=
  Nat.add ec60404_5613_1_1590 ec60404_5613_1_1568

@[reducible] noncomputable def ec60404_5613_1_1652 :
    Nat :=
  Nat.add ec60404_5613_1_1378 ec60404_5613_1_1627

@[reducible] noncomputable def ec60404_5613_1_1653 :
    Nat :=
  Nat.add ec60404_5613_1_1581 ec60404_5613_1_1585

@[reducible] noncomputable def ec60404_5613_1_1654 :
    Nat :=
  Nat.add ec60404_5613_1_1494 ec60404_5613_1_1623

@[reducible] noncomputable def ec60404_5613_1_1655 :
    Nat :=
  Nat.add ec60404_5613_1_1465 ec60404_5613_1_1626

@[reducible] noncomputable def ec60404_5613_1_1656 :
    Nat :=
  Nat.add ec60404_5613_1_1607 ec60404_5613_1_1582

@[reducible] noncomputable def ec60404_5613_1_1657 :
    Nat :=
  Nat.add ec60404_5613_1_1474 ec60404_5613_1_1630

@[reducible] noncomputable def ec60404_5613_1_1658 :
    Nat :=
  Nat.add ec60404_5613_1_1545 ec60404_5613_1_1624

@[reducible] noncomputable def ec60404_5613_1_1659 :
    Nat :=
  Nat.add ec60404_5613_1_1578 ec60404_5613_1_1620

@[reducible] noncomputable def ec60404_5613_1_1661 :
    Nat :=
  Nat.add ec60404_5613_1_1514 ec60404_5613_1_1636

@[reducible] noncomputable def ec60404_5613_1_1662 :
    Nat :=
  Nat.add ec60404_5613_1_1534 ec60404_5613_1_1634

@[reducible] noncomputable def ec60404_5613_1_1663 :
    Nat :=
  Nat.add ec60404_5613_1_1599 ec60404_5613_1_1614

@[reducible] noncomputable def ec60404_5613_1_1664 :
    Nat :=
  Nat.add ec60404_5613_1_1550 ec60404_5613_1_1635

@[reducible] noncomputable def ec60404_5613_1_1665 :
    Nat :=
  Nat.add ec60404_5613_1_1533 ec60404_5613_1_1637

@[reducible] noncomputable def ec60404_5613_1_1666 :
    Nat :=
  Nat.add ec60404_5613_1_1569 ec60404_5613_1_1633

@[reducible] noncomputable def ec60404_5613_1_1667 :
    Nat :=
  Nat.add ec60404_5613_1_1608 ec60404_5613_1_1625

@[reducible] noncomputable def ec60404_5613_1_1670 :
    Nat :=
  Nat.add ec60404_5613_1_1593 ec60404_5613_1_1638

@[reducible] noncomputable def ec60404_5613_1_1671 :
    Nat :=
  Nat.add ec60404_5613_1_1628 ec60404_5613_1_1615

@[reducible] noncomputable def ec60404_5613_1_1672 :
    Nat :=
  Nat.add ec60404_5613_1_1537 ec60404_5613_1_1653

@[reducible] noncomputable def ec60404_5613_1_1673 :
    Nat :=
  Nat.add ec60404_5613_1_1559 ec60404_5613_1_1651

@[reducible] noncomputable def ec60404_5613_1_1674 :
    Nat :=
  Nat.add ec60404_5613_1_1592 ec60404_5613_1_1642

@[reducible] noncomputable def ec60404_5613_1_1675 :
    Nat :=
  Nat.add ec60404_5613_1_1577 ec60404_5613_1_1649

@[reducible] noncomputable def ec60404_5613_1_1676 :
    Nat :=
  Nat.add ec60404_5613_1_1587 ec60404_5613_1_1644

@[reducible] noncomputable def ec60404_5613_1_1678 :
    Nat :=
  Nat.add ec60404_5613_1_1622 ec60404_5613_1_1639

@[reducible] noncomputable def ec60404_5613_1_1679 :
    Nat :=
  Nat.add ec60404_5613_1_1466 ec60404_5613_1_1663

@[reducible] noncomputable def ec60404_5613_1_1680 :
    Nat :=
  Nat.add ec60404_5613_1_1621 ec60404_5613_1_1646

@[reducible] noncomputable def ec60404_5613_1_1681 :
    Nat :=
  Nat.add ec60404_5613_1_1629 ec60404_5613_1_1647

@[reducible] noncomputable def ec60404_5613_1_1682 :
    Nat :=
  Nat.add ec60404_5613_1_1632 ec60404_5613_1_1657

@[reducible] noncomputable def ec60404_5613_1_1684 :
    Nat :=
  Nat.add ec60404_5613_1_1648 ec60404_5613_1_1643

@[reducible] noncomputable def ec60404_5613_1_1685 :
    Nat :=
  Nat.add ec60404_5613_1_1612 ec60404_5613_1_1674

@[reducible] noncomputable def ec60404_5613_1_1686 :
    Nat :=
  Nat.add ec60404_5613_1_1640 ec60404_5613_1_1664

@[reducible] noncomputable def ec60404_5613_1_1687 :
    Nat :=
  Nat.add ec60404_5613_1_1631 ec60404_5613_1_1670

@[reducible] noncomputable def ec60404_5613_1_1688 :
    Nat :=
  Nat.add ec60404_5613_1_1645 ec60404_5613_1_1659

@[reducible] noncomputable def ec60404_5613_1_1689 :
    Nat :=
  Nat.add ec60404_5613_1_1641 ec60404_5613_1_1667

@[reducible] noncomputable def ec60404_5613_1_1690 :
    Nat :=
  Nat.add ec60404_5613_1_1658 ec60404_5613_1_1656

@[reducible] noncomputable def ec60404_5613_1_1691 :
    Nat :=
  Nat.add ec60404_5613_1_1652 ec60404_5613_1_1662

@[reducible] noncomputable def ec60404_5613_1_1692 :
    Nat :=
  Nat.add ec60404_5613_1_1650 ec60404_5613_1_1665

@[reducible] noncomputable def ec60404_5613_1_1693 :
    Nat :=
  Nat.add ec60404_5613_1_1655 ec60404_5613_1_1661

@[reducible] noncomputable def ec60404_5613_1_1697 :
    Nat :=
  Nat.add ec60404_5613_1_1676 ec60404_5613_1_1671

@[reducible] noncomputable def ec60404_5613_1_1698 :
    Nat :=
  Nat.add ec60404_5613_1_1673 ec60404_5613_1_1672

@[reducible] noncomputable def ec60404_5613_1_1703 :
    Nat :=
  Nat.add ec60404_5613_1_1679 ec60404_5613_1_1675

@[reducible] noncomputable def ec60404_5613_1_1706 :
    Nat :=
  Nat.add ec60404_5613_1_1654 ec60404_5613_1_1693

@[reducible] noncomputable def ec60404_5613_1_1707 :
    Nat :=
  Nat.add ec60404_5613_1_1678 ec60404_5613_1_1688

@[reducible] noncomputable def ec60404_5613_1_1709 :
    Nat :=
  Nat.add ec60404_5613_1_1692 ec60404_5613_1_1680

@[reducible] noncomputable def ec60404_5613_1_1711 :
    Nat :=
  Nat.add ec60404_5613_1_1682 ec60404_5613_1_1686

@[reducible] noncomputable def ec60404_5613_1_1712 :
    Nat :=
  Nat.add ec60404_5613_1_1684 ec60404_5613_1_1690

@[reducible] noncomputable def ec60404_5613_1_1713 :
    Nat :=
  Nat.add ec60404_5613_1_1685 ec60404_5613_1_1697

@[reducible] noncomputable def ec60404_5613_1_1714 :
    Nat :=
  Nat.add ec60404_5613_1_1687 ec60404_5613_1_1698

@[reducible] noncomputable def ec60404_5613_1_1715 :
    Nat :=
  Nat.add ec60404_5613_1_1703 ec60404_5613_1_1691

@[reducible] noncomputable def ec60404_5613_1_1716 :
    Nat :=
  Nat.add ec60404_5613_1_1706 ec60404_5613_1_1712

@[reducible] noncomputable def ec60404_5613_1_1717 :
    Nat :=
  Nat.add ec60404_5613_1_1711 ec60404_5613_1_1709

@[reducible] noncomputable def ec60404_5613_1_1718 :
    Nat :=
  Nat.add ec60404_5613_1_1714 ec60404_5613_1_1715

@[reducible] noncomputable def ec60404_5613_1_1719 :
    Nat :=
  Nat.add ec60404_5613_1_1713 ec60404_5613_1_1717

@[reducible] noncomputable def ec60404_5613_1_1720 :
    Nat :=
  Nat.add ec60404_5613_1_1716 ec60404_5613_1_1718

@[reducible] noncomputable def ec60404_5613_1_1741 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1344 i K d

@[reducible] noncomputable def ec60404_5613_1_1745 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_973 i K d

@[reducible] noncomputable def ec60404_5613_1_1747 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1193 i K d

@[reducible] noncomputable def ec60404_5613_1_1775 :
    Nat → Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1119 i K d B

@[reducible] noncomputable def ec60404_5613_1_1843 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_70) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_70 (ec60404_5613_1_1797 z) ec60404_5613_1_611

@[reducible] noncomputable def ec60404_5613_1_1844 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_5613_1_152) :=
  fun (z : Nat) ↦ ec60404_5613_1_235 (ec60404_5613_1_1823 z) ec60404_5613_1_718

@[reducible] noncomputable def ec60404_5613_1_1845 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_5613_1_284 (ec60404_5613_1_1844 z)

@[reducible] noncomputable def ec60404_5613_1_1864 :
    Nat → Nat → Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_7 (ec60404_5613_1_1849 i K d B z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_5613_1_1870 :
    Nat → Nat → Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_5613_1_34) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_890 i K d B (ec60404_5613_1_1864 i K d B z)

@[reducible] noncomputable def ec60404_5613_1_1871 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_163) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_163 (ec60404_5613_1_1799 z) (ec60404_5613_1_1843 z)

@[reducible] noncomputable def ec60404_5613_1_1875 :
    Nat → Nat → Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_136 (ec60404_5613_1_1870 i K d B z)

@[reducible] noncomputable def ec60404_5613_1_1934 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1745 i K d

@[reducible] noncomputable def ec60404_5613_1_1935 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1747 i K d

@[reducible] noncomputable def ec60404_5613_1_1944 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1741 i K d

@[reducible] noncomputable def ec60404_5613_1_2082 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_14) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_14 (ec60404_5613_1_2018 z m) ec60404_5613_1_279

@[reducible] noncomputable def ec60404_5613_1_2084 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_95) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_95 (ec60404_5613_1_2018 z m) ec60404_5613_1_491

@[reducible] noncomputable def ec60404_5613_1_2109 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_234) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_234 (ec60404_5613_1_2058 z m) (ec60404_5613_1_1871 z)

@[reducible] noncomputable def ec60404_5613_1_2120 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_62) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_62 ec60404_5613_1_170 (ec60404_5613_1_2082 z m)

@[reducible] noncomputable def ec60404_5613_1_2122 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_146) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_146 ec60404_5613_1_445 (ec60404_5613_1_2084 z m)

@[reducible] noncomputable def ec60404_5613_1_2127 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) (ec60404_5613_1_2073 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec60404_5613_1_2136 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_66) :=
  fun (d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_66 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_574 d)

@[reducible] noncomputable def ec60404_5613_1_2138 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_38) :=
  fun (i d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_38 (ec60404_5613_1_2097 i d z m) ec60404_5613_1_272

@[reducible] noncomputable def ec60404_5613_1_2139 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_0 (ec60404_5613_1_2108 i d z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_5613_1_2149 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_261) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_261 (ec60404_5613_1_1752 z) (ec60404_5613_1_2109 z m)

@[reducible] noncomputable def ec60404_5613_1_2150 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_135) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_135 ec60404_5613_1_445 (ec60404_5613_1_2120 z m)

@[reducible] noncomputable def ec60404_5613_1_2152 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_168) :=
  fun (d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_168 ec60404_5613_1_445 (ec60404_5613_1_2136 d z m)

@[reducible] noncomputable def ec60404_5613_1_2153 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_242) :=
  fun (i z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_242 (ec60404_5613_1_54 i) (ec60404_5613_1_2122 z m)

@[reducible] noncomputable def ec60404_5613_1_2155 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_77) :=
  fun (i d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_77 ec60404_5613_1_445 (ec60404_5613_1_2138 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2159 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_211) :=
  fun (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_211 B (ec60404_5613_1_2150 z m)

@[reducible] noncomputable def ec60404_5613_1_2162 :
    Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_299) :=
  fun (i : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_299 B (ec60404_5613_1_2153 i z m)

@[reducible] noncomputable def ec60404_5613_1_2168 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_225) :=
  fun (d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_225 (ec60404_5613_1_421 d) (ec60404_5613_1_2152 d z m)

@[reducible] noncomputable def ec60404_5613_1_2176 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_22) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_79 (ec60404_5613_1_2170 i d z m) ec60404_5613_1_312

@[reducible] noncomputable def ec60404_5613_1_2182 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_263) :=
  fun (d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_263 ec60404_5613_1_171 (ec60404_5613_1_2168 d z m)

@[reducible] noncomputable def ec60404_5613_1_2190 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_2185 i d B z m) ec60404_5613_1_309

@[reducible] noncomputable def ec60404_5613_1_2192 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2139 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2193 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_0 (ec60404_5613_1_2175 i K d z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_5613_1_2195 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_94) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_167 (ec60404_5613_1_55 B) (ec60404_5613_1_2176 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2197 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_344) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_344 (ec60404_5613_1_2055 z m) (ec60404_5613_1_2149 z m)

@[reducible] noncomputable def ec60404_5613_1_2199 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_309

@[reducible] noncomputable def ec60404_5613_1_2200 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_165 (ec60404_5613_1_2190 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2205 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_22) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_79 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_312

@[reducible] noncomputable def ec60404_5613_1_2206 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_130) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_2181 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2212 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_94) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_167 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_453 i)

@[reducible] noncomputable def ec60404_5613_1_2214 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_350) :=
  fun (i d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_350 (ec60404_5613_1_54 i) (ec60404_5613_1_2182 d z m)

@[reducible] noncomputable def ec60404_5613_1_2219 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_5) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_5 (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2127 z m)

@[reducible] noncomputable def ec60404_5613_1_2221 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec60404_5613_1_154) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec60404_5613_1_154 (ec60404_5613_1_2188 i d B z m) ec60404_5613_1_719

@[reducible] noncomputable def ec60404_5613_1_2223 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_132) :=
  fun (i d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_132 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2155 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2230 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160) ec60404_5613_1_240 (ec60404_5613_1_2221 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2239 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_377) :=
  fun (i d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_377 (ec60404_5613_1_1797 z) (ec60404_5613_1_2214 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2240 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_224) :=
  fun (i d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_224 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2223 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2241 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_373) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_373 (ec60404_5613_1_2028 m) (ec60404_5613_1_2197 z m)

@[reducible] noncomputable def ec60404_5613_1_2242 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_407) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_407 (ec60404_5613_1_52 K) (ec60404_5613_1_2239 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2244 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_65) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_65 (ec60404_5613_1_2025 z m) (ec60404_5613_1_2219 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2248 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_406) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) ec60404_5613_1_406 (ec60404_5613_1_1802 z) (ec60404_5613_1_2241 z m)

@[reducible] noncomputable def ec60404_5613_1_2249 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_74 (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2193 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2253 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)

@[reducible] noncomputable def ec60404_5613_1_2257 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_303) :=
  fun (i d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_303 (ec60404_5613_1_2028 m) (ec60404_5613_1_2240 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2265 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_415) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_415 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2242 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2266 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_273) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_273 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2159 B z m)

@[reducible] noncomputable def ec60404_5613_1_2268 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_339) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_339 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2162 i B z m)

@[reducible] noncomputable def ec60404_5613_1_2270 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_440) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_440 (ec60404_5613_1_1813 z) (ec60404_5613_1_2265 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2272 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_354) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_354 (ec60404_5613_1_55 B) (ec60404_5613_1_2266 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2273 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2192 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2274 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_330) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_330 (ec60404_5613_1_1955 i K d) (ec60404_5613_1_2257 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2275 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_367) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_367 (ec60404_5613_1_55 B) (ec60404_5613_1_2268 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2277 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_2273 i d z m)

@[reducible] noncomputable def ec60404_5613_1_2284 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_475) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_475 (ec60404_5613_1_1752 z) (ec60404_5613_1_2270 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2285 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2199 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2286 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_382) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_382 (ec60404_5613_1_1813 z) (ec60404_5613_1_2272 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2287 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_94) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_167 (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2205 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2294 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_376) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_376 (ec60404_5613_1_1752 z) (ec60404_5613_1_2274 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2295 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_2285 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2297 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_130) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2206 i d B z m (ec60404_5613_1_2195 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2301 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_188 (ec60404_5613_1_2287 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2302 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_63) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_143 (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2249 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2308 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_289 (ec60404_5613_1_2297 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2313 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_221 (ec60404_5613_1_2302 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2321 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_5613_1_130) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2206 i d B z m (ec60404_5613_1_2212 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2323 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_505) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_505 (ec60404_5613_1_1802 z) (ec60404_5613_1_2284 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2324 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_396) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_396 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2275 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2325 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_289 (ec60404_5613_1_2321 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2331 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_405) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_405 (ec60404_5613_1_1752 z) (ec60404_5613_1_2286 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2332 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_393) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_393 (ec60404_5613_1_1802 z) (ec60404_5613_1_2294 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2335 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_418) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_418 (ec60404_5613_1_1813 z) (ec60404_5613_1_2324 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2336 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_520) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_520 (ec60404_5613_1_1823 z) (ec60404_5613_1_2323 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2337 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_425) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_425 (ec60404_5613_1_1802 z) (ec60404_5613_1_2331 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2338 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_420) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_420 (ec60404_5613_1_125 i) (ec60404_5613_1_2332 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2342 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_536) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_536 (ec60404_5613_1_1796 z) (ec60404_5613_1_2336 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2343 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_448) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_448 (ec60404_5613_1_1752 z) (ec60404_5613_1_2335 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2344 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_129) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_129 (ec60404_5613_1_2177 i K d z m) (ec60404_5613_1_2244 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2345 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_438) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_438 (ec60404_5613_1_1940 m) (ec60404_5613_1_2337 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2346 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_480) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_480 (ec60404_5613_1_1802 z) (ec60404_5613_1_2343 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2347 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_547) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_547 (ec60404_5613_1_412 i) (ec60404_5613_1_2342 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2348 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_472) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_472 (ec60404_5613_1_1943 m) (ec60404_5613_1_2345 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2349 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_564) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_564 (ec60404_5613_1_417 K) (ec60404_5613_1_2347 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2350 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_443) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_443 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_2338 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2351 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_513) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_513 (ec60404_5613_1_1940 m) (ec60404_5613_1_2346 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2353 :
    Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_511) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_511 (ec60404_5613_1_1763 z) (ec60404_5613_1_2348 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2354 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_216) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_216 (ec60404_5613_1_2094 i K d z m) (ec60404_5613_1_2344 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2355 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_525) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_525 (ec60404_5613_1_1823 z) (ec60404_5613_1_2351 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2356 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_478) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_478 (ec60404_5613_1_421 d) (ec60404_5613_1_2350 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2362 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_504) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_504 (ec60404_5613_1_1813 z) (ec60404_5613_1_2356 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2363 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_529) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_529 (ec60404_5613_1_1943 m) (ec60404_5613_1_2355 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2364 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_523) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_523 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2353 i d B z m)

@[reducible] noncomputable def ec60404_5613_1_2365 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_587) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_587 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2349 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2366 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_519) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_519 (ec60404_5613_1_449 K) (ec60404_5613_1_2362 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2367 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_537) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_537 (ec60404_5613_1_1796 z) (ec60404_5613_1_2364 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2368 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_552) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_552 (ec60404_5613_1_1763 z) (ec60404_5613_1_2363 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2369 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_605) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_605 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2365 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2370 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_532) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_532 (ec60404_5613_1_1796 z) (ec60404_5613_1_2366 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2376 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_567) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_567 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2368 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2377 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_556) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_556 (ec60404_5613_1_1985 m) (ec60404_5613_1_2367 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2379 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_620) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_620 (ec60404_5613_1_2055 z m) (ec60404_5613_1_2369 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2380 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_581) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_581 (ec60404_5613_1_1796 z) (ec60404_5613_1_2376 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2381 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_549) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_549 (ec60404_5613_1_2052 z m) (ec60404_5613_1_2370 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2382 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_561) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_561 (ec60404_5613_1_1946 m) (ec60404_5613_1_2377 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2384 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_291) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_291 (ec60404_5613_1_2175 i K d z m) (ec60404_5613_1_2354 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2385 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_579) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_579 ec60404_5613_1_486 (ec60404_5613_1_2382 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2387 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_613) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_613 (ec60404_5613_1_1985 m) (ec60404_5613_1_2380 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2391 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_609) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_609 (ec60404_5613_1_1975 m) (ec60404_5613_1_2385 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2392 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_616) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_616 (ec60404_5613_1_1946 m) (ec60404_5613_1_2387 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2393 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_633) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_633 ec60404_5613_1_486 (ec60404_5613_1_2392 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2394 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_562) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_562 (ec60404_5613_1_2135 i K d z m) (ec60404_5613_1_2381 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2395 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_331) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_331 (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2384 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2396 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_621) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_621 (ec60404_5613_1_2017 m) (ec60404_5613_1_2391 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2397 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_593) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_593 (ec60404_5613_1_1782 z) (ec60404_5613_1_2394 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2398 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_643) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_643 (ec60404_5613_1_1975 m) (ec60404_5613_1_2393 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2402 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_628) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_628 (ec60404_5613_1_2029 z m) (ec60404_5613_1_2396 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2403 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_630) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_630 (ec60404_5613_1_2215 i d B z m) (ec60404_5613_1_2379 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2407 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_678) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_678 (ec60404_5613_1_2017 m) (ec60404_5613_1_2398 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2408 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_602) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_602 (ec60404_5613_1_2048 z m) (ec60404_5613_1_2397 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2409 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_374) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_374 (ec60404_5613_1_2116 i K d z m) (ec60404_5613_1_2395 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2410 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2414 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_640) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_640 (ec60404_5613_1_450 i) (ec60404_5613_1_2403 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2427 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_642) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_642 (ec60404_5613_1_2077 z m) (ec60404_5613_1_2402 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2428 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_689) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_689 (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_2407 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2429 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_398) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_398 (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2409 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2430 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_669) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_669 (ec60404_5613_1_2113 i d z m) (ec60404_5613_1_2414 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2432 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_676) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_676 (ec60404_5613_1_2013 z m) (ec60404_5613_1_2427 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2433 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_706) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_706 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2428 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2437 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_688) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_688 (ec60404_5613_1_2015 z m) (ec60404_5613_1_2432 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2443 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec60404_5613_1_419) :=
  fun (i K d z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec60404_5613_1_419 (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2429 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2444 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)

@[reducible] noncomputable def ec60404_5613_1_2455 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_713) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_713 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2433 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2456 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_737) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_737 (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2455 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2457 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_690) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_690 (ec60404_5613_1_2228 i K d B z m) (ec60404_5613_1_2430 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2458 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_702) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_702 (ec60404_5613_1_449 K) (ec60404_5613_1_2457 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2459 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_763) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_763 (ec60404_5613_1_2091 i d z m) (ec60404_5613_1_2456 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2462 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_715) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_715 (ec60404_5613_1_2028 m) (ec60404_5613_1_2458 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2465 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2482 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_770) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_770 (ec60404_5613_1_2001 m) (ec60404_5613_1_2459 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2485 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_707) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_707 (ec60404_5613_1_2271 i K d B z m) (ec60404_5613_1_2437 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2487 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_807) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_807 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2482 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2488 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_712) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_712 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2485 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2494 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_739) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_739 (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2488 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2496 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_824) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_824 (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2487 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2499 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_833) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_833 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2496 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2502 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_851) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_851 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2499 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2503 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_760) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_760 (ec60404_5613_1_2213 i K d B z m) (ec60404_5613_1_2494 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2504 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_854) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_854 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2502 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2505 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_774) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_774 (ec60404_5613_1_2003 z m) (ec60404_5613_1_2503 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2506 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_865) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_865 (ec60404_5613_1_125 i) (ec60404_5613_1_2504 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2508 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_815) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_815 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2505 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2510 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_825) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_825 (ec60404_5613_1_2067 z m) (ec60404_5613_1_2508 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2512 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_882) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_882 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2506 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2516 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_834) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_834 (ec60404_5613_1_2216 i K d B z m) (ec60404_5613_1_2510 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2517 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_893) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_893 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2512 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2518 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_899) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_899 (ec60404_5613_1_2028 m) (ec60404_5613_1_2517 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2522 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2537 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_852) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_852 (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2516 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2540 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_859) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_859 (ec60404_5613_1_2220 i K d B z m) (ec60404_5613_1_2537 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2542 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_864) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_864 (ec60404_5613_1_2001 m) (ec60404_5613_1_2540 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2543 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_883) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_883 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2542 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2545 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_894) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_894 (ec60404_5613_1_2023 z m) (ec60404_5613_1_2543 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2547 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_897) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_897 (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2545 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2549 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_910) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_910 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2547 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2550 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_919) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_919 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2549 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2552 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_927) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_927 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2550 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2553 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_939) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_939 (ec60404_5613_1_125 i) (ec60404_5613_1_2552 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2555 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_945) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_945 (ec60404_5613_1_1998 z m) (ec60404_5613_1_2553 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2558 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_959) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_959 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2555 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2560 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_970) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_970 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2558 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2561 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_977) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_977 (ec60404_5613_1_2028 m) (ec60404_5613_1_2560 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_2564 :
    Nat → Nat → Nat → Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)

@[reducible] noncomputable def ec60404_5613_1_3583 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2193 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3589 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2313 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3592 :
    Nat → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_5613_1_15) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2249 i K d z m

@[reducible] noncomputable def ec60404_5613_1_3646 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_344) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2197 z m

@[reducible] noncomputable def ec60404_5613_1_3652 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_261) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2149 z m

@[reducible] noncomputable def ec60404_5613_1_3661 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_5613_1_2253 z m

@[reducible] noncomputable def ec60404_5613_1_3663 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_373) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2241 z m

@[reducible] noncomputable def ec60404_5613_1_3674 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_373) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3663 z m

@[reducible] noncomputable def ec60404_5613_1_3688 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_344) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3646 z m

@[reducible] noncomputable def ec60404_5613_1_3690 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_5613_1_3661 z m

@[reducible] noncomputable def ec60404_5613_1_3696 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) ec60404_5613_1_261) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3652 z m

end OAI.NumberTheory.Transcendence.Exponential.ME
end


