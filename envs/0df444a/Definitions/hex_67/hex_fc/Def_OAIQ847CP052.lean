-- Prove2me | Definitions.hex_67.hex_fc.Def_OAIQ847CP052
-- name    : OAIQ847CP052
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T23:57:35.053963+00:00
-- url     : https://prove2.me/theorems/67fc51a5-ca11-5553-975c-ae2bb670a874
-- title:
--   Definitions bundle OAIQ847CP052 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 28 declarations of OpenAI's Lean: 28 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9011`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9080`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9084`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9088`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9090`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9092`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9095`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9097`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9103`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9104`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9109`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9112`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9114`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9116`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9119`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9121`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9122`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9124`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9125`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9127`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9128`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9129`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9130`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9131`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9134`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9135`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9136`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_9138`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean).
--
--   **Imports.** It imports the bundle `OAIQ847CP049` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ847CP053`.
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
import Definitions.hex_26.hex_5b.Def_OAIQ847CP049

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_3596_1_9011 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec60404_3596_1_1062 (ec60404_3596_1_8996 c z m)

@[reducible] noncomputable def ec60404_3596_1_9080 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_2115) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) ec60404_3596_1_2115 (ec60404_3596_1_8288 z m) (ec60404_3596_1_9035 z m)

@[reducible] noncomputable def ec60404_3596_1_9084 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_2053) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954344400) ec60404_3596_1_2053 (ec60404_3596_1_8279 z m) (ec60404_3596_1_9029 z m)

@[reducible] noncomputable def ec60404_3596_1_9088 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_2291) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_2291 (ec60404_3596_1_8090 z m) (ec60404_3596_1_9041 z m)

@[reducible] noncomputable def ec60404_3596_1_9090 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2814) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_2891 (ec60404_3596_1_8078 m) (ec60404_3596_1_9051 V z m)

@[reducible] noncomputable def ec60404_3596_1_9092 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2514) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2514 (ec60404_3596_1_8092 m) (ec60404_3596_1_9042 c z m)

@[reducible] noncomputable def ec60404_3596_1_9095 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2152) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2152 (ec60404_3596_1_92 z) (ec60404_3596_1_9055 z m)

@[reducible] noncomputable def ec60404_3596_1_9097 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2119) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2119 (ec60404_3596_1_92 z) (ec60404_3596_1_9056 z m)

@[reducible] noncomputable def ec60404_3596_1_9103 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2894) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2894 ec60404_3596_1_2382 (ec60404_3596_1_9070 z m)

@[reducible] noncomputable def ec60404_3596_1_9104 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2881) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6671 z (ec60404_3596_1_9090 V z m)

@[reducible] noncomputable def ec60404_3596_1_9109 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2482) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2482 (ec60404_3596_1_8174 m) (ec60404_3596_1_9044 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9112 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_2214) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) ec60404_3596_1_2214 (ec60404_3596_1_6702 z) (ec60404_3596_1_9080 z m)

@[reducible] noncomputable def ec60404_3596_1_9114 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2636) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2636 ec60404_3596_1_2382 (ec60404_3596_1_9092 c z m)

@[reducible] noncomputable def ec60404_3596_1_9116 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2640) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_2709 (ec60404_3596_1_8164 m) (ec60404_3596_1_9060 c z m)

@[reducible] noncomputable def ec60404_3596_1_9119 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2200) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2200 (ec60404_3596_1_6567 z) (ec60404_3596_1_9097 z m)

@[reducible] noncomputable def ec60404_3596_1_9121 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2195) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2195 (ec60404_3596_1_6567 z) (ec60404_3596_1_9095 z m)

@[reducible] noncomputable def ec60404_3596_1_9122 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2615) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_2694 (ec60404_3596_1_8288 z m) (ec60404_3596_1_9061 c z m)

@[reducible] noncomputable def ec60404_3596_1_9124 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2713) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6727 z (ec60404_3596_1_9116 c z m)

@[reducible] noncomputable def ec60404_3596_1_9125 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2927) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2927 (ec60404_3596_1_6719 z) (ec60404_3596_1_9103 z m)

@[reducible] noncomputable def ec60404_3596_1_9127 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_2390) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953769525770136164783600) ec60404_3596_1_2390 (ec60404_3596_1_7963 m) (ec60404_3596_1_9088 z m)

@[reducible] noncomputable def ec60404_3596_1_9128 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693626678476900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693626678476900) ec60404_3596_1_2555) :=
  fun (z m : Nat) ↦ ec60404_3596_1_2629 (ec60404_3596_1_8128 m) (ec60404_3596_1_9079 z m)

@[reducible] noncomputable def ec60404_3596_1_9129 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2705) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2705 (ec60404_3596_1_8129 z m) (ec60404_3596_1_9071 z m)

@[reducible] noncomputable def ec60404_3596_1_9130 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2437) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2437 (ec60404_3596_1_8302 z m) (ec60404_3596_1_9062 z m)

@[reducible] noncomputable def ec60404_3596_1_9131 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2798) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6731 z (ec60404_3596_1_9124 c z m)

@[reducible] noncomputable def ec60404_3596_1_9134 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2260) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2260 (ec60404_3596_1_6575 z) (ec60404_3596_1_9121 z m)

@[reducible] noncomputable def ec60404_3596_1_9135 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2296) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2296 (ec60404_3596_1_6575 z) (ec60404_3596_1_9119 z m)

@[reducible] noncomputable def ec60404_3596_1_9136 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_2966) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3037 (ec60404_3596_1_8177 m) (ec60404_3596_1_9104 V z m)

@[reducible] noncomputable def ec60404_3596_1_9138 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_2292) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954343800) ec60404_3596_1_2292 (ec60404_3596_1_7988 m) (ec60404_3596_1_9112 z m)

end OAI.NumberTheory.Transcendence.Exponential.ME
end


