-- Prove2me | Definitions.hex_bd.hex_8c.Def_OAIQ847CP040
-- name    : OAIQ847CP040
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:46:06.361824+00:00
-- url     : https://prove2.me/theorems/bd8cf8f6-1e77-5e30-ac28-a88d65d2d76e
-- title:
--   Definitions bundle OAIQ847CP040 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 235 declarations of OpenAI's Lean: 235 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_20`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_22`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_24`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_27`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_28`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_30`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_31`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_32`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_33`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_34`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_36`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_37`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_38`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_39`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_40`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_41`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_42`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_44`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_46`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_47`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_51`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_55`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_59`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_60`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_61`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_62`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_66`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_67`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_69`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_7`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_71`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_72`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_73`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_74`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_77`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_80`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_82`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_85`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_86`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_3596_1_88` and 195 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean), [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP036`, `OAIQ847CP037` and `OAIQ847CP038` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP042` and `OAIQ847CP043`.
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
import Definitions.hex_6a.hex_c4.Def_OAIQ847CP036
import Definitions.hex_cb.hex_8e.Def_OAIQ847CP037
import Definitions.hex_85.hex_4b.Def_OAIQ847CP038

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_3596_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4352132950612665029178168200) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527656) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15833498624) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232108) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999038971768980945638303852527676) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2732) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477172300) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499639762956) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85996760611262261165843915043766312) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 488761328042330780860476) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17199669034907231620972405168537612) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72057044273725452) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066778521620) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312206430225559404996397629560) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128997384146305139050500329695215676) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2100) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7457906006505291836) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 576555600) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 501148) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22448) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8453972567412253592813589606905629638676) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602280020335644798777969878500) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42999036505560308931794789591023628) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512584547516602769630822412) (nat_lit 1)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction Filter

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_2193 :
    Nat :=
  Nat.mul (nat_lit 256) ec53842_1252_1_1861

@[reducible] noncomputable def ec53842_1252_1_2227 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53842_1252_1_1859

@[reducible] noncomputable def ec53842_1252_1_2300 :
    Nat :=
  Nat.mul (nat_lit 10) ec53842_1252_1_1980

@[reducible] noncomputable def ec53842_1252_1_2319 :
    Nat :=
  Nat.mul (nat_lit 25) ec53842_1252_1_1978

@[reducible] noncomputable def ec53842_1252_1_2322 :
    Nat :=
  Nat.mul (nat_lit 120) ec53842_1252_1_2042

@[reducible] noncomputable def ec53842_1252_1_2747 :
    Nat :=
  Nat.add ec53842_1252_1_1273 ec53842_1252_1_1437

@[reducible] noncomputable def ec53842_1252_1_2821 :
    Nat :=
  Nat.add ec53842_1252_1_1052 ec53842_1252_1_1450

@[reducible] noncomputable def ec53842_1252_1_2825 :
    Nat :=
  Nat.add ec53842_1252_1_1688 ec53842_1252_1_1220

@[reducible] noncomputable def ec53842_1252_1_2873 :
    Nat :=
  Nat.add ec53842_1252_1_1733 ec53842_1252_1_1235

@[reducible] noncomputable def ec53842_1252_1_2898 :
    Nat :=
  Nat.add ec53842_1252_1_1016 ec53842_1252_1_1794

@[reducible] noncomputable def ec53842_1252_1_2958 :
    Nat :=
  Nat.add ec53842_1252_1_1563 ec53842_1252_1_1703

@[reducible] noncomputable def ec53842_1252_1_2986 :
    Nat :=
  Nat.add ec53842_1252_1_1701 ec53842_1252_1_1766

@[reducible] noncomputable def ec53842_1252_1_2989 :
    Nat :=
  Nat.add ec53842_1252_1_1573 ec53842_1252_1_1485

@[reducible] noncomputable def ec53842_1252_1_2990 :
    Nat :=
  Nat.add ec53842_1252_1_1507 ec53842_1252_1_1470

@[reducible] noncomputable def ec53842_1252_1_3039 :
    Nat :=
  Nat.add ec53842_1252_1_1781 ec53842_1252_1_1481

@[reducible] noncomputable def ec53842_1252_1_3075 :
    Nat :=
  Nat.add ec53842_1252_1_1660 ec53842_1252_1_1793

@[reducible] noncomputable def ec53842_1252_1_3152 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_2821

@[reducible] noncomputable def ec53842_1252_1_3163 :
    Nat :=
  Nat.add ec53842_1252_1_1369 ec53842_1252_1_1960

@[reducible] noncomputable def ec53842_1252_1_3167 :
    Nat :=
  Nat.add ec53842_1252_1_2076 ec53842_1252_1_1474

@[reducible] noncomputable def ec53842_1252_1_3173 :
    Nat :=
  Nat.add ec53842_1252_1_1886 ec53842_1252_1_1755

@[reducible] noncomputable def ec53842_1252_1_3204 :
    Nat :=
  Nat.add ec53842_1252_1_1620 ec53842_1252_1_1977

@[reducible] noncomputable def ec53842_1252_1_3230 :
    Nat :=
  Nat.add ec53842_1252_1_1602 ec53842_1252_1_1975

@[reducible] noncomputable def ec53842_1252_1_3234 :
    Nat :=
  Nat.add ec53842_1252_1_1928 ec53842_1252_1_1702

@[reducible] noncomputable def ec53842_1252_1_3260 :
    Nat :=
  Nat.add ec53842_1252_1_1513 ec53842_1252_1_2061

@[reducible] noncomputable def ec53842_1252_1_3273 :
    Nat :=
  Nat.add ec53842_1252_1_1569 ec53842_1252_1_1880

@[reducible] noncomputable def ec53842_1252_1_3289 :
    Nat :=
  Nat.add ec53842_1252_1_1453 ec53842_1252_1_1925

@[reducible] noncomputable def ec53842_1252_1_3306 :
    Nat :=
  Nat.add ec53842_1252_1_1789 ec53842_1252_1_1914

@[reducible] noncomputable def ec53842_1252_1_3315 :
    Nat :=
  Nat.add ec53842_1252_1_2048 ec53842_1252_1_1621

@[reducible] noncomputable def ec53842_1252_1_3318 :
    Nat :=
  Nat.add ec53842_1252_1_1884 ec53842_1252_1_1605

@[reducible] noncomputable def ec53842_1252_1_3319 :
    Nat :=
  Nat.add ec53842_1252_1_1433 ec53842_1252_1_2045

@[reducible] noncomputable def ec53842_1252_1_3326 :
    Nat :=
  Nat.add ec53842_1252_1_1488 ec53842_1252_1_1966

@[reducible] noncomputable def ec53842_1252_1_3329 :
    Nat :=
  Nat.add ec53842_1252_1_1780 ec53842_1252_1_1855

@[reducible] noncomputable def ec53842_1252_1_3334 :
    Nat :=
  Nat.add ec53842_1252_1_1719 ec53842_1252_1_2011

@[reducible] noncomputable def ec53842_1252_1_3353 :
    Nat :=
  Nat.add ec53842_1252_1_1405 ec53842_1252_1_2010

@[reducible] noncomputable def ec53842_1252_1_3371 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_2986

@[reducible] noncomputable def ec53842_1252_1_3377 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4999)) ec53842_1252_1_3075

@[reducible] noncomputable def ec53842_1252_1_3385 :
    Nat :=
  Nat.add ec53842_1252_1_2137 ec53842_1252_1_1791

@[reducible] noncomputable def ec53842_1252_1_3387 :
    Nat :=
  Nat.add ec53842_1252_1_1580 ec53842_1252_1_2319

@[reducible] noncomputable def ec53842_1252_1_3430 :
    Nat :=
  Nat.add ec53842_1252_1_1953 ec53842_1252_1_2088

@[reducible] noncomputable def ec53842_1252_1_3434 :
    Nat :=
  Nat.add ec53842_1252_1_1636 ec53842_1252_1_2263

@[reducible] noncomputable def ec53842_1252_1_3449 :
    Nat :=
  Nat.add ec53842_1252_1_1740 ec53842_1252_1_2309

@[reducible] noncomputable def ec53842_1252_1_3457 :
    Nat :=
  Nat.add ec53842_1252_1_2322 ec53842_1252_1_1521

@[reducible] noncomputable def ec53842_1252_1_3462 :
    Nat :=
  Nat.add ec53842_1252_1_1616 ec53842_1252_1_2300

@[reducible] noncomputable def ec53842_1252_1_3475 :
    Nat :=
  Nat.add ec53842_1252_1_1398 ec53842_1252_1_2130

@[reducible] noncomputable def ec53842_1252_1_3504 :
    Nat :=
  Nat.add ec53842_1252_1_2285 ec53842_1252_1_1728

@[reducible] noncomputable def ec53842_1252_1_3518 :
    Nat :=
  Nat.add ec53842_1252_1_2092 ec53842_1252_1_1954

@[reducible] noncomputable def ec53842_1252_1_3546 :
    Nat :=
  Nat.add ec53842_1252_1_1851 ec53842_1252_1_1899

@[reducible] noncomputable def ec53842_1252_1_3558 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3334

@[reducible] noncomputable def ec53842_1252_1_3559 :
    Nat :=
  ec53842_1252_1_309 ec53842_1252_1_3273

@[reducible] noncomputable def ec53842_1252_1_3563 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294967295)) ec53842_1252_1_3326

@[reducible] noncomputable def ec53842_1252_1_3564 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30000)) ec53842_1252_1_3329

@[reducible] noncomputable def ec53842_1252_1_3567 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_3315

@[reducible] noncomputable def ec53842_1252_1_3569 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3319

@[reducible] noncomputable def ec53842_1252_1_3570 :
    Nat :=
  ec53842_1252_1_80 ec53842_1252_1_3163

@[reducible] noncomputable def ec53842_1252_1_3576 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3306

@[reducible] noncomputable def ec53842_1252_1_3578 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_3167

@[reducible] noncomputable def ec53842_1252_1_3588 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3353

@[reducible] noncomputable def ec53842_1252_1_3591 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3318

@[reducible] noncomputable def ec53842_1252_1_3597 :
    Nat :=
  ec53842_1252_1_165 ec53842_1252_1_3260

@[reducible] noncomputable def ec53842_1252_1_3737 :
    Nat :=
  Nat.add ec53842_1252_1_2040 ec53842_1252_1_2193

@[reducible] noncomputable def ec53842_1252_1_3744 :
    Nat :=
  Nat.add ec53842_1252_1_1904 ec53842_1252_1_2252

@[reducible] noncomputable def ec53842_1252_1_3775 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec53842_1252_1_3504

@[reducible] noncomputable def ec53842_1252_1_3784 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3387

@[reducible] noncomputable def ec53842_1252_1_3787 :
    Nat :=
  ec53842_1252_1_291 ec53842_1252_1_3518

@[reducible] noncomputable def ec53842_1252_1_3794 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_3475

@[reducible] noncomputable def ec53842_1252_1_3801 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_3462

@[reducible] noncomputable def ec53842_1252_1_3984 :
    Nat :=
  Nat.add ec53842_1252_1_1800 ec53842_1252_1_2653

@[reducible] noncomputable def ec53842_1252_1_3990 :
    Nat :=
  ec53842_1252_1_104 ec53842_1252_1_3737

@[reducible] noncomputable def ec53842_1252_1_4175 :
    Nat :=
  Nat.add ec53842_1252_1_1838 ec53842_1252_1_2825

@[reducible] noncomputable def ec53842_1252_1_4263 :
    Nat :=
  Nat.add ec53842_1252_1_2087 ec53842_1252_1_2873

@[reducible] noncomputable def ec53842_1252_1_4275 :
    Nat :=
  ec53842_1252_1_1348 ec53842_1252_1_3236

@[reducible] noncomputable def ec53842_1252_1_4557 :
    Nat :=
  Nat.add ec53842_1252_1_2328 ec53842_1252_1_2958

@[reducible] noncomputable def ec53842_1252_1_4602 :
    Nat :=
  Nat.add ec53842_1252_1_2146 ec53842_1252_1_3039

@[reducible] noncomputable def ec53842_1252_1_4647 :
    Nat :=
  Nat.add ec53842_1252_1_2127 ec53842_1252_1_2989

@[reducible] noncomputable def ec53842_1252_1_4654 :
    Nat :=
  Nat.add ec53842_1252_1_2227 ec53842_1252_1_3098

@[reducible] noncomputable def ec53842_1252_1_4666 :
    Nat :=
  Nat.add ec53842_1252_1_2294 ec53842_1252_1_2990

@[reducible] noncomputable def ec53842_1252_1_4668 :
    Nat :=
  Nat.add ec53842_1252_1_2176 ec53842_1252_1_3080

@[reducible] noncomputable def ec53842_1252_1_4863 :
    Nat :=
  ec53842_1252_1_287 ec53842_1252_1_4602

@[reducible] noncomputable def ec53842_1252_1_4877 :
    Nat :=
  ec53842_1252_1_282 ec53842_1252_1_4647

@[reducible] noncomputable def ec53842_1252_1_4886 :
    Nat :=
  ec53842_1252_1_311 ec53842_1252_1_4557

@[reducible] noncomputable def ec53842_1252_1_4923 :
    Nat :=
  Nat.add ec53842_1252_1_2111 ec53842_1252_1_3591

@[reducible] noncomputable def ec53842_1252_1_4997 :
    Nat :=
  Nat.add ec53842_1252_1_2456 ec53842_1252_1_3230

@[reducible] noncomputable def ec53842_1252_1_5179 :
    Nat :=
  ec53842_1252_1_248 ec53842_1252_1_4997

@[reducible] noncomputable def ec53842_1252_1_5757 :
    Nat :=
  Nat.add ec53842_1252_1_3173 ec53842_1252_1_3563

@[reducible] noncomputable def ec53842_1252_1_5766 :
    Nat :=
  Nat.add ec53842_1252_1_3576 ec53842_1252_1_3234

@[reducible] noncomputable def ec53842_1252_1_5956 :
    Nat :=
  Nat.add ec53842_1252_1_2123 ec53842_1252_1_4877

@[reducible] noncomputable def ec53842_1252_1_7102 :
    Nat :=
  Nat.add ec53842_1252_1_5179 ec53842_1252_1_3744

@[reducible] noncomputable def ec53842_1252_1_21322 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4988) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_4988 (ec53842_1252_1_12278 s) (ec53842_1252_1_21315 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21325 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190658605344196358897279427811492541235300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5555) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5555 (ec53842_1252_1_12342 s) (ec53842_1252_1_21321 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21326 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5125) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5125 (ec53842_1252_1_11914 s) (ec53842_1252_1_21322 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21329 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190658605344196358897279427811492541235300) ec53842_1252_1_5708 (ec53842_1252_1_21325 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21343 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5282) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5282 (ec53842_1252_1_614 c) (ec53842_1252_1_21326 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21345 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5688) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5688 (ec53842_1252_1_20271 c s p) (ec53842_1252_1_21313 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21347 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5442) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5442 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21343 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21348 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5811) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5811 (ec53842_1252_1_20099 s p) (ec53842_1252_1_21345 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21349 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5489) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5489 (ec53842_1252_1_11881 s) (ec53842_1252_1_21347 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21350 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5904) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_5904 (ec53842_1252_1_12324 s) (ec53842_1252_1_21348 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21352 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6051) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6051 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21350 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21355 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5692) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5692 (ec53842_1252_1_20294 s p) (ec53842_1252_1_21349 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21359 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6185) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6185 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21352 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21362 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5841) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5841 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21355 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21363 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6347) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6347 (ec53842_1252_1_19811 s B) (ec53842_1252_1_21359 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21364 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5915) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_5915 (ec53842_1252_1_11878 s) (ec53842_1252_1_21362 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21365 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6434) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6434 (ec53842_1252_1_12342 s) (ec53842_1252_1_21363 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21366 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6092) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6092 (ec53842_1252_1_12120 s) (ec53842_1252_1_21364 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21367 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6630) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6630 (ec53842_1252_1_12272 s) (ec53842_1252_1_21365 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21368 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6736) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6736 (ec53842_1252_1_12288 s) (ec53842_1252_1_21367 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21369 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6220) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6220 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21366 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21371 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6381) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6381 (ec53842_1252_1_12342 s) (ec53842_1252_1_21369 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21373 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6454) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6454 (ec53842_1252_1_12281 s) (ec53842_1252_1_21371 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21374 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6823) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6823 (ec53842_1252_1_20096 s p) (ec53842_1252_1_21368 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21376 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6892) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_6892 (ec53842_1252_1_12512 s) (ec53842_1252_1_21374 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21378 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7045) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7045 (ec53842_1252_1_12166 s) (ec53842_1252_1_21376 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21379 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6599) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6599 (ec53842_1252_1_20183 s p) (ec53842_1252_1_21373 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21380 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7173) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7173 (ec53842_1252_1_12135 s) (ec53842_1252_1_21378 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21382 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7298) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7298 (ec53842_1252_1_11835 s) (ec53842_1252_1_21380 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21383 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6696) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6696 (ec53842_1252_1_12166 s) (ec53842_1252_1_21379 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21384 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7345) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7345 (ec53842_1252_1_11923 s) (ec53842_1252_1_21382 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21385 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6851) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6851 (ec53842_1252_1_12743 s) (ec53842_1252_1_21383 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21388 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6893) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_6893 (ec53842_1252_1_12135 s) (ec53842_1252_1_21385 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21389 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7484) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7484 (ec53842_1252_1_11868 s) (ec53842_1252_1_21384 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21390 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_21397 :
    Nat → Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

@[reducible] noncomputable def ec53842_1252_1_22413 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_381) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20408 s B

@[reducible] noncomputable def ec53842_1252_1_22415 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_2203) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20677 s B

@[reducible] noncomputable def ec53842_1252_1_22419 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1509) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20622 s B

@[reducible] noncomputable def ec53842_1252_1_22420 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20723 s B

@[reducible] noncomputable def ec53842_1252_1_22422 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1182) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20588 s B

@[reducible] noncomputable def ec53842_1252_1_22425 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20220 s B

@[reducible] noncomputable def ec53842_1252_1_22427 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_19722 k s

@[reducible] noncomputable def ec53842_1252_1_22431 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_811) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20499 s B

@[reducible] noncomputable def ec53842_1252_1_22432 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_1961) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20661 s B

@[reducible] noncomputable def ec53842_1252_1_22439 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec53842_1252_1_189) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20360 s B

@[reducible] noncomputable def ec53842_1252_1_22922 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec53842_1252_1_241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20115 s p

@[reducible] noncomputable def ec53842_1252_1_22941 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20501 s p

@[reducible] noncomputable def ec53842_1252_1_22943 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20057 s p

@[reducible] noncomputable def ec53842_1252_1_22956 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20534 s p

@[reducible] noncomputable def ec53842_1252_1_22957 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec53842_1252_1_219) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20137 s p

@[reducible] noncomputable def ec53842_1252_1_22960 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20157 s p

@[reducible] noncomputable def ec53842_1252_1_22970 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20401 s p

@[reducible] noncomputable def ec53842_1252_1_22975 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec53842_1252_1_405) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20285 s p

@[reducible] noncomputable def ec53842_1252_1_22978 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_464) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20355 s p

@[reducible] noncomputable def ec53842_1252_1_23466 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec53842_1252_1_2976) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20797 s B

@[reducible] noncomputable def ec53842_1252_1_23554 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771719000800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771719000800) ec53842_1252_1_1375) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19691 k s

@[reducible] noncomputable def ec53842_1252_1_23555 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_19701 k s

@[reducible] noncomputable def ec53842_1252_1_23595 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_3253) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20551 k s B

@[reducible] noncomputable def ec53842_1252_1_23618 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (k s : Nat) ↦ ec53842_1252_1_19714 k s

@[reducible] noncomputable def ec53842_1252_1_23643 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20377 s p

@[reducible] noncomputable def ec53842_1252_1_23650 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20097 s p

@[reducible] noncomputable def ec53842_1252_1_23651 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20321 s p

@[reducible] noncomputable def ec53842_1252_1_23668 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20567 s p

@[reducible] noncomputable def ec53842_1252_1_23670 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec53842_1252_1_62) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20381 s p

@[reducible] noncomputable def ec53842_1252_1_23673 :
    Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20410 s p

@[reducible] noncomputable def ec53842_1252_1_23692 :
    Nat → Nat → Nat.Primes → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_778) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20505 c s p

@[reducible] noncomputable def ec53842_1252_1_23722 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) ec53842_1252_1_517) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20207 s B

@[reducible] noncomputable def ec53842_1252_1_23724 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20287 s B

@[reducible] noncomputable def ec53842_1252_1_23728 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) ec53842_1252_1_275) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20030 s B

@[reducible] noncomputable def ec53842_1252_1_23729 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) ec53842_1252_1_10) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19937 s B

@[reducible] noncomputable def ec53842_1252_1_23738 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) ec53842_1252_1_108) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19927 s B

@[reducible] noncomputable def ec53842_1252_1_23749 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20383 s B

@[reducible] noncomputable def ec53842_1252_1_23752 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20297 s B

@[reducible] noncomputable def ec53842_1252_1_23913 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20363 s B

@[reducible] noncomputable def ec53842_1252_1_23916 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20073 s B

@[reducible] noncomputable def ec53842_1252_1_23922 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20330 s B

@[reducible] noncomputable def ec53842_1252_1_23923 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20473 s B

@[reducible] noncomputable def ec53842_1252_1_23924 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20306 s B

@[reducible] noncomputable def ec53842_1252_1_23935 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) ec53842_1252_1_95) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20146 s B

@[reducible] noncomputable def ec53842_1252_1_23941 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) ec53842_1252_1_19) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20156 s B

@[reducible] noncomputable def ec53842_1252_1_23942 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20442 s B

@[reducible] noncomputable def ec53842_1252_1_23948 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20222 s B

@[reducible] noncomputable def ec53842_1252_1_23950 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) ec53842_1252_1_258) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19944 s B

@[reducible] noncomputable def ec53842_1252_1_23960 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) ec53842_1252_1_383) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20062 s B

@[reducible] noncomputable def ec53842_1252_1_23975 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_352) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20617 c s p B

@[reducible] noncomputable def ec53842_1252_1_23977 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20694 c s p B

@[reducible] noncomputable def ec53842_1252_1_23978 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_233) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_20479 c s p B

@[reducible] noncomputable def ec53842_1252_1_24003 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23948 s B

@[reducible] noncomputable def ec53842_1252_1_24006 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391717560324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391717560324) ec53842_1252_1_19) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23941 s B

@[reducible] noncomputable def ec53842_1252_1_24008 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23924 s B

@[reducible] noncomputable def ec53842_1252_1_24012 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23913 s B

@[reducible] noncomputable def ec53842_1252_1_24017 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec53842_1252_1_69) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23916 s B

@[reducible] noncomputable def ec53842_1252_1_24021 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23942 s B

@[reducible] noncomputable def ec53842_1252_1_24024 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23923 s B

@[reducible] noncomputable def ec53842_1252_1_24030 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817973080068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817973080068) ec53842_1252_1_258) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23950 s B

@[reducible] noncomputable def ec53842_1252_1_24046 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1080891692628018462732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1080891692628018462732) ec53842_1252_1_383) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23960 s B

@[reducible] noncomputable def ec53842_1252_1_24048 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4642394470355423590391713103880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4642394470355423590391713103880) ec53842_1252_1_95) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23935 s B

@[reducible] noncomputable def ec53842_1252_1_24059 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_23922 s B

@[reducible] noncomputable def ec53842_1252_1_24062 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23977 c s p B

@[reducible] noncomputable def ec53842_1252_1_24063 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_233) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23978 c s p B

@[reducible] noncomputable def ec53842_1252_1_24067 :
    Nat → Nat → Nat.Primes → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70837317968069817968623628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70837317968069817968623628) ec53842_1252_1_352) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23975 c s p B

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end


