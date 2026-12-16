-- Prove2me | Definitions.hex_23.hex_fb.Def_OAIQ844VE113
-- name    : OAIQ844VE113
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:29:45.825594+00:00
-- url     : https://prove2.me/theorems/23fb2fb3-51ab-51cc-92d4-f373d2124a14
-- title:
--   Definitions bundle OAIQ844VE113 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 330 declarations of OpenAI's Lean: 186 definitions and 144 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1065`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1067`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1071`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1093`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_1173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_213`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_228`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_247`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_256`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_266`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_268`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_270` and 146 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE088` and `OAIQ844VE089` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE130`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a4.hex_b6.Def_OAIQ844VE088
import Definitions.hex_1c.hex_24.Def_OAIQ844VE089

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_65

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_73

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_65

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_109 :
    Nat :=
  ec76064_1803_1_84 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_110 :
    Nat :=
  ec76064_1803_1_99 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_130 :
    Nat :=
  ec76064_1803_1_92 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_135 :
    Nat :=
  ec76064_1803_1_101 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_146 :
    Nat :=
  ec76064_1803_1_100 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_147 :
    Nat :=
  ec76064_1803_1_97 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_148 :
    Nat :=
  ec76064_1803_1_85 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_151 :
    Nat :=
  ec76064_1803_1_98 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_155 :
    Nat :=
  ec76064_1803_1_103 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_158

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_158

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_208 :
    Nat :=
  ec76064_1803_1_176 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_212 :
    Nat :=
  ec76064_1803_1_84 ec76064_1803_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_213 :
    Nat :=
  ec76064_1803_1_103 ec76064_1803_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_225 :
    Nat :=
  Nat.mul (nat_lit 5) ec76064_1803_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_228 :
    Nat :=
  ec76064_1803_1_169 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_229 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1803_1_148

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_238 :
    Nat :=
  ec76064_1803_1_100 ec76064_1803_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_247 :
    Nat :=
  ec76064_1803_1_98 ec76064_1803_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_256 :
    Nat :=
  Nat.mul (nat_lit 57) ec76064_1803_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_266 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_268 :
    Nat :=
  ec76064_1803_1_171 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_270 :
    Nat :=
  ec76064_1803_1_97 ec76064_1803_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_271 :
    Nat :=
  Nat.mul (nat_lit 70) ec76064_1803_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_273 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_146

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_147

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_282 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_297 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_301 :
    Nat :=
  ec76064_1803_1_169 ec76064_1803_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_308 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_247

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_313 :
    Nat :=
  ec76064_1803_1_194 ec76064_1803_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_329 :
    Nat :=
  ec76064_1803_1_282 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_331 :
    Nat :=
  Nat.mul (nat_lit 7) ec76064_1803_1_268

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_334 :
    Nat :=
  ec76064_1803_1_171 ec76064_1803_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_336 :
    Nat :=
  ec76064_1803_1_294 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_343 :
    Nat :=
  ec76064_1803_1_176 ec76064_1803_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_365 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 22)) ec76064_1803_1_266

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_386 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec76064_1803_1_273

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_388 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec76064_1803_1_275

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_399 :
    Nat :=
  ec76064_1803_1_194 ec76064_1803_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_414 :
    Nat :=
  ec76064_1803_1_294 ec76064_1803_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_423 :
    Nat :=
  Nat.mul (nat_lit 7) ec76064_1803_1_336

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_424 :
    Nat :=
  ec76064_1803_1_176 ec76064_1803_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_428 :
    Nat :=
  ec76064_1803_1_282 ec76064_1803_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_430 :
    Nat :=
  ec76064_1803_1_171 ec76064_1803_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_439 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_301

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_442 :
    Nat :=
  ec76064_1803_1_169 ec76064_1803_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_448 :
    Nat :=
  Nat.mul (nat_lit 5) ec76064_1803_1_336

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_462 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_343

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_472 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_424

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_480 :
    Nat :=
  ec76064_1803_1_282 ec76064_1803_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_488 :
    Nat :=
  ec76064_1803_1_294 ec76064_1803_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_505 :
    Nat :=
  ec76064_1803_1_294 ec76064_1803_1_142

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_514 :
    Nat :=
  ec76064_1803_1_282 ec76064_1803_1_142

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_526 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_521

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_528 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_521

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_537 :
    Nat :=
  Nat.add ec76064_1803_1_225 ec76064_1803_1_238

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_538 :
    Nat :=
  ec76064_1803_1_526 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_543 :
    Nat :=
  ec76064_1803_1_528 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_545 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_514

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_549 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_532

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_553 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_532

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_555 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1803_1_543

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_556 :
    Nat :=
  ec76064_1803_1_526 ec76064_1803_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_557 :
    Nat :=
  Nat.add ec76064_1803_1_365 ec76064_1803_1_256

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_559 :
    Nat :=
  Nat.add ec76064_1803_1_229 ec76064_1803_1_297

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_561 :
    Nat :=
  ec76064_1803_1_553 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_564 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_538

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_565 :
    Nat :=
  ec76064_1803_1_549 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_566 :
    Nat :=
  ec76064_1803_1_528 ec76064_1803_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_571 :
    Nat :=
  ec76064_1803_1_526 ec76064_1803_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_576 :
    Nat :=
  ec76064_1803_1_528 ec76064_1803_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_579 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_587 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_561

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_588 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_591 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7175)) ec76064_1803_1_564

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_597 :
    Nat :=
  Nat.add ec76064_1803_1_313 ec76064_1803_1_399

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_600 :
    Nat :=
  ec76064_1803_1_526 ec76064_1803_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_601 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_602 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_605 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_579

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_608 :
    Nat :=
  Nat.mul (nat_lit 70) ec76064_1803_1_579

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_610 :
    Nat :=
  Nat.add ec76064_1803_1_442 ec76064_1803_1_334

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_611 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec76064_1803_1_588

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_613 :
    Nat :=
  Nat.add ec76064_1803_1_439 ec76064_1803_1_331

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_614 :
    Nat :=
  ec76064_1803_1_528 ec76064_1803_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_619 :
    Nat :=
  Nat.mul (nat_lit 3) ec76064_1803_1_600

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_620 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_600

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_621 :
    Nat :=
  ec76064_1803_1_528 ec76064_1803_1_211

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_622 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_625 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_601

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_628 :
    Nat :=
  ec76064_1803_1_526 ec76064_1803_1_211

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_629 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_630 :
    Nat :=
  Nat.mul (nat_lit 4) ec76064_1803_1_600

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_634 :
    Nat :=
  Nat.mul (nat_lit 63) ec76064_1803_1_614

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_640 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9500073197960419081679)) ec76064_1803_1_605

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_642 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_610

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_643 :
    Nat → Nat :=
  Nat.add ec76064_1803_1_628

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_646 :
    Nat :=
  Nat.add ec76064_1803_1_480 ec76064_1803_1_448

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_649 :
    Nat :=
  ec76064_1803_1_528 ec76064_1803_1_345

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_651 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_272

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_652 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_272

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_655 :
    Nat :=
  ec76064_1803_1_526 ec76064_1803_1_345

omit [Fintype I] in
theorem ec76064_1803_1_671 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592 ec76064_1803_1_69 ec76064_1803_1_592 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_673 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_302

omit [Fintype I] in
theorem ec76064_1803_1_675 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_676 :
    Nat :=
  ec76064_1803_1_528 ec76064_1803_1_402

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_678 :
    Nat :=
  ec76064_1803_1_526 ec76064_1803_1_402

omit [Fintype I] in
theorem ec76064_1803_1_680 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_681 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_683 :
    Nat :=
  Nat.mul (nat_lit 57) ec76064_1803_1_652

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_687 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_646

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_691 :
    Nat :=
  Nat.add ec76064_1803_1_545 ec76064_1803_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_692 :
    Nat :=
  ec76064_1803_1_528 ec76064_1803_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_694 :
    Nat :=
  ec76064_1803_1_526 ec76064_1803_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_701 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_702 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_703 :
    Nat :=
  Nat.add ec76064_1803_1_488 ec76064_1803_1_505

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_710 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_711 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_712 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_1803_1_692

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_714 :
    Nat :=
  Nat.add ec76064_1803_1_597 ec76064_1803_1_208

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_725 :
    Nat :=
  ec76064_1803_1_553 ec76064_1803_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_726 :
    Nat :=
  ec76064_1803_1_549 ec76064_1803_1_502

omit [Fintype I] in
theorem ec76064_1803_1_755 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727

omit [Fintype I] in
theorem ec76064_1803_1_758 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727 ec76064_1803_1_78 ec76064_1803_1_727 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727

omit [Fintype I] in
theorem ec76064_1803_1_759 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727

omit [Fintype I] in
theorem ec76064_1803_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722

omit [Fintype I] in
theorem ec76064_1803_1_762 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722 ec76064_1803_1_71 ec76064_1803_1_722 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722

omit [Fintype I] in
theorem ec76064_1803_1_763 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722

omit [Fintype I] in
theorem ec76064_1803_1_768 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_756

omit [Fintype I] in
theorem ec76064_1803_1_769 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_756 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_756

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_774 :
    Nat :=
  Nat.add ec76064_1803_1_428 ec76064_1803_1_703

omit [Fintype I] in
theorem ec76064_1803_1_783 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_784 :
    Nat :=
  Nat.add ec76064_1803_1_555 ec76064_1803_1_620

omit [Fintype I] in
theorem ec76064_1803_1_786 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744

omit [Fintype I] in
theorem ec76064_1803_1_787 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744 ec76064_1803_1_65 ec76064_1803_1_744 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_791 :
    Nat :=
  Nat.add ec76064_1803_1_566 ec76064_1803_1_634

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_792 :
    Nat :=
  Nat.add ec76064_1803_1_556 ec76064_1803_1_619

omit [Fintype I] in
theorem ec76064_1803_1_793 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749

omit [Fintype I] in
theorem ec76064_1803_1_795 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_785

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_799 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_774

omit [Fintype I] in
theorem ec76064_1803_1_801 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_785 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_785 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_785

omit [Fintype I] in
theorem ec76064_1803_1_802 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_803 :
    Nat :=
  Nat.add ec76064_1803_1_472 ec76064_1803_1_714

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_806 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 103)) ec76064_1803_1_784

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_811 :
    Nat :=
  Nat.add ec76064_1803_1_625 ec76064_1803_1_608

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_830 :
    Nat :=
  Nat.add ec76064_1803_1_587 ec76064_1803_1_683

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_837 :
    Nat :=
  ec76064_1803_1_643 ec76064_1803_1_630

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_855 :
    Nat :=
  ec76064_1803_1_5 ec76064_1803_1_811

omit [Fintype I] in
theorem ec76064_1803_1_856 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779

omit [Fintype I] in
theorem ec76064_1803_1_867 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 ec76064_1803_1_115 ec76064_1803_1_779 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779

omit [Fintype I] in
theorem ec76064_1803_1_870 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_872 :
    Nat :=
  ec76064_1803_1_643 ec76064_1803_1_655

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_873 :
    Nat :=
  Nat.add ec76064_1803_1_673 ec76064_1803_1_602

omit [Fintype I] in
theorem ec76064_1803_1_881 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_886 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 79)) ec76064_1803_1_830

omit [Fintype I] in
theorem ec76064_1803_1_888 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_869 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_869

omit [Fintype I] in
theorem ec76064_1803_1_891 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_869

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_893 :
    Nat :=
  Nat.add ec76064_1803_1_725 ec76064_1803_1_565

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_896 :
    Nat :=
  ec76064_1803_1_12 ec76064_1803_1_873

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_897 :
    Nat :=
  Nat.add ec76064_1803_1_702 ec76064_1803_1_622

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_898 :
    Nat :=
  Nat.add ec76064_1803_1_621 ec76064_1803_1_694

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_899 :
    Nat :=
  Nat.add ec76064_1803_1_611 ec76064_1803_1_710

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_901 :
    Nat :=
  ec76064_1803_1_12 ec76064_1803_1_893

omit [Fintype I] in
theorem ec76064_1803_1_905 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_909 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_73 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_912 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_73 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_920 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 514)) ec76064_1803_1_899

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_923 :
    Nat :=
  ec76064_1803_1_12 ec76064_1803_1_897

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_925 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec76064_1803_1_898

omit [Fintype I] in
theorem ec76064_1803_1_927 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_928 :
    Nat :=
  Nat.add ec76064_1803_1_712 ec76064_1803_1_678

omit [Fintype I] in
theorem ec76064_1803_1_929 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887

omit [Fintype I] in
theorem ec76064_1803_1_930 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 ec76064_1803_1_158 ec76064_1803_1_887 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887

omit [Fintype I] in
theorem ec76064_1803_1_932 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887

omit [Fintype I] in
theorem ec76064_1803_1_933 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_931 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_931 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_931 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_931

omit [Fintype I] in
theorem ec76064_1803_1_934 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_931 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1803_1_931

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_935 :
    Nat :=
  Nat.add ec76064_1803_1_726 ec76064_1803_1_681

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_936 :
    Nat :=
  Nat.add ec76064_1803_1_711 ec76064_1803_1_701

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_938 :
    Nat :=
  ec76064_1803_1_35 ec76064_1803_1_928

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_952 :
    Nat :=
  ec76064_1803_1_12 ec76064_1803_1_936

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_955 :
    Nat :=
  Nat.add ec76064_1803_1_791 ec76064_1803_1_571

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_957 :
    Nat :=
  ec76064_1803_1_7 ec76064_1803_1_955

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_958 :
    Nat :=
  Nat.add ec76064_1803_1_806 ec76064_1803_1_591

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_959 :
    Nat :=
  Nat.add ec76064_1803_1_649 ec76064_1803_1_792

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_961 :
    Nat :=
  Nat.add ec76064_1803_1_576 ec76064_1803_1_872

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_964 :
    Nat :=
  ec76064_1803_1_7 ec76064_1803_1_959

omit [Fintype I] in
theorem ec76064_1803_1_969 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592 ec76064_1803_1_9 ec76064_1803_1_309 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592 ec76064_1803_1_9 ec76064_1803_1_203 ec76064_1803_1_309 ec76064_1803_1_671

omit [Fintype I] in
theorem ec76064_1803_1_971 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953

omit [Fintype I] in
theorem ec76064_1803_1_972 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953

omit [Fintype I] in
theorem ec76064_1803_1_973 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953

omit [Fintype I] in
theorem ec76064_1803_1_974 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 ec76064_1803_1_218 ec76064_1803_1_953 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_975 :
    Nat :=
  Nat.add ec76064_1803_1_691 ec76064_1803_1_799

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_976 :
    Nat :=
  ec76064_1803_1_7 ec76064_1803_1_961

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_977 :
    Nat :=
  Nat.add ec76064_1803_1_640 ec76064_1803_1_855

omit [Fintype I] in
theorem ec76064_1803_1_978 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_970 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_970 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_970

omit [Fintype I] in
theorem ec76064_1803_1_979 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_970 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_970 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_970

omit [Fintype I] in
theorem ec76064_1803_1_980 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_970 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_970 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_970 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_970

omit [Fintype I] in
theorem ec76064_1803_1_981 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_970 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_970 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_970

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_984 :
    Nat :=
  Nat.add ec76064_1803_1_676 ec76064_1803_1_837

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_988 :
    Nat :=
  ec76064_1803_1_35 ec76064_1803_1_984

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_999 :
    Nat :=
  Nat.add ec76064_1803_1_629 ec76064_1803_1_935

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1004 :
    Nat :=
  ec76064_1803_1_12 ec76064_1803_1_999

omit [Fintype I] in
theorem ec76064_1803_1_1013 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_970 ec76064_1803_1_95 ec76064_1803_1_336 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_970 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_336) :=
  ec76064_1803_1_978 ec76064_1803_1_95 ec76064_1803_1_336

omit [Fintype I] in
theorem ec76064_1803_1_1018 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1020 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_119 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1022 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1025 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_119 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1035 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1024 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1064 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727 ec76064_1803_1_39 ec76064_1803_1_344 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727 ec76064_1803_1_39 ec76064_1803_1_562 ec76064_1803_1_344 ec76064_1803_1_758

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1065 :
    Nat :=
  Nat.add ec76064_1803_1_920 ec76064_1803_1_886

omit [Fintype I] in
theorem ec76064_1803_1_1066 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722 ec76064_1803_1_24 ec76064_1803_1_348 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722 ec76064_1803_1_24 ec76064_1803_1_562 ec76064_1803_1_348 ec76064_1803_1_762

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1067 :
    Nat :=
  Nat.add ec76064_1803_1_896 ec76064_1803_1_923

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1071 :
    Nat :=
  Nat.add ec76064_1803_1_952 ec76064_1803_1_901

omit [Fintype I] in
theorem ec76064_1803_1_1073 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744 ec76064_1803_1_31 ec76064_1803_1_319 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744 ec76064_1803_1_31 ec76064_1803_1_617 ec76064_1803_1_319 ec76064_1803_1_787

omit [Fintype I] in
theorem ec76064_1803_1_1075 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1081 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1085 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1077 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1086 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1077 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1092 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1077 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1093 :
    Nat :=
  Nat.add ec76064_1803_1_925 ec76064_1803_1_964

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1098 :
    Nat :=
  Nat.add ec76064_1803_1_938 ec76064_1803_1_976

omit [Fintype I] in
theorem ec76064_1803_1_1100 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 ec76064_1803_1_56 ec76064_1803_1_729 :=
  ec76064_1803_1_881 ec76064_1803_1_56 ec76064_1803_1_42 ec76064_1803_1_729 ec76064_1803_1_867

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1108 :
    Nat :=
  Nat.add ec76064_1803_1_957 ec76064_1803_1_988

omit [Fintype I] in
theorem ec76064_1803_1_1109 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) ec76064_1803_1_17 ec76064_1803_1_323 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) ec76064_1803_1_17 (ec76064_1803_1_730 I ec_h0) ec76064_1803_1_323 (ec76064_1803_1_905 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1115 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 ec76064_1803_1_49 ec76064_1803_1_775 :=
  ec76064_1803_1_927 ec76064_1803_1_49 ec76064_1803_1_42 ec76064_1803_1_775 ec76064_1803_1_930

omit [Fintype I] in
theorem ec76064_1803_1_1116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_65 (nat_lit 1)) :=
  ec76064_1803_1_786 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360)) ec76064_1803_1_1073

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1121 :
    Nat :=
  Nat.add ec76064_1803_1_977 ec76064_1803_1_1071

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1122 :
    Nat :=
  Nat.add ec76064_1803_1_1004 ec76064_1803_1_1065

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1123 :
    Nat :=
  Nat.add ec76064_1803_1_958 ec76064_1803_1_1098

omit [Fintype I] in
theorem ec76064_1803_1_1124 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_521 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1126 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_521 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1127 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1129 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1130 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1128 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1131 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1128 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1132 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1128 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1133 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_1128 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1135 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1128 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1136 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 ec76064_1803_1_142 ec76064_1803_1_895 :=
  ec76064_1803_1_973 ec76064_1803_1_142 ec76064_1803_1_42 ec76064_1803_1_895 ec76064_1803_1_974

omit [Fintype I] in
theorem ec76064_1803_1_1142 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_73 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_909 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064652)) (ec76064_1803_1_1109 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 ec76064_1803_1_34 ec76064_1803_1_377 :=
  ec76064_1803_1_881 ec76064_1803_1_34 ec76064_1803_1_562 ec76064_1803_1_377 ec76064_1803_1_1100

omit [Fintype I] in
theorem ec76064_1803_1_1150 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) ec76064_1803_1_562 ec76064_1803_1_600 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_562) (Nat.mul n ec76064_1803_1_600) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1128 I ec_h0 B) ec76064_1803_1_562 ec76064_1803_1_600

omit [Fintype I] in
theorem ec76064_1803_1_1153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 ec76064_1803_1_16 ec76064_1803_1_670 :=
  ec76064_1803_1_927 ec76064_1803_1_16 ec76064_1803_1_363 ec76064_1803_1_670 ec76064_1803_1_1115

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1156 :
    Nat :=
  Nat.add ec76064_1803_1_1093 ec76064_1803_1_1108

omit [Fintype I] in
theorem ec76064_1803_1_1157 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) ec76064_1803_1_75 (ec76064_1803_1_820 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1022 I ec_h0 ec76064_1803_1_75 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_820 I ec_h0) (ec76064_1803_1_1018 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1161 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1162 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_532 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1163 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1164 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_532 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1166 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add k l) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1803_1_1165 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1167 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1165 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1168 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1165 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1169 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1165 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1170 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1165 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1171 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1165 I ec_h0 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1165 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1173 :
    Nat :=
  Nat.add ec76064_1803_1_1067 ec76064_1803_1_1122

omit [Fintype I] in
theorem ec76064_1803_1_1176 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 ec76064_1803_1_58 ec76064_1803_1_739 :=
  ec76064_1803_1_973 ec76064_1803_1_58 ec76064_1803_1_363 ec76064_1803_1_739 ec76064_1803_1_1136

omit [Fintype I] in
theorem ec76064_1803_1_1178 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) ec76064_1803_1_111 (ec76064_1803_1_967 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1075 I ec_h0 ec76064_1803_1_111 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_967 I ec_h0) (ec76064_1803_1_1081 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1182 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) ec76064_1803_1_30 (ec76064_1803_1_760 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1022 I ec_h0 ec76064_1803_1_30 ec76064_1803_1_95 (ec76064_1803_1_760 I ec_h0) (ec76064_1803_1_1157 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1184 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 ec76064_1803_1_0 ec76064_1803_1_296 :=
  ec76064_1803_1_973 ec76064_1803_1_0 ec76064_1803_1_617 ec76064_1803_1_296 ec76064_1803_1_1176

omit [Fintype I] in
theorem ec76064_1803_1_1189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_218 (nat_lit 1)) :=
  ec76064_1803_1_972 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348)) ec76064_1803_1_1184

omit [Fintype I] in
theorem ec76064_1803_1_1192 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) ec76064_1803_1_77 (ec76064_1803_1_948 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1075 I ec_h0 ec76064_1803_1_77 ec76064_1803_1_42 (ec76064_1803_1_948 I ec_h0) (ec76064_1803_1_1178 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1195 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_493 (ec76064_1803_1_1117 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1129 I ec_h0 B ec76064_1803_1_493 (ec76064_1803_1_13 B) (ec76064_1803_1_1117 I ec_h0 B) (ec76064_1803_1_1127 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1199 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) ec76064_1803_1_11 ec76064_1803_1_370 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1075 I ec_h0 ec76064_1803_1_11 (ec76064_1803_1_852 I ec_h0) ec76064_1803_1_370 (ec76064_1803_1_1192 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1200 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_502 (ec76064_1803_1_1148 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_502 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_1148 I ec_h0 B) (ec76064_1803_1_1163 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1203 :
    @LT.lt.{0} Real Real.instLT ec76064_1803_1_573 ec76064_1803_1_187 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec76064_1803_1_78 ec76064_1803_1_727 (Nat.add ec76064_1803_1_308 ec76064_1803_1_271) ec76064_1803_1_573 ec76064_1803_1_187 (Nat.mul (nat_lit 10) ec76064_1803_1_213) (Nat.mul (nat_lit 7) ec76064_1803_1_151) (ec76064_1803_1_769 ec76064_1803_1_562 ec76064_1803_1_213 (nat_lit 10) (ec76064_1803_1_759 ec76064_1803_1_39 ec76064_1803_1_562 ec76064_1803_1_344 ec76064_1803_1_758)) (ec76064_1803_1_768 ec76064_1803_1_95 ec76064_1803_1_151 (nat_lit 7) (ec76064_1803_1_755 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec76064_1803_1_1064)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_756 ec76064_1803_1_575 ec76064_1803_1_183 ec76064_1803_1_308 ec76064_1803_1_271 (ec76064_1803_1_768 ec76064_1803_1_562 ec76064_1803_1_247 (nat_lit 100) (ec76064_1803_1_755 ec76064_1803_1_39 ec76064_1803_1_562 ec76064_1803_1_344 ec76064_1803_1_758)) (ec76064_1803_1_769 ec76064_1803_1_95 ec76064_1803_1_155 (nat_lit 70) (ec76064_1803_1_759 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec76064_1803_1_1064)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit [Fintype I] in
theorem ec76064_1803_1_1204 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_402 (ec76064_1803_1_1104 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1129 I ec_h0 B ec76064_1803_1_402 (ec76064_1803_1_550 B) (ec76064_1803_1_1104 I ec_h0) (ec76064_1803_1_1195 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1207 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_595 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749 (Nat.add ec76064_1803_1_384 ec76064_1803_1_546) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_595 (nat_lit 0) (ec76064_1803_1_86 ec76064_1803_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1803_1_797) (ec76064_1803_1_802 ec76064_1803_1_16 ec76064_1803_1_595 ec76064_1803_1_463 ec76064_1803_1_794) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_797 ec76064_1803_1_384 ec76064_1803_1_546 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_797 ec76064_1803_1_250 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_797 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_227 (nat_lit 0) ec76064_1803_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1803_1_797) (ec76064_1803_1_793 (nat_lit 1) ec76064_1803_1_227 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec76064_1803_1_1074) ec76064_1803_1_278)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1803_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec76064_1803_1_227) ec76064_1803_1_595 ec76064_1803_1_220 ec76064_1803_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_797 ec76064_1803_1_227 ec76064_1803_1_129 (nat_lit 2) (ec76064_1803_1_802 (nat_lit 1) ec76064_1803_1_227 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec76064_1803_1_1074)) (ec76064_1803_1_793 ec76064_1803_1_16 ec76064_1803_1_595 ec76064_1803_1_463 ec76064_1803_1_794) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_1803_1_595 ec76064_1803_1_227 Bool.false (nat_lit 2) (nat_lit 0) ec76064_1803_1_583)))

omit [Fintype I] in
theorem ec76064_1803_1_1208 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_345 (ec76064_1803_1_1058 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1129 I ec_h0 B ec76064_1803_1_345 ec76064_1803_1_636 (ec76064_1803_1_1058 I ec_h0) (ec76064_1803_1_1204 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1209 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_813 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_732 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_732 I ec_h0) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec76064_1803_1_732 I ec_h0) ec76064_1803_1_196 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 ((ec76064_1803_1_656 I ec_h0).1 ec76064_1803_1_1207)

omit [Fintype I] in
theorem ec76064_1803_1_1210 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_485 (ec76064_1803_1_1120 I ec_h0 B) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_485 (ec76064_1803_1_525 B) (ec76064_1803_1_1120 I ec_h0 B) (ec76064_1803_1_1200 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1213 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_211 (ec76064_1803_1_1012 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1129 I ec_h0 B ec76064_1803_1_211 (ec76064_1803_1_161 I ec_h0) (ec76064_1803_1_1012 I ec_h0) (ec76064_1803_1_1208 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1214 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_407 (ec76064_1803_1_1112 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_407 (ec76064_1803_1_567 B) (ec76064_1803_1_1112 I ec_h0) (ec76064_1803_1_1210 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1215 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_123 (ec76064_1803_1_947 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1129 I ec_h0 B ec76064_1803_1_123 ec76064_1803_1_562 (ec76064_1803_1_947 I ec_h0) (ec76064_1803_1_1213 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1216 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B)) ec76064_1803_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_521 ec76064_1803_1_123) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1126 I ec_h0 B ec76064_1803_1_123 ec76064_1803_1_562 (ec76064_1803_1_947 I ec_h0) (ec76064_1803_1_1213 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1217 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_67 ec76064_1803_1_596 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1129 I ec_h0 B ec76064_1803_1_67 (ec76064_1803_1_736 I ec_h0) ec76064_1803_1_596 (ec76064_1803_1_1215 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1218 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_302 (ec76064_1803_1_1107 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_302 ec76064_1803_1_42 (ec76064_1803_1_1107 I ec_h0) (ec76064_1803_1_1214 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1219 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76604) ec76064_1803_1_521 (ec76064_1803_1_1119 I ec_h0 B) ec76064_1803_1_2 ec76064_1803_1_360 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1129 I ec_h0 B ec76064_1803_1_2 ec76064_1803_1_188 ec76064_1803_1_360 (ec76064_1803_1_1217 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1220 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_272 (ec76064_1803_1_1094 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_272 (ec76064_1803_1_108 I ec_h0) (ec76064_1803_1_1094 I ec_h0) (ec76064_1803_1_1218 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1221 :
    @LT.lt.{0} Real Real.instLT ec76064_1803_1_104 ec76064_1803_1_187 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec76064_1803_1_115 ec76064_1803_1_779 (Nat.add ec76064_1803_1_613 ec76064_1803_1_642) ec76064_1803_1_104 ec76064_1803_1_187 (Nat.mul (nat_lit 10) ec76064_1803_1_430) (Nat.mul (nat_lit 7) ec76064_1803_1_228) (ec76064_1803_1_888 ec76064_1803_1_42 ec76064_1803_1_430 (nat_lit 10) (ec76064_1803_1_856 ec76064_1803_1_56 ec76064_1803_1_42 ec76064_1803_1_729 ec76064_1803_1_867)) (ec76064_1803_1_891 ec76064_1803_1_95 ec76064_1803_1_228 (nat_lit 7) (ec76064_1803_1_870 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec76064_1803_1_1144)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_869 ec76064_1803_1_613 ec76064_1803_1_642 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_869 ec76064_1803_1_573 ec76064_1803_1_187 ec76064_1803_1_439 ec76064_1803_1_331 (ec76064_1803_1_891 ec76064_1803_1_562 ec76064_1803_1_301 (nat_lit 10) (ec76064_1803_1_870 ec76064_1803_1_34 ec76064_1803_1_562 ec76064_1803_1_377 ec76064_1803_1_1100)) (ec76064_1803_1_888 ec76064_1803_1_95 ec76064_1803_1_268 (nat_lit 7) (ec76064_1803_1_856 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec76064_1803_1_1144)) ec76064_1803_1_1203) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_869 ec76064_1803_1_610 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec76064_1803_1_869 ec76064_1803_1_42 ec76064_1803_1_562 ec76064_1803_1_442 ec76064_1803_1_334 (ec76064_1803_1_870 ec76064_1803_1_56 ec76064_1803_1_42 ec76064_1803_1_729 ec76064_1803_1_867) (ec76064_1803_1_856 ec76064_1803_1_34 ec76064_1803_1_562 ec76064_1803_1_377 ec76064_1803_1_1100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

omit [Fintype I] in
theorem ec76064_1803_1_1222 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_122 (ec76064_1803_1_965 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_122 (ec76064_1803_1_852 I ec_h0) (ec76064_1803_1_965 I ec_h0) (ec76064_1803_1_1220 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1223 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_74 (ec76064_1803_1_834 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_74 ec76064_1803_1_562 (ec76064_1803_1_834 I ec_h0) (ec76064_1803_1_1222 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1224 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_532 ec76064_1803_1_33) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1164 I ec_h0 B ec76064_1803_1_33 ec76064_1803_1_95 (ec76064_1803_1_765 I ec_h0) (ec76064_1803_1_1223 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1225 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38000292791841676369600) ec76064_1803_1_532 (ec76064_1803_1_1155 I ec_h0 B) ec76064_1803_1_33 (ec76064_1803_1_765 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1161 I ec_h0 B ec76064_1803_1_33 ec76064_1803_1_95 (ec76064_1803_1_765 I ec_h0) (ec76064_1803_1_1223 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1226 :
    @LT.lt.{0} Real Real.instLT ec76064_1803_1_645 ec76064_1803_1_189 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 348) ec76064_1803_1_218 ec76064_1803_1_953 (Nat.add ec76064_1803_1_687 ec76064_1803_1_975) ec76064_1803_1_645 ec76064_1803_1_189 (Nat.mul (nat_lit 10) ec76064_1803_1_414) (Nat.mul (nat_lit 57) ec76064_1803_1_329) (ec76064_1803_1_978 ec76064_1803_1_617 ec76064_1803_1_414 (nat_lit 10) (ec76064_1803_1_972 ec76064_1803_1_0 ec76064_1803_1_617 ec76064_1803_1_296 ec76064_1803_1_1176)) (ec76064_1803_1_979 ec76064_1803_1_95 ec76064_1803_1_329 (nat_lit 57) (ec76064_1803_1_971 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348)) ec76064_1803_1_1184)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_980 ec76064_1803_1_687 ec76064_1803_1_975 Bool.false Bool.true (ec76064_1803_1_981 ec76064_1803_1_646 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_1803_1_970 ec76064_1803_1_363 ec76064_1803_1_177 ec76064_1803_1_480 ec76064_1803_1_448 (ec76064_1803_1_971 ec76064_1803_1_58 ec76064_1803_1_363 ec76064_1803_1_739 ec76064_1803_1_1136) (ec76064_1803_1_1013 (nat_lit 5) ec76064_1803_1_1189) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec76064_1803_1_363 ec76064_1803_1_203 ec76064_1803_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76064_1803_1_363 ec76064_1803_1_203 ec76064_1803_1_277) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76064_1803_1_203 ec76064_1803_1_177 ec76064_1803_1_551)))) (ec76064_1803_1_980 ec76064_1803_1_691 ec76064_1803_1_799 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_970 ec76064_1803_1_104 ec76064_1803_1_187 ec76064_1803_1_545 ec76064_1803_1_423 (ec76064_1803_1_979 ec76064_1803_1_42 ec76064_1803_1_514 (nat_lit 10) (ec76064_1803_1_971 ec76064_1803_1_142 ec76064_1803_1_42 ec76064_1803_1_895 ec76064_1803_1_974)) (ec76064_1803_1_1013 (nat_lit 7) ec76064_1803_1_1189) ec76064_1803_1_1221) (ec76064_1803_1_981 ec76064_1803_1_774 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec76064_1803_1_970 ec76064_1803_1_617 ec76064_1803_1_499 ec76064_1803_1_428 ec76064_1803_1_703 (ec76064_1803_1_971 ec76064_1803_1_0 ec76064_1803_1_617 ec76064_1803_1_296 ec76064_1803_1_1176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec76064_1803_1_970 ec76064_1803_1_363 ec76064_1803_1_42 ec76064_1803_1_488 ec76064_1803_1_505 (ec76064_1803_1_972 ec76064_1803_1_58 ec76064_1803_1_363 ec76064_1803_1_739 ec76064_1803_1_1136) (ec76064_1803_1_972 ec76064_1803_1_142 ec76064_1803_1_42 ec76064_1803_1_895 ec76064_1803_1_974)) ec76064_1803_1_956))))

omit [Fintype I] in
theorem ec76064_1803_1_1229 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.mul (Nat.succ (nat_lit 799)) ec76064_1803_1_999) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1170 I ec_h0 B ec76064_1803_1_999 Bool.false (nat_lit 799) (ec76064_1803_1_1166 I ec_h0 B (ec76064_1803_1_852 I ec_h0) (ec76064_1803_1_772 I ec_h0) ec76064_1803_1_629 ec76064_1803_1_935 (ec76064_1803_1_1162 I ec_h0 B ec76064_1803_1_122 (ec76064_1803_1_852 I ec_h0) (ec76064_1803_1_965 I ec_h0) (ec76064_1803_1_1220 I ec_h0 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_1165 I ec_h0 B) (ec76064_1803_1_735 I ec_h0) ec76064_1803_1_42 ec76064_1803_1_726 ec76064_1803_1_681 (ec76064_1803_1_1164 I ec_h0 B ec76064_1803_1_502 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_1148 I ec_h0 B) (ec76064_1803_1_1163 I ec_h0 B)) (ec76064_1803_1_1164 I ec_h0 B ec76064_1803_1_302 ec76064_1803_1_42 (ec76064_1803_1_1107 I ec_h0) (ec76064_1803_1_1214 I ec_h0 B))) (ec76064_1803_1_1209 I ec_h0))

omit [Fintype I] in
theorem ec76064_1803_1_1230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_785 (Nat.add ec76064_1803_1_365 ec76064_1803_1_256) Bool.true :=
  ec76064_1803_1_801 ec76064_1803_1_645 ec76064_1803_1_189 ec76064_1803_1_365 ec76064_1803_1_256 (ec76064_1803_1_795 ec76064_1803_1_617 ec76064_1803_1_212 (nat_lit 10) (ec76064_1803_1_783 ec76064_1803_1_31 ec76064_1803_1_617 ec76064_1803_1_319 ec76064_1803_1_787)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_785 ec76064_1803_1_95 ec76064_1803_1_110 (nat_lit 57) ec76064_1803_1_1116) ec76064_1803_1_1226

omit [Fintype I] in
theorem ec76064_1803_1_1231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_785 ec76064_1803_1_383 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_785 (Nat.add ec76064_1803_1_557 ec76064_1803_1_383) (Bool.or Bool.true Bool.true) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_785 ec76064_1803_1_557 ec76064_1803_1_383 Bool.true Bool.true ec76064_1803_1_1230

omit [Fintype I] in
theorem ec76064_1803_1_1232 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add ec76064_1803_1_806 ec76064_1803_1_591) (Bool.or Bool.true Bool.true) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1130 I ec_h0 B ec76064_1803_1_806 ec76064_1803_1_591 Bool.true Bool.true (ec76064_1803_1_1135 I ec_h0 B ec76064_1803_1_784 Bool.true (nat_lit 103) (ec76064_1803_1_1132 I ec_h0 B ec76064_1803_1_190 ec76064_1803_1_575 ec76064_1803_1_555 ec76064_1803_1_620 (ec76064_1803_1_1131 I ec_h0 B ec76064_1803_1_95 ec76064_1803_1_543 (nat_lit 69) (ec76064_1803_1_1124 I ec_h0 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76604)) (ec76064_1803_1_1219 I ec_h0 B))) (ec76064_1803_1_1150 I ec_h0 B (nat_lit 100) (ec76064_1803_1_1216 I ec_h0 B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec76064_1803_1_1135 I ec_h0 B ec76064_1803_1_564 Bool.true (nat_lit 7175) (ec76064_1803_1_1132 I ec_h0 B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_1128 I ec_h0 B)) (ec76064_1803_1_1126 I ec_h0 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76604)) (ec76064_1803_1_1219 I ec_h0 B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] in
theorem ec76064_1803_1_1233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_785 (Nat.add ec76064_1803_1_557 ec76064_1803_1_383) (Bool.or Bool.true Bool.true) :=
  ec76064_1803_1_1231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_785 ec76064_1803_1_266 Bool.true (nat_lit 22) (ec76064_1803_1_801 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1803_1_785) ec76064_1803_1_1116 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] in
theorem ec76064_1803_1_1234 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) ec76064_1803_1_1065 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add ec76064_1803_1_1004 ec76064_1803_1_1065) (Bool.or Bool.false Bool.true) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1168 I ec_h0 B ec76064_1803_1_1004 ec76064_1803_1_1065 Bool.false Bool.true (ec76064_1803_1_1229 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1236 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) ec76064_1803_1_1098 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add ec76064_1803_1_958 ec76064_1803_1_1098) (Bool.or Bool.true Bool.false) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1130 I ec_h0 B ec76064_1803_1_958 ec76064_1803_1_1098 Bool.true Bool.false (ec76064_1803_1_1232 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1237 :
    @LT.lt.{0} Real Real.instLT ec76064_1803_1_617 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec76064_1803_1_95) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 360) ec76064_1803_1_65 ec76064_1803_1_744 (Nat.add ec76064_1803_1_557 ec76064_1803_1_383) ec76064_1803_1_617 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec76064_1803_1_95) (ec76064_1803_1_99 ec76064_1803_1_31) (Nat.mul (nat_lit 8) ec76064_1803_1_109) (ec76064_1803_1_786 ec76064_1803_1_31 ec76064_1803_1_617 ec76064_1803_1_319 ec76064_1803_1_787) (ec76064_1803_1_795 ec76064_1803_1_95 ec76064_1803_1_109 (nat_lit 8) (ec76064_1803_1_783 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360)) ec76064_1803_1_1073)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) ec76064_1803_1_1233

omit [Fintype I] in
theorem ec76064_1803_1_1238 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add ec76064_1803_1_952 ec76064_1803_1_901) (Bool.or Bool.false Bool.false) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1168 I ec_h0 B ec76064_1803_1_952 ec76064_1803_1_901 Bool.false Bool.false (ec76064_1803_1_1170 I ec_h0 B ec76064_1803_1_936 Bool.false (nat_lit 799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1803_1_1165 I ec_h0 B) (ec76064_1803_1_525 B) (ec76064_1803_1_567 B) ec76064_1803_1_711 ec76064_1803_1_701 (ec76064_1803_1_1162 I ec_h0 B ec76064_1803_1_485 (ec76064_1803_1_525 B) (ec76064_1803_1_1120 I ec_h0 B) (ec76064_1803_1_1200 I ec_h0 B)) (ec76064_1803_1_1164 I ec_h0 B ec76064_1803_1_407 (ec76064_1803_1_567 B) (ec76064_1803_1_1112 I ec_h0) (ec76064_1803_1_1210 I ec_h0 B)) (ec76064_1803_1_548 B))) (ec76064_1803_1_1170 I ec_h0 B ec76064_1803_1_893 Bool.false (nat_lit 799) (ec76064_1803_1_1166 I ec_h0 B (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_730 I ec_h0) ec76064_1803_1_725 ec76064_1803_1_565 (ec76064_1803_1_1162 I ec_h0 B ec76064_1803_1_502 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_1148 I ec_h0 B) (ec76064_1803_1_1163 I ec_h0 B)) (ec76064_1803_1_1164 I ec_h0 B (nat_lit 1) (ec76064_1803_1_730 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38000292791841676369600)) (ec76064_1803_1_1225 I ec_h0 B)) (ec76064_1803_1_667 I ec_h0)))

omit [Fintype I] in
theorem ec76064_1803_1_1245 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add ec76064_1803_1_640 ec76064_1803_1_855) (Bool.or Bool.true Bool.true) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1168 I ec_h0 B ec76064_1803_1_640 ec76064_1803_1_855 Bool.true Bool.true (ec76064_1803_1_1170 I ec_h0 B ec76064_1803_1_605 Bool.true (nat_lit 9500073197960419081679) (ec76064_1803_1_1171 I ec_h0 B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1803_1_1165 I ec_h0 B)) (ec76064_1803_1_1224 I ec_h0 B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec76064_1803_1_1170 I ec_h0 B ec76064_1803_1_811 Bool.true (nat_lit 7) (ec76064_1803_1_1171 I ec_h0 B ec76064_1803_1_575 ec76064_1803_1_183 ec76064_1803_1_625 ec76064_1803_1_608 (ec76064_1803_1_1169 I ec_h0 B ec76064_1803_1_562 ec76064_1803_1_601 (nat_lit 100) (ec76064_1803_1_1162 I ec_h0 B ec76064_1803_1_74 ec76064_1803_1_562 (ec76064_1803_1_834 I ec_h0) (ec76064_1803_1_1222 I ec_h0 B))) (ec76064_1803_1_1167 I ec_h0 B ec76064_1803_1_95 ec76064_1803_1_579 (nat_lit 70) (ec76064_1803_1_1224 I ec_h0 B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))

omit [Fintype I] in
theorem ec76064_1803_1_1248 :
    @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec76064_1803_1_617) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) ec76064_1803_1_95) :=
  ec76064_1803_1_46 (nat_lit 0) (nat_lit 3) ec76064_1803_1_617 ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec76064_1803_1_158 ec76064_1803_1_887 (Nat.add ec76064_1803_1_462 ec76064_1803_1_803) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_617 (nat_lit 0) (ec76064_1803_1_194 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1803_1_931) (ec76064_1803_1_932 (nat_lit 1) ec76064_1803_1_617 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec76064_1803_1_1153) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_933 ec76064_1803_1_462 ec76064_1803_1_803 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_931 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_363 (nat_lit 0) ec76064_1803_1_343 ec76064_1803_1_934 (ec76064_1803_1_929 ec76064_1803_1_16 ec76064_1803_1_363 ec76064_1803_1_670 ec76064_1803_1_1115) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_203 ec76064_1803_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec76064_1803_1_69 ec76064_1803_1_592 (Nat.add ec76064_1803_1_386 ec76064_1803_1_537) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_203 (nat_lit 0) (ec76064_1803_1_101 ec76064_1803_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1803_1_682) (ec76064_1803_1_680 ec76064_1803_1_9 ec76064_1803_1_203 ec76064_1803_1_309 ec76064_1803_1_671) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_682 ec76064_1803_1_386 ec76064_1803_1_537 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_682 ec76064_1803_1_273 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_682 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1803_1_682) (ec76064_1803_1_675 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec76064_1803_1_969) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1803_1_682 ec76064_1803_1_177 ec76064_1803_1_203 ec76064_1803_1_225 ec76064_1803_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_682 ec76064_1803_1_95 ec76064_1803_1_135 (nat_lit 5) (ec76064_1803_1_680 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec76064_1803_1_969)) (ec76064_1803_1_675 ec76064_1803_1_9 ec76064_1803_1_203 ec76064_1803_1_309 ec76064_1803_1_671) ec76064_1803_1_551))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_1803_1_363 ec76064_1803_1_203 ec76064_1803_1_277))) (ec76064_1803_1_933 ec76064_1803_1_472 ec76064_1803_1_714 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_1803_1_931 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_42 (nat_lit 0) ec76064_1803_1_424 ec76064_1803_1_934 (ec76064_1803_1_929 ec76064_1803_1_49 ec76064_1803_1_42 ec76064_1803_1_775 ec76064_1803_1_930) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_562 ec76064_1803_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec76064_1803_1_71 ec76064_1803_1_722 (Nat.add ec76064_1803_1_388 ec76064_1803_1_559) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_562 (nat_lit 0) (ec76064_1803_1_85 ec76064_1803_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1803_1_757) (ec76064_1803_1_763 ec76064_1803_1_24 ec76064_1803_1_562 ec76064_1803_1_348 ec76064_1803_1_762) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_757 ec76064_1803_1_388 ec76064_1803_1_559 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_757 ec76064_1803_1_275 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_1803_1_757 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1803_1_757) (ec76064_1803_1_761 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec76064_1803_1_1066) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_757 ec76064_1803_1_190 ec76064_1803_1_575 ec76064_1803_1_229 ec76064_1803_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_757 ec76064_1803_1_95 ec76064_1803_1_148 (nat_lit 69) (ec76064_1803_1_763 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec76064_1803_1_1066)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_757 ec76064_1803_1_562 ec76064_1803_1_270 (nat_lit 100) (ec76064_1803_1_761 ec76064_1803_1_24 ec76064_1803_1_562 ec76064_1803_1_348 ec76064_1803_1_762)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_1803_1_42 ec76064_1803_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1803_1_931 ec76064_1803_1_499 ec76064_1803_1_617 ec76064_1803_1_597 ec76064_1803_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec76064_1803_1_931 ec76064_1803_1_363 ec76064_1803_1_42 ec76064_1803_1_313 ec76064_1803_1_399 (ec76064_1803_1_932 ec76064_1803_1_16 ec76064_1803_1_363 ec76064_1803_1_670 ec76064_1803_1_1115) (ec76064_1803_1_932 ec76064_1803_1_49 ec76064_1803_1_42 ec76064_1803_1_775 ec76064_1803_1_930)) (ec76064_1803_1_929 (nat_lit 1) ec76064_1803_1_617 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec76064_1803_1_1153) ec76064_1803_1_956)))) ec76064_1803_1_1237

omit [Fintype I] in
theorem ec76064_1803_1_1249 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) ec76064_1803_1_1071 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add ec76064_1803_1_977 ec76064_1803_1_1071) (Bool.or Bool.true Bool.false) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1168 I ec_h0 B ec76064_1803_1_977 ec76064_1803_1_1071 Bool.true Bool.false (ec76064_1803_1_1245 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1264 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add ec76064_1803_1_649 ec76064_1803_1_792) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1132 I ec_h0 B ec76064_1803_1_636 ec76064_1803_1_686 ec76064_1803_1_649 ec76064_1803_1_792 (ec76064_1803_1_1124 I ec_h0 B ec76064_1803_1_345 ec76064_1803_1_636 (ec76064_1803_1_1058 I ec_h0) (ec76064_1803_1_1204 I ec_h0 B)) (ec76064_1803_1_1133 I ec_h0 B ec76064_1803_1_188 ec76064_1803_1_572 ec76064_1803_1_556 ec76064_1803_1_619 (ec76064_1803_1_1126 I ec_h0 B ec76064_1803_1_2 ec76064_1803_1_188 ec76064_1803_1_360 (ec76064_1803_1_1217 I ec_h0 B)) (ec76064_1803_1_1150 I ec_h0 B (nat_lit 3) (ec76064_1803_1_1216 I ec_h0 B))) ec76064_1803_1_1248

omit [Fintype I] in
theorem ec76064_1803_1_1266 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.mul (Nat.succ (nat_lit 174)) ec76064_1803_1_959) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1135 I ec_h0 B ec76064_1803_1_959 Bool.true (nat_lit 174) (ec76064_1803_1_1264 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1270 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add ec76064_1803_1_977 ec76064_1803_1_1071) (Bool.or Bool.true Bool.false) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1249 I ec_h0 B (ec76064_1803_1_1238 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1271 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) ec76064_1803_1_1173 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1165 I ec_h0 B) (Nat.add ec76064_1803_1_1121 ec76064_1803_1_1173) (Bool.or Bool.true Bool.true) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1168 I ec_h0 B ec76064_1803_1_1121 ec76064_1803_1_1173 Bool.true Bool.true (ec76064_1803_1_1270 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1277 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1085 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1291 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) ec76064_1803_1_30 (ec76064_1803_1_760 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1182 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1307 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_905 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1309 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1035 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1310 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) ec76064_1803_1_75 (ec76064_1803_1_820 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1157 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1314 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) ec76064_1803_1_111 (ec76064_1803_1_967 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1178 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1318 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) ec76064_1803_1_77 (ec76064_1803_1_948 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1192 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1325 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_73 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1142 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1328 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1081 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1330 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064652) ec76064_1803_1_73 (ec76064_1803_1_836 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_73 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_912 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1345 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064692) ec76064_1803_1_119 (ec76064_1803_1_1014 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_119 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1025 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1348 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1092 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1350 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_813 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_732 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1209 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1356 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1086 I ec_h0

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


