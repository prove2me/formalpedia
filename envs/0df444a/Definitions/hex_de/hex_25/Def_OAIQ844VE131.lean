-- Prove2me | Definitions.hex_de.hex_25.Def_OAIQ844VE131
-- name    : OAIQ844VE131
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:35:29.788752+00:00
-- url     : https://prove2.me/theorems/de25862e-625d-534d-a55b-8c04ab90e4a7
-- title:
--   Definitions bundle OAIQ844VE131 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 378 declarations of OpenAI's Lean: 191 definitions and 187 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1014`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1031`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1041`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1046`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1060`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1073`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1081`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1236`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1251`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1273`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1291`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1305`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1307`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1318` and 151 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE112`, `OAIQ844VE116` and `OAIQ844VE117` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE148`, `OAIQ844VE150`, `OAIQ844VE151` and `OAIQ844VE152`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_32.hex_5f.Def_OAIQ844VE112
import Definitions.hex_32.hex_6f.Def_OAIQ844VE116
import Definitions.hex_67.hex_bd.Def_OAIQ844VE117

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

lemma degree_code' (i) : (a.code i).totalDegree ≤ K * B + 1 :=
  (a.degree_code g i).trans (a.step g _)

omit g in
@[reducible] noncomputable def ec48127_5092_1_238 :
    Nat :=
  ec48127_5092_1_152 ec48127_5092_1_24

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec76064_2162_1_213 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_328 :
    Nat :=
  ec76064_2162_1_213 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_269

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_336 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_294

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_338 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_286

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_340 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_275

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_341 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_275

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_344 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_294

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_345 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_269

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_346 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_286

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_348 :
    Nat :=
  ec76064_2162_1_340 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_357 :
    Nat :=
  ec76064_2162_1_338 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_378 :
    Nat :=
  ec76064_2162_1_336 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_423 :
    Nat :=
  ec76064_2162_1_334 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_456 :
    Nat :=
  ec76064_2162_1_345 ec76064_2162_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_458 :
    Nat :=
  ec76064_2162_1_336 ec76064_2162_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_462 :
    Nat :=
  Nat.mul (nat_lit 393) ec76064_2162_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_469 :
    Nat :=
  ec76064_2162_1_346 ec76064_2162_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_472 :
    Nat :=
  ec76064_2162_1_344 ec76064_2162_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_484 :
    Nat :=
  ec76064_2162_1_334 ec76064_2162_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_488 :
    Nat :=
  ec76064_2162_1_341 ec76064_2162_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_507 :
    Nat :=
  Nat.mul (nat_lit 409) ec76064_2162_1_488

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_509 :
    Nat :=
  ec76064_2162_1_341 ec76064_2162_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_510 :
    Nat :=
  ec76064_2162_1_340 ec76064_2162_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_517 :
    Nat :=
  ec76064_2162_1_345 ec76064_2162_1_117

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_520 :
    Nat :=
  Nat.mul (nat_lit 16) ec76064_2162_1_456

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_527 :
    Nat :=
  ec76064_2162_1_346 ec76064_2162_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_529 :
    Nat :=
  ec76064_2162_1_336 ec76064_2162_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_549 :
    Nat :=
  ec76064_2162_1_346 ec76064_2162_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_555 :
    Nat :=
  Nat.mul (nat_lit 16) ec76064_2162_1_510

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_558 :
    Nat :=
  ec76064_2162_1_336 ec76064_2162_1_205

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_566 :
    Nat :=
  ec76064_2162_1_340 ec76064_2162_1_165

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_568 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_517

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_572 :
    Nat :=
  ec76064_2162_1_338 ec76064_2162_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_573 :
    Nat :=
  ec76064_2162_1_345 ec76064_2162_1_167

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_602 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_549

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_649 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_642

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_651 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_642

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_659 :
    Nat :=
  ec76064_2162_1_651 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_674 :
    Nat :=
  ec76064_2162_1_649 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_2162_1_678 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R) ec76064_2162_1_109 (ec76064_2162_1_571 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_691 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_693 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_701 :
    Nat :=
  Nat.add ec76064_2162_1_378 ec76064_2162_1_458

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_725 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_728 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_128

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_731 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_701

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_740 :
    Nat :=
  Nat.add ec76064_2162_1_348 ec76064_2162_1_566

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_744 :
    Nat :=
  Nat.add ec76064_2162_1_462 ec76064_2162_1_520

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_747 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_175

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_751 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_175

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_767 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_768 :
    Nat :=
  Nat.add ec76064_2162_1_572 ec76064_2162_1_469

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_778 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_258

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_789 :
    Nat :=
  Nat.add ec76064_2162_1_507 ec76064_2162_1_555

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_791 :
    Nat :=
  Nat.add ec76064_2162_1_529 ec76064_2162_1_558

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_792 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_363

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_796 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_363

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_797 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_801 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_807 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_448

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_810 :
    Nat :=
  ec76064_2162_1_801 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_811 :
    Nat :=
  Nat.add ec76064_2162_1_527 ec76064_2162_1_602

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_815 :
    Nat :=
  Nat.add ec76064_2162_1_573 ec76064_2162_1_568

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_817 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_448

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_818 :
    Nat :=
  ec76064_2162_1_797 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_832 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_533

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_836 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_818

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_839 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_533

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_842 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_843 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_861 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_2162_1_832

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_863 :
    Nat :=
  Nat.mul (nat_lit 4) ec76064_2162_1_839

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_864 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_869 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_871 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_561

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_873 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_561

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_890 :
    Nat :=
  ec76064_2162_1_70 ec76064_2162_1_836

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_893 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_166

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_894 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_2162_1_864

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_895 :
    Nat :=
  ec76064_2162_1_651 ec76064_2162_1_603

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_900 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_166

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_902 :
    Nat :=
  ec76064_2162_1_649 ec76064_2162_1_603

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_917 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_291

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_925 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_291

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_931 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_414

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_941 :
    Nat :=
  Nat.add ec76064_2162_1_509 ec76064_2162_1_740

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_946 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_414

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_953 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_489

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_969 :
    Nat :=
  Nat.add ec76064_2162_1_357 ec76064_2162_1_811

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_972 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_489

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_997 :
    Nat :=
  Nat.add ec76064_2162_1_472 ec76064_2162_1_791

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1001 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_941

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1014 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1015 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1024 :
    Nat :=
  Nat.add ec76064_2162_1_484 ec76064_2162_1_815

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1025 :
    Nat :=
  Nat.add ec76064_2162_1_659 ec76064_2162_1_693

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1027 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_997

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1031 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_567

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1033 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_2162_1_1015

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1041 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_567

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1046 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_1024

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1056 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_583

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1060 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_583

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1073 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_622

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1081 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_622

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1128 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_667

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1141 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_667

omit [Fintype I] in
theorem ec76064_2162_1_1152 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 ec76064_2162_1_1037 ec76064_2162_1_125 ec76064_2162_1_1037 :=
  ec76064_2162_1_176 ec76064_2162_1_1037

omit [Fintype I] in
theorem ec76064_2162_1_1156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 ec76064_2162_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 ec76064_2162_1_1037) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_125 d) :=
  ec76064_2162_1_197 ec76064_2162_1_1037

omit [Fintype I] in
theorem ec76064_2162_1_1159 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 ec76064_2162_1_1037 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 ec76064_2162_1_1037) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_125 d) :=
  ec76064_2162_1_162 ec76064_2162_1_1037

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1168 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1170 :
    Nat :=
  Nat.add ec76064_2162_1_778 ec76064_2162_1_728

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1171 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1174 :
    Nat :=
  Nat.add ec76064_2162_1_691 ec76064_2162_1_796

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1175 :
    Nat :=
  Nat.add ec76064_2162_1_674 ec76064_2162_1_817

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1186 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_723

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1189 :
    Nat :=
  Nat.add ec76064_2162_1_747 ec76064_2162_1_767

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1196 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_723

omit [Fintype I] in
theorem ec76064_2162_1_1199 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 103022656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 103022656) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_204 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)

omit [Fintype I] in
theorem ec76064_2162_1_1200 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R) ec76064_2162_1_204 (ec76064_2162_1_1050 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)

omit [Fintype I] in
theorem ec76064_2162_1_1202 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 103022656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 103022656) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_204 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)

omit [Fintype I] in
theorem ec76064_2162_1_1203 :
    ∀ (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1201 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1201 R) (Nat.mul (Nat.succ n) k) s :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1201 R)

omit [Fintype I] in
theorem ec76064_2162_1_1204 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1201 R) (Nat.add k l) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1201 R)

omit [Fintype I] in
theorem ec76064_2162_1_1207 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1201 R)

omit [Fintype I] in
theorem ec76064_2162_1_1208 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1201 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1210 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_752

omit [Fintype I] in
theorem ec76064_2162_1_1212 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R) ec76064_2162_1_80 ec76064_2162_1_352 :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R) ec76064_2162_1_80 R ec76064_2162_1_352 (ec76064_2162_1_678 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1216 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_752

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1222 :
    Nat :=
  ec76064_2162_1_801 ec76064_2162_1_777

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1223 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_1210

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1224 :
    Nat :=
  ec76064_2162_1_797 ec76064_2162_1_777

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1229 :
    Nat :=
  Nat.add ec76064_2162_1_817 ec76064_2162_1_751

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1236 :
    Nat :=
  Nat.mul (nat_lit 4) ec76064_2162_1_1222

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1251 :
    Nat :=
  Nat.add ec76064_2162_1_725 ec76064_2162_1_895

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1273 :
    Nat :=
  Nat.add ec76064_2162_1_792 ec76064_2162_1_871

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1280 :
    Nat :=
  Nat.add ec76064_2162_1_810 ec76064_2162_1_869

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1291 :
    Nat :=
  Nat.add ec76064_2162_1_807 ec76064_2162_1_863

omit [Fintype I] in
theorem ec76064_2162_1_1304 :
    ∀ (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) ec76064_2162_1_150 ec76064_2162_1_328 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1201 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_2162_1_150) (Nat.mul n ec76064_2162_1_328) :=
  fun (R : Real) ↦ ec76064_2162_1_1207 R ec76064_2162_1_150 ec76064_2162_1_328

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1305 :
    Nat :=
  ec76064_2162_1_51 ec76064_2162_1_1291

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1307 :
    Nat :=
  ec76064_2162_1_70 ec76064_2162_1_1280

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1313 :
    Nat :=
  Nat.add ec76064_2162_1_731 ec76064_2162_1_1027

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1315 :
    Nat :=
  Nat.add ec76064_2162_1_861 ec76064_2162_1_873

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1318 :
    Nat :=
  Nat.add ec76064_2162_1_768 ec76064_2162_1_969

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1325 :
    Nat :=
  Nat.add ec76064_2162_1_744 ec76064_2162_1_1046

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1327 :
    Nat :=
  Nat.add ec76064_2162_1_789 ec76064_2162_1_1001

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1332 :
    Nat :=
  Nat.add ec76064_2162_1_931 ec76064_2162_1_843

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1341 :
    Nat :=
  ec76064_2162_1_55 ec76064_2162_1_1332

omit [Fintype I] in
theorem ec76064_2162_1_1347 :
    ∀ (M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M) ec76064_2162_1_286 (ec76064_2162_1_1297 M) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M)

omit [Fintype I] in
theorem ec76064_2162_1_1348 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_286 d) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M)

omit [Fintype I] in
theorem ec76064_2162_1_1353 :
    ∀ (M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1350 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1350 M) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1350 M) (Nat.add k l) Bool.false :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1350 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1364 :
    Nat :=
  Nat.add ec76064_2162_1_953 ec76064_2162_1_925

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1366 :
    Nat :=
  Nat.add ec76064_2162_1_902 ec76064_2162_1_1025

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1372 :
    Nat :=
  Nat.add ec76064_2162_1_894 ec76064_2162_1_1033

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1376 :
    Nat :=
  Nat.add ec76064_2162_1_1041 ec76064_2162_1_893

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1378 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1364

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1385 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1376

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1386 :
    Nat :=
  ec76064_2162_1_2 ec76064_2162_1_1372

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1391 :
    Nat :=
  Nat.add ec76064_2162_1_917 ec76064_2162_1_1056

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1395 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1391

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1396 :
    Nat :=
  Nat.add ec76064_2162_1_900 ec76064_2162_1_1168

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1403 :
    Nat :=
  Nat.add ec76064_2162_1_864 ec76064_2162_1_1216

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1404 :
    Nat :=
  Nat.add ec76064_2162_1_842 ec76064_2162_1_1224

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1407 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1396

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1410 :
    Nat :=
  ec76064_2162_1_55 ec76064_2162_1_1404

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1412 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1403

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1432 :
    Nat :=
  Nat.add ec76064_2162_1_1216 ec76064_2162_1_972

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1439 :
    Nat :=
  Nat.add ec76064_2162_1_1081 ec76064_2162_1_1128

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1440 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1432

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1443 :
    Nat :=
  Nat.add ec76064_2162_1_1031 ec76064_2162_1_1216

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1446 :
    Nat :=
  Nat.add ec76064_2162_1_1223 ec76064_2162_1_1014

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1462 :
    Nat :=
  Nat.add ec76064_2162_1_1171 ec76064_2162_1_1196

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1463 :
    Nat :=
  Nat.add ec76064_2162_1_1073 ec76064_2162_1_1224

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1469 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1463

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1470 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1462

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1480 :
    Nat :=
  Nat.add ec76064_2162_1_1236 ec76064_2162_1_1186

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1500 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1480

omit [Fintype I] in
theorem ec76064_2162_1_1506 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_125 d) :=
  fun (K b : Real) ↦ ec76064_2162_1_197 (ec76064_2162_1_1474 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1507 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_176 (ec76064_2162_1_1474 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1508 :
    Nat :=
  Nat.add ec76064_2162_1_1174 ec76064_2162_1_1273

omit [Fintype I] in
theorem ec76064_2162_1_1510 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_125 d) :=
  fun (K b : Real) ↦ ec76064_2162_1_162 (ec76064_2162_1_1474 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1517 :
    Nat :=
  Nat.add ec76064_2162_1_1251 ec76064_2162_1_1229

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1527 :
    Nat :=
  Nat.add ec76064_2162_1_1170 ec76064_2162_1_1305

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1535 :
    Nat :=
  Nat.add ec76064_2162_1_1395 ec76064_2162_1_890

omit [Fintype I] in
theorem ec76064_2162_1_1556 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_125 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_162 (ec76064_2162_1_1538 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1558 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_125 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_197 (ec76064_2162_1_1538 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1562 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_176 (ec76064_2162_1_1538 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1564 :
    Nat :=
  Nat.add ec76064_2162_1_1366 ec76064_2162_1_1175

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1603 :
    Nat :=
  Nat.add ec76064_2162_1_1446 ec76064_2162_1_946

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1616 :
    Nat :=
  ec76064_2162_1_55 ec76064_2162_1_1603

omit [Fintype I] in
theorem ec76064_2162_1_1620 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 ec76064_2162_1_1037 ec76064_2162_1_29 ec76064_2162_1_410 :=
  ec76064_2162_1_161 ec76064_2162_1_1037 ec76064_2162_1_29 ec76064_2162_1_819 ec76064_2162_1_410 ec76064_2162_1_1152

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1623 :
    Nat :=
  Nat.add ec76064_2162_1_1060 ec76064_2162_1_1439

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1627 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1623

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1631 :
    Nat :=
  Nat.add ec76064_2162_1_1141 ec76064_2162_1_1443

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1637 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1631

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1647 :
    Nat :=
  Nat.add ec76064_2162_1_1307 ec76064_2162_1_1407

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1659 :
    Nat :=
  Nat.add ec76064_2162_1_1412 ec76064_2162_1_1341

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1665 :
    Nat :=
  Nat.add ec76064_2162_1_1189 ec76064_2162_1_1517

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1678 :
    Nat :=
  Nat.add ec76064_2162_1_1440 ec76064_2162_1_1386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1707 :
    Nat :=
  Nat.add ec76064_2162_1_1315 ec76064_2162_1_1564

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1730 :
    Nat :=
  Nat.add ec76064_2162_1_1470 ec76064_2162_1_1500

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1731 :
    Nat :=
  Nat.add ec76064_2162_1_1378 ec76064_2162_1_1616

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1738 :
    Nat :=
  Nat.add ec76064_2162_1_1385 ec76064_2162_1_1637

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1739 :
    Nat :=
  Nat.add ec76064_2162_1_1410 ec76064_2162_1_1627

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1778 :
    Nat :=
  Nat.add ec76064_2162_1_1535 ec76064_2162_1_1647

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1786 :
    Nat :=
  Nat.add ec76064_2162_1_1527 ec76064_2162_1_1665

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1791 :
    Nat :=
  Nat.add ec76064_2162_1_1508 ec76064_2162_1_1707

omit [Fintype I] in
theorem ec76064_2162_1_1798 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) ec76064_2162_1_29 (ec76064_2162_1_1293 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_161 (ec76064_2162_1_1474 K b) ec76064_2162_1_29 (ec76064_2162_1_932 K b) (ec76064_2162_1_1293 K b) (ec76064_2162_1_1507 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1801 :
    Nat :=
  Nat.add ec76064_2162_1_1469 ec76064_2162_1_1738

omit [Fintype I] in
theorem ec76064_2162_1_1802 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1804 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_642 d) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1805 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_642 d) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1807 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) d t :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1808 :
    ∀ (K b : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add k l) (Bool.or s t) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1803 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1809 :
    ∀ (K b x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1803 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1803 K b) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add k l) Bool.false :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_1803 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1810 :
    ∀ (K b x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1803 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1803 K b) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add k l) Bool.false :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1803 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1817 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) ec76064_2162_1_29 (ec76064_2162_1_1153 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_161 (ec76064_2162_1_1538 K b R) ec76064_2162_1_29 (ec76064_2162_1_1312 K b R) (ec76064_2162_1_1153 K b R) (ec76064_2162_1_1562 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1821 :
    Nat :=
  Nat.add ec76064_2162_1_1730 ec76064_2162_1_1659

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1823 :
    Nat :=
  Nat.add ec76064_2162_1_1731 ec76064_2162_1_1678

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1858 :
    Nat :=
  Nat.add ec76064_2162_1_1739 ec76064_2162_1_1801

omit [Fintype I] in
theorem ec76064_2162_1_1861 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 d) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1862 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) d t :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1864 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 d) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1865 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1866 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add k l) Bool.false :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1867 :
    ∀ (K b R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add k l) (Bool.or s t) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1868 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add k l) Bool.false :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1869 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add k l) Bool.true :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1870 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1871 :
    ∀ (K b R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1872 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1873 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add k l) Bool.false :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1863 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1886 :
    Nat :=
  Nat.add ec76064_2162_1_1778 ec76064_2162_1_1821

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1941 :
    Nat :=
  Nat.add ec76064_2162_1_1823 ec76064_2162_1_1858

omit [Fintype I] in
theorem ec76064_2162_1_1943 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_603 (ec76064_2162_1_1764 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_603 (ec76064_2162_1_916 K b) (ec76064_2162_1_1764 K b) (ec76064_2162_1_1802 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1973 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_819 :=
  ec76064_2162_1_202 ec76064_2162_1_1037 (Nat.add ec76064_2162_1_285 ec76064_2162_1_591) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_819 (nat_lit 0) ec76064_2162_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_2162_1_1163) (ec76064_2162_1_1156 ec76064_2162_1_29 ec76064_2162_1_819 ec76064_2162_1_410 ec76064_2162_1_1152) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_2162_1_1163 ec76064_2162_1_285 ec76064_2162_1_591 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_2162_1_1163 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_2162_1_1163) (ec76064_2162_1_1159 (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec76064_2162_1_1620) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_2162_1_1163 ec76064_2162_1_150 ec76064_2162_1_848 ec76064_2162_1_181 ec76064_2162_1_388 (ec76064_2162_1_1156 (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec76064_2162_1_1620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_2162_1_1163 ec76064_2162_1_819 ec76064_2162_1_312 (nat_lit 2) (ec76064_2162_1_1159 ec76064_2162_1_29 ec76064_2162_1_819 ec76064_2162_1_410 ec76064_2162_1_1152)) ec76064_2162_1_1411))

omit [Fintype I] in
theorem ec76064_2162_1_1974 :
    @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_819 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_819 ec76064_2162_1_1973

omit [Fintype I] in
theorem ec76064_2162_1_1978 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_561 (ec76064_2162_1_1737 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_561 (ec76064_2162_1_613 K) (ec76064_2162_1_1737 K b) (ec76064_2162_1_1943 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1985 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_777 (ec76064_2162_1_1852 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_777 (ec76064_2162_1_15 K) (ec76064_2162_1_1852 K b R) (ec76064_2162_1_1865 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1986 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (ec76064_2162_1_15 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_777) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_777 (ec76064_2162_1_15 K) (ec76064_2162_1_1852 K b R) (ec76064_2162_1_1865 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1988 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_533 (ec76064_2162_1_1728 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_533 (ec76064_2162_1_15 K) (ec76064_2162_1_1728 K b) (ec76064_2162_1_1978 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1996 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_448 (ec76064_2162_1_1684 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_448 (ec76064_2162_1_612 K) (ec76064_2162_1_1684 K b) (ec76064_2162_1_1988 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1997 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)) (ec76064_2162_1_612 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_642 ec76064_2162_1_448) :=
  fun (K b : Real) ↦ ec76064_2162_1_1805 K b ec76064_2162_1_448 (ec76064_2162_1_612 K) (ec76064_2162_1_1684 K b) (ec76064_2162_1_1988 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1999 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_752 (ec76064_2162_1_1847 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_752 ec76064_2162_1_91 (ec76064_2162_1_1847 K b R) (ec76064_2162_1_1985 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2000 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_752) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_752 ec76064_2162_1_91 (ec76064_2162_1_1847 K b R) (ec76064_2162_1_1985 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2002 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_363 (ec76064_2162_1_1646 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_363 (ec76064_2162_1_660 K) (ec76064_2162_1_1646 K b) (ec76064_2162_1_1996 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2007 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_258 (ec76064_2162_1_1518 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_258 (ec76064_2162_1_830 K) (ec76064_2162_1_1518 K b) (ec76064_2162_1_2002 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2010 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_723 (ec76064_2162_1_1842 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_723 (ec76064_2162_1_612 K) (ec76064_2162_1_1842 K b R) (ec76064_2162_1_1999 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2013 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_175 (ec76064_2162_1_1401 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_175 (ec76064_2162_1_671 K) (ec76064_2162_1_1401 K b) (ec76064_2162_1_2007 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2014 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_128 (ec76064_2162_1_1021 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_128 (ec76064_2162_1_964 K b) (ec76064_2162_1_1021 K b) (ec76064_2162_1_2013 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2015 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_77 (ec76064_2162_1_242 b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1807 K b ec76064_2162_1_77 (ec76064_2162_1_827 K) (ec76064_2162_1_242 b) (ec76064_2162_1_2014 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2016 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_697 (ec76064_2162_1_1832 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_697 (ec76064_2162_1_671 K) (ec76064_2162_1_1832 K b R) (ec76064_2162_1_2010 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2021 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_667 (ec76064_2162_1_1812 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_667 (ec76064_2162_1_1269 K b) (ec76064_2162_1_1812 K b R) (ec76064_2162_1_2016 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2022 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_622 (ec76064_2162_1_1796 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_622 (ec76064_2162_1_78 R) (ec76064_2162_1_1796 K b R) (ec76064_2162_1_2021 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2027 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_583 (ec76064_2162_1_1741 K b) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_583 (ec76064_2162_1_1322 K b R) (ec76064_2162_1_1741 K b) (ec76064_2162_1_2022 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2034 :
    ∀ (K b : Real), @Eq.{1} Real (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_691 ec76064_2162_1_796) Bool.false :=
  fun (K b : Real) ↦ ec76064_2162_1_1809 K b (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) ec76064_2162_1_691 ec76064_2162_1_796 (ec76064_2162_1_1804 K b ec76064_2162_1_77 (ec76064_2162_1_827 K) (ec76064_2162_1_242 b) (ec76064_2162_1_2014 K b)) (ec76064_2162_1_1805 K b ec76064_2162_1_363 (ec76064_2162_1_660 K) (ec76064_2162_1_1646 K b) (ec76064_2162_1_1996 K b))

omit [Fintype I] in
theorem ec76064_2162_1_2035 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_691 ec76064_2162_1_796) Bool.false :=
  fun (K b : Real) ↦ ec76064_2162_1_2034 K b (ec76064_2162_1_1550 K)

omit [Fintype I] in
theorem ec76064_2162_1_2036 :
    ∀ (K b : Real), @LT.lt.{0} Real Real.instLT (ec76064_2162_1_830 K) (ec76064_2162_1_964 K b) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_778 ec76064_2162_1_728) Bool.true :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1803 K b) (ec76064_2162_1_830 K) (ec76064_2162_1_964 K b) ec76064_2162_1_778 ec76064_2162_1_728 (ec76064_2162_1_1804 K b ec76064_2162_1_258 (ec76064_2162_1_830 K) (ec76064_2162_1_1518 K b) (ec76064_2162_1_2002 K b)) (ec76064_2162_1_1805 K b ec76064_2162_1_128 (ec76064_2162_1_964 K b) (ec76064_2162_1_1021 K b) (ec76064_2162_1_2013 K b))

omit [Fintype I] in
theorem ec76064_2162_1_2037 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_964 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_567) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_567 (ec76064_2162_1_964 K b) (ec76064_2162_1_1680 K) (ec76064_2162_1_2027 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2038 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_567 (ec76064_2162_1_1680 K) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_567 (ec76064_2162_1_964 K b) (ec76064_2162_1_1680 K) (ec76064_2162_1_2027 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2039 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (ec76064_2162_1_964 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_567) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_567 (ec76064_2162_1_964 K b) (ec76064_2162_1_1680 K) (ec76064_2162_1_2027 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2040 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (ec76064_2162_1_93 R (ec76064_2162_1_1269 K b)) ec76064_2162_1_1439 → @Eq.{1} Real (ec76064_2162_1_1322 K b R) (ec76064_2162_1_93 R (ec76064_2162_1_1269 K b)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1060 ec76064_2162_1_1439) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1866 K b R (ec76064_2162_1_1322 K b R) (ec76064_2162_1_93 R (ec76064_2162_1_1269 K b)) ec76064_2162_1_1060 ec76064_2162_1_1439 (ec76064_2162_1_1864 K b R ec76064_2162_1_583 (ec76064_2162_1_1322 K b R) (ec76064_2162_1_1741 K b) (ec76064_2162_1_2022 K b R))

omit [Fintype I] in
theorem ec76064_2162_1_2041 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) ec76064_2162_1_1517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_1189 ec76064_2162_1_1517) (Bool.or Bool.false Bool.false) :=
  fun (K b : Real) ↦ ec76064_2162_1_1808 K b ec76064_2162_1_1189 ec76064_2162_1_1517 Bool.false Bool.false (ec76064_2162_1_1810 K b (ec76064_2162_1_671 K) (ec76064_2162_1_830 K) ec76064_2162_1_747 ec76064_2162_1_767 (ec76064_2162_1_1804 K b ec76064_2162_1_175 (ec76064_2162_1_671 K) (ec76064_2162_1_1401 K b) (ec76064_2162_1_2007 K b)) (ec76064_2162_1_1805 K b ec76064_2162_1_258 (ec76064_2162_1_830 K) (ec76064_2162_1_1518 K b) (ec76064_2162_1_2002 K b)) (ec76064_2162_1_1552 K))

omit [Fintype I] in
theorem ec76064_2162_1_2043 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) ec76064_2162_1_1273 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_1174 ec76064_2162_1_1273) (Bool.or Bool.false Bool.false) :=
  fun (K b : Real) ↦ ec76064_2162_1_1808 K b ec76064_2162_1_1174 ec76064_2162_1_1273 Bool.false Bool.false (ec76064_2162_1_2035 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2051 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_78 R) (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1073 ec76064_2162_1_1224) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1873 K b R (ec76064_2162_1_78 R) (ec76064_2162_1_15 K) ec76064_2162_1_1073 ec76064_2162_1_1224 (ec76064_2162_1_1864 K b R ec76064_2162_1_622 (ec76064_2162_1_78 R) (ec76064_2162_1_1796 K b R) (ec76064_2162_1_2021 K b R)) (ec76064_2162_1_1986 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2052 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) ec76064_2162_1_91 ec76064_2162_1_1216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_964 K b) ec76064_2162_1_91) (Nat.add ec76064_2162_1_1031 ec76064_2162_1_1216) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1870 K b R (ec76064_2162_1_964 K b) ec76064_2162_1_91 ec76064_2162_1_1031 ec76064_2162_1_1216 (ec76064_2162_1_2039 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2054 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (ec76064_2162_1_830 K) ec76064_2162_1_893 → @LE.le.{0} Real Real.instLE (ec76064_2162_1_964 K b) (ec76064_2162_1_830 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1041 ec76064_2162_1_893) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1873 K b R (ec76064_2162_1_964 K b) (ec76064_2162_1_830 K) ec76064_2162_1_1041 ec76064_2162_1_893 (ec76064_2162_1_2037 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2056 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_502 (ec76064_2162_1_1660 K) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_502 ec76064_2162_1_88 (ec76064_2162_1_1660 K) (ec76064_2162_1_2038 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2057 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_502) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_502 ec76064_2162_1_88 (ec76064_2162_1_1660 K) (ec76064_2162_1_2038 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2058 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_502) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_502 ec76064_2162_1_88 (ec76064_2162_1_1660 K) (ec76064_2162_1_2038 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2066 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_671 K) (ec76064_2162_1_636 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1171 ec76064_2162_1_1196) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1866 K b R (ec76064_2162_1_671 K) (ec76064_2162_1_636 K) ec76064_2162_1_1171 ec76064_2162_1_1196 (ec76064_2162_1_1864 K b R ec76064_2162_1_697 (ec76064_2162_1_671 K) (ec76064_2162_1_1832 K b R) (ec76064_2162_1_2010 K b R)) (ec76064_2162_1_1864 K b R ec76064_2162_1_723 (ec76064_2162_1_612 K) (ec76064_2162_1_1842 K b R) (ec76064_2162_1_1999 K b R))

omit [Fintype I] in
theorem ec76064_2162_1_2067 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1171 ec76064_2162_1_1196) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2066 K b R (ec76064_2162_1_621 K)

omit [Fintype I] in
theorem ec76064_2162_1_2074 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_2162_1_88) (Nat.mul (nat_lit 256) ec76064_2162_1_1015) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1863 K b R) ec76064_2162_1_88 ec76064_2162_1_1015 (nat_lit 256) (ec76064_2162_1_2058 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2077 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_489) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_489 ec76064_2162_1_89 (ec76064_2162_1_1634 K) (ec76064_2162_1_2056 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2078 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_489 (ec76064_2162_1_1634 K) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_489 ec76064_2162_1_89 (ec76064_2162_1_1634 K) (ec76064_2162_1_2056 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2079 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_489) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_489 ec76064_2162_1_89 (ec76064_2162_1_1634 K) (ec76064_2162_1_2056 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2082 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1462) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1462 Bool.false (nat_lit 255) (ec76064_2162_1_2067 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2085 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1803 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_5 b) (ec76064_2162_1_827 K)) (Nat.add ec76064_2162_1_659 ec76064_2162_1_693) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_1803 K b) (ec76064_2162_1_5 b) (ec76064_2162_1_827 K) ec76064_2162_1_659 ec76064_2162_1_693 (ec76064_2162_1_1805 K b (nat_lit 1) (ec76064_2162_1_5 b) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec76064_2162_1_2015 K b)) (ec76064_2162_1_1805 K b ec76064_2162_1_77 (ec76064_2162_1_827 K) (ec76064_2162_1_242 b) (ec76064_2162_1_2014 K b))

omit [Fintype I] in
theorem ec76064_2162_1_2095 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) ec76064_2162_1_834 ec76064_2162_1_925 → @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_953 ec76064_2162_1_925) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1868 K b R ec76064_2162_1_89 ec76064_2162_1_834 ec76064_2162_1_953 ec76064_2162_1_925 (ec76064_2162_1_2077 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2096 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_414) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_414 ec76064_2162_1_95 (ec76064_2162_1_1591 K) (ec76064_2162_1_2078 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2097 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_414) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_414 ec76064_2162_1_95 (ec76064_2162_1_1591 K) (ec76064_2162_1_2078 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2098 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_414 (ec76064_2162_1_1591 K) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_414 ec76064_2162_1_95 (ec76064_2162_1_1591 K) (ec76064_2162_1_2078 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2108 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1500 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1470 ec76064_2162_1_1500) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1470 ec76064_2162_1_1500 Bool.false Bool.false (ec76064_2162_1_2082 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2115 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) ec76064_2162_1_640 ec76064_2162_1_843 → @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_931 ec76064_2162_1_843) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1868 K b R ec76064_2162_1_95 ec76064_2162_1_640 ec76064_2162_1_931 ec76064_2162_1_843 (ec76064_2162_1_2096 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2116 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_291 (ec76064_2162_1_1427 K) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_291 ec76064_2162_1_834 (ec76064_2162_1_1427 K) (ec76064_2162_1_2098 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2117 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_834) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_291) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_291 ec76064_2162_1_834 (ec76064_2162_1_1427 K) (ec76064_2162_1_2098 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2118 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_834 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_291) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_291 ec76064_2162_1_834 (ec76064_2162_1_1427 K) (ec76064_2162_1_2098 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2127 :
    ∀ (K b : Real), @Eq.{1} Real (ec76064_2162_1_916 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_5 b) (ec76064_2162_1_827 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_902 ec76064_2162_1_1025) Bool.false :=
  fun (K b : Real) ↦ ec76064_2162_1_1809 K b (ec76064_2162_1_916 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_5 b) (ec76064_2162_1_827 K)) ec76064_2162_1_902 ec76064_2162_1_1025 (ec76064_2162_1_1804 K b ec76064_2162_1_603 (ec76064_2162_1_916 K b) (ec76064_2162_1_1764 K b) (ec76064_2162_1_1802 K b)) (ec76064_2162_1_2085 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2132 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_964 K b) ec76064_2162_1_91) (Nat.add ec76064_2162_1_1031 ec76064_2162_1_1216) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2052 K b R (ec76064_2162_1_2000 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2136 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_166 ec76064_2162_1_1219 :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_166 (ec76064_2162_1_830 K) ec76064_2162_1_1219 (ec76064_2162_1_2116 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2137 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_830 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_166) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_166 (ec76064_2162_1_830 K) ec76064_2162_1_1219 (ec76064_2162_1_2116 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2138 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (ec76064_2162_1_830 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_166) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_166 (ec76064_2162_1_830 K) ec76064_2162_1_1219 (ec76064_2162_1_2116 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2140 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (ec76064_2162_1_1322 K b R) ec76064_2162_1_1056 → @LT.lt.{0} Real Real.instLT ec76064_2162_1_834 (ec76064_2162_1_1322 K b R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_917 ec76064_2162_1_1056) Bool.true :=
  fun (K b R : Real) ↦ ec76064_2162_1_1869 K b R ec76064_2162_1_834 (ec76064_2162_1_1322 K b R) ec76064_2162_1_917 ec76064_2162_1_1056 (ec76064_2162_1_2117 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2149 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_104 ec76064_2162_1_833 :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_104 ec76064_2162_1_634 ec76064_2162_1_833 (ec76064_2162_1_2136 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2150 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_104) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_104 ec76064_2162_1_634 ec76064_2162_1_833 (ec76064_2162_1_2136 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2151 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_634) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_104) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_104 ec76064_2162_1_634 ec76064_2162_1_833 (ec76064_2162_1_2136 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2153 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (ec76064_2162_1_671 K) ec76064_2162_1_1168 → @Eq.{1} Real (ec76064_2162_1_830 K) (ec76064_2162_1_671 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_900 ec76064_2162_1_1168) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1866 K b R (ec76064_2162_1_830 K) (ec76064_2162_1_671 K) ec76064_2162_1_900 ec76064_2162_1_1168 (ec76064_2162_1_2137 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2167 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 ec76064_2162_1_25) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R ec76064_2162_1_25 ec76064_2162_1_640 ec76064_2162_1_403 (ec76064_2162_1_2149 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2168 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 ec76064_2162_1_25) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R ec76064_2162_1_25 ec76064_2162_1_640 ec76064_2162_1_403 (ec76064_2162_1_2149 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2169 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R) ec76064_2162_1_25 ec76064_2162_1_403 :=
  fun (K b R : Real) ↦ ec76064_2162_1_1862 K b R ec76064_2162_1_25 ec76064_2162_1_640 ec76064_2162_1_403 (ec76064_2162_1_2149 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2170 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_2162_1_634)) (Nat.mul (nat_lit 594) ec76064_2162_1_864) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1872 K b R ec76064_2162_1_634 ec76064_2162_1_864 (nat_lit 594) (ec76064_2162_1_2151 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2172 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88)) (Nat.add ec76064_2162_1_1223 ec76064_2162_1_1014) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_1863 K b R) ec76064_2162_1_159 ec76064_2162_1_88 ec76064_2162_1_1223 ec76064_2162_1_1014 (ec76064_2162_1_1872 K b R ec76064_2162_1_91 ec76064_2162_1_1210 (nat_lit 1) (ec76064_2162_1_1864 K b R ec76064_2162_1_752 ec76064_2162_1_91 (ec76064_2162_1_1847 K b R) (ec76064_2162_1_1985 K b R))) (ec76064_2162_1_2057 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2173 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) ec76064_2162_1_91 ec76064_2162_1_1216 → @Eq.{1} Real ec76064_2162_1_91 ec76064_2162_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_864 ec76064_2162_1_1216) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1868 K b R ec76064_2162_1_634 ec76064_2162_1_91 ec76064_2162_1_864 ec76064_2162_1_1216 (ec76064_2162_1_2151 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2174 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_78 R) (ec76064_2162_1_1269 K b)) (Nat.add ec76064_2162_1_1081 ec76064_2162_1_1128) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1870 K b R (ec76064_2162_1_78 R) (ec76064_2162_1_1269 K b) ec76064_2162_1_1081 ec76064_2162_1_1128 (ec76064_2162_1_1861 K b R ec76064_2162_1_622 (ec76064_2162_1_78 R) (ec76064_2162_1_1796 K b R) (ec76064_2162_1_2021 K b R)) (ec76064_2162_1_1861 K b R ec76064_2162_1_667 (ec76064_2162_1_1269 K b) (ec76064_2162_1_1812 K b R) (ec76064_2162_1_2016 K b R))

omit [Fintype I] in
theorem ec76064_2162_1_2180 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_1251 ec76064_2162_1_1229) (Bool.or Bool.false Bool.false) :=
  fun (K b : Real) ↦ ec76064_2162_1_1808 K b ec76064_2162_1_1251 ec76064_2162_1_1229 Bool.false Bool.false (ec76064_2162_1_1809 K b (ec76064_2162_1_964 K b) (ec76064_2162_1_916 K b) ec76064_2162_1_725 ec76064_2162_1_895 (ec76064_2162_1_1804 K b ec76064_2162_1_128 (ec76064_2162_1_964 K b) (ec76064_2162_1_1021 K b) (ec76064_2162_1_2013 K b)) (ec76064_2162_1_1805 K b ec76064_2162_1_603 (ec76064_2162_1_916 K b) (ec76064_2162_1_1764 K b) (ec76064_2162_1_1802 K b)) (ec76064_2162_1_930 K b).2.2) (ec76064_2162_1_1810 K b (ec76064_2162_1_636 K) (ec76064_2162_1_671 K) ec76064_2162_1_817 ec76064_2162_1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_2162_1_1803 K b) (ec76064_2162_1_612 K) ec76064_2162_1_817 (ec76064_2162_1_1997 K b)) (ec76064_2162_1_1805 K b ec76064_2162_1_175 (ec76064_2162_1_671 K) (ec76064_2162_1_1401 K b) (ec76064_2162_1_2007 K b)) (ec76064_2162_1_621 K))

omit [Fintype I] in
theorem ec76064_2162_1_2183 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_790 (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1864 K b R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41904)) (ec76064_2162_1_2169 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2184 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41904) ec76064_2162_1_790 (ec76064_2162_1_1859 K b R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_790 (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1861 K b R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41904)) (ec76064_2162_1_2169 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2185 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_1174 ec76064_2162_1_1273) (Bool.or Bool.false Bool.false) :=
  fun (K b : Real) ↦ ec76064_2162_1_2043 K b (ec76064_2162_1_1809 K b (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) ec76064_2162_1_792 ec76064_2162_1_871 (ec76064_2162_1_1804 K b ec76064_2162_1_363 (ec76064_2162_1_660 K) (ec76064_2162_1_1646 K b) (ec76064_2162_1_1996 K b)) (ec76064_2162_1_1804 K b ec76064_2162_1_561 (ec76064_2162_1_613 K) (ec76064_2162_1_1737 K b) (ec76064_2162_1_1943 K b)) (ec76064_2162_1_620 K))

omit [Fintype I] in
theorem ec76064_2162_1_2187 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) (ec76064_2162_1_15 K) ec76064_2162_1_1224 → @LE.le.{0} Real Real.instLE ec76064_2162_1_640 (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_842 ec76064_2162_1_1224) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1873 K b R ec76064_2162_1_640 (ec76064_2162_1_15 K) ec76064_2162_1_842 ec76064_2162_1_1224 (ec76064_2162_1_2168 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2188 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) ec76064_2162_1_148 ec76064_2162_1_1033 → @LE.le.{0} Real Real.instLE ec76064_2162_1_676 ec76064_2162_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_894 ec76064_2162_1_1033) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1873 K b R ec76064_2162_1_676 ec76064_2162_1_148 ec76064_2162_1_894 ec76064_2162_1_1033 (ec76064_2162_1_2170 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2189 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) ec76064_2162_1_95 ec76064_2162_1_946 → @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1446 ec76064_2162_1_946) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1868 K b R ec76064_2162_1_417 ec76064_2162_1_95 ec76064_2162_1_1446 ec76064_2162_1_946 (ec76064_2162_1_2172 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2190 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_89 ec76064_2162_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1216 ec76064_2162_1_972) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1868 K b R ec76064_2162_1_118 ec76064_2162_1_89 ec76064_2162_1_1216 ec76064_2162_1_972 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_2162_1_1863 K b R) ec76064_2162_1_91 ec76064_2162_1_1216 (ec76064_2162_1_2000 K b R)) (ec76064_2162_1_2079 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2191 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1216 ec76064_2162_1_972) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2190 K b R ec76064_2162_1_21

omit [Fintype I] in
theorem ec76064_2162_1_2206 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) ec76064_2162_1_1707 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_1508 ec76064_2162_1_1707) (Bool.or Bool.false Bool.false) :=
  fun (K b : Real) ↦ ec76064_2162_1_1808 K b ec76064_2162_1_1508 ec76064_2162_1_1707 Bool.false Bool.false (ec76064_2162_1_2185 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2207 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1863 K b R) ec76064_2162_1_634 ec76064_2162_1_869 → @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_810 ec76064_2162_1_869) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1868 K b R ec76064_2162_1_150 ec76064_2162_1_634 ec76064_2162_1_810 ec76064_2162_1_869 (ec76064_2162_1_2183 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2208 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1432) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1432 Bool.false (nat_lit 255) (ec76064_2162_1_2191 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2212 :
    ∀ (K b R : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add (nat_lit 0) ec76064_2162_1_818) Bool.true :=
  fun (K b R : Real) ↦ ec76064_2162_1_1869 K b R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_818 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1863 K b R)) (ec76064_2162_1_2184 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2213 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add (nat_lit 0) ec76064_2162_1_818) Bool.true :=
  fun (K b R : Real) ↦ ec76064_2162_1_2212 K b R OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec76064_2162_1_2223 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1440 ec76064_2162_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1440 ec76064_2162_1_1386 Bool.false Bool.false (ec76064_2162_1_2208 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2230 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE ec76064_2162_1_640 (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_842 ec76064_2162_1_1224) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2187 K b R (ec76064_2162_1_1986 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2231 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 2037)) ec76064_2162_1_836) Bool.true :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_836 Bool.true (nat_lit 2037) (ec76064_2162_1_2213 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2234 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_91 ec76064_2162_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_864 ec76064_2162_1_1216) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2173 K b R (ec76064_2162_1_2000 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2235 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_864 ec76064_2162_1_1216) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2234 K b R (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_2248 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1403) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1403 Bool.false (nat_lit 255) (ec76064_2162_1_2235 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2260 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1412 ec76064_2162_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1412 ec76064_2162_1_1341 Bool.false Bool.false (ec76064_2162_1_2248 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2262 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_830 K) (ec76064_2162_1_671 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_900 ec76064_2162_1_1168) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2153 K b R (ec76064_2162_1_1861 K b R ec76064_2162_1_697 (ec76064_2162_1_671 K) (ec76064_2162_1_1832 K b R) (ec76064_2162_1_2010 K b R))

omit [Fintype I] in
theorem ec76064_2162_1_2265 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_900 ec76064_2162_1_1168) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2262 K b R (ec76064_2162_1_1552 K)

omit [Fintype I] in
theorem ec76064_2162_1_2274 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1396) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1396 Bool.false (nat_lit 255) (ec76064_2162_1_2265 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2278 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1470 ec76064_2162_1_1500) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2108 K b R (ec76064_2162_1_1871 K b R ec76064_2162_1_1480 Bool.false (nat_lit 255) (ec76064_2162_1_1868 K b R (ec76064_2162_1_136 K) (ec76064_2162_1_612 K) ec76064_2162_1_1236 ec76064_2162_1_1186 (ec76064_2162_1_1872 K b R (ec76064_2162_1_15 K) ec76064_2162_1_1222 (nat_lit 4) (ec76064_2162_1_1864 K b R ec76064_2162_1_777 (ec76064_2162_1_15 K) (ec76064_2162_1_1852 K b R) (ec76064_2162_1_1865 K b R))) (ec76064_2162_1_1861 K b R ec76064_2162_1_723 (ec76064_2162_1_612 K) (ec76064_2162_1_1842 K b R) (ec76064_2162_1_1999 K b R)) (ec76064_2162_1_443 K)))

omit [Fintype I] in
theorem ec76064_2162_1_2280 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_1269 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_964 K b) ec76064_2162_1_91) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1141 ec76064_2162_1_1443) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1866 K b R (ec76064_2162_1_1269 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_964 K b) ec76064_2162_1_91) ec76064_2162_1_1141 ec76064_2162_1_1443 (ec76064_2162_1_1864 K b R ec76064_2162_1_667 (ec76064_2162_1_1269 K b) (ec76064_2162_1_1812 K b R) (ec76064_2162_1_2016 K b R)) (ec76064_2162_1_2132 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2292 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1659 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1730 ec76064_2162_1_1659) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1730 ec76064_2162_1_1659 Bool.false Bool.false (ec76064_2162_1_2278 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2293 :
    ∀ (K b R : Real), @LT.lt.{0} Real Real.instLT ec76064_2162_1_834 (ec76064_2162_1_1322 K b R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_917 ec76064_2162_1_1056) Bool.true :=
  fun (K b R : Real) ↦ ec76064_2162_1_2140 K b R (ec76064_2162_1_1861 K b R ec76064_2162_1_583 (ec76064_2162_1_1322 K b R) (ec76064_2162_1_1741 K b) (ec76064_2162_1_2022 K b R))

omit [Fintype I] in
theorem ec76064_2162_1_2322 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_964 K b) (ec76064_2162_1_830 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1041 ec76064_2162_1_893) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2054 K b R (ec76064_2162_1_2138 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2339 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_1322 K b R) (ec76064_2162_1_93 R (ec76064_2162_1_1269 K b)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1060 ec76064_2162_1_1439) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2040 K b R (ec76064_2162_1_2174 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2342 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_953 ec76064_2162_1_925) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2095 K b R (ec76064_2162_1_2118 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2344 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_953 ec76064_2162_1_925) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2342 K b R ec76064_2162_1_1398

omit [Fintype I] in
theorem ec76064_2162_1_2345 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add ec76064_2162_1_1189 ec76064_2162_1_1517) (Bool.or Bool.false Bool.false) :=
  fun (K b : Real) ↦ ec76064_2162_1_2041 K b (ec76064_2162_1_2180 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2362 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1364) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1364 Bool.false (nat_lit 255) (ec76064_2162_1_2344 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2374 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1616 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1378 ec76064_2162_1_1616) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1378 ec76064_2162_1_1616 Bool.false Bool.false (ec76064_2162_1_2362 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2376 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE ec76064_2162_1_676 ec76064_2162_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_894 ec76064_2162_1_1033) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2188 K b R (ec76064_2162_1_2074 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2377 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_894 ec76064_2162_1_1033) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2376 K b R ec76064_2162_1_442

omit [Fintype I] in
theorem ec76064_2162_1_2388 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 2)) ec76064_2162_1_1372) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1372 Bool.false (nat_lit 2) (ec76064_2162_1_2377 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2389 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_931 ec76064_2162_1_843) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2115 K b R (ec76064_2162_1_2167 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2390 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_931 ec76064_2162_1_843) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2389 K b R ec76064_2162_1_705

omit [Fintype I] in
theorem ec76064_2162_1_2392 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1446 ec76064_2162_1_946) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2189 K b R (ec76064_2162_1_2097 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2393 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1446 ec76064_2162_1_946) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2392 K b R ec76064_2162_1_438

omit [Fintype I] in
theorem ec76064_2162_1_2398 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 767)) ec76064_2162_1_1332) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1332 Bool.false (nat_lit 767) (ec76064_2162_1_2390 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2404 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 767)) ec76064_2162_1_1603) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1603 Bool.false (nat_lit 767) (ec76064_2162_1_2393 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2423 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_810 ec76064_2162_1_869) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2207 K b R (ec76064_2162_1_2150 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2424 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_810 ec76064_2162_1_869) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_2423 K b R ec76064_2162_1_783

omit [Fintype I] in
theorem ec76064_2162_1_2432 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ (nat_lit 2037)) ec76064_2162_1_1280) Bool.false :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R ec76064_2162_1_1280 Bool.false (nat_lit 2037) (ec76064_2162_1_2424 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2438 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1407 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1307 ec76064_2162_1_1407) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1307 ec76064_2162_1_1407 Bool.false Bool.false (ec76064_2162_1_2432 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2531 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1440 ec76064_2162_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2223 K b R (ec76064_2162_1_2388 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2538 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1412 ec76064_2162_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2260 K b R (ec76064_2162_1_2398 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2559 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1307 ec76064_2162_1_1407) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2438 K b R (ec76064_2162_1_2274 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2566 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1378 ec76064_2162_1_1616) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2374 K b R (ec76064_2162_1_2404 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2567 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1731 ec76064_2162_1_1678) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1731 ec76064_2162_1_1678 Bool.false Bool.false (ec76064_2162_1_2566 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2598 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1730 ec76064_2162_1_1659) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2292 K b R (ec76064_2162_1_2538 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2634 :
    ∀ (K b : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1803 K b) (Nat.add k l) (Bool.or s t) :=
  fun (K b : Real) ↦ ec76064_2162_1_1808 K b

omit [Fintype I] in
theorem ec76064_2162_1_2637 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_642 d) :=
  fun (K b : Real) ↦ ec76064_2162_1_1805 K b

omit [Fintype I] in
theorem ec76064_2162_1_2638 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_642 d) :=
  fun (K b : Real) ↦ ec76064_2162_1_1804 K b

omit [Fintype I] in
theorem ec76064_2162_1_2643 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec76064_2162_1_642 (ec76064_2162_1_1795 K b) ec76064_2162_1_561 (ec76064_2162_1_1737 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1978 K b

omit [Fintype I] in
theorem ec76064_2162_1_2655 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1731 ec76064_2162_1_1678) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2567 K b R (ec76064_2162_1_2531 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2656 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) ec76064_2162_1_1858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add ec76064_2162_1_1823 ec76064_2162_1_1858) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R ec76064_2162_1_1823 ec76064_2162_1_1858 Bool.false Bool.false (ec76064_2162_1_2655 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2693 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1507 K b

omit [Fintype I] in
theorem ec76064_2162_1_2699 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_125 d) :=
  fun (K b : Real) ↦ ec76064_2162_1_1506 K b

omit [Fintype I] in
theorem ec76064_2162_1_2700 :
    ∀ (K b : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_125 d) :=
  fun (K b : Real) ↦ ec76064_2162_1_1510 K b

omit [Fintype I] in
theorem ec76064_2162_1_2701 :
    ∀ (K b : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1474 K b) ec76064_2162_1_29 (ec76064_2162_1_1293 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1798 K b

omit [Fintype I] in
theorem ec76064_2162_1_2702 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_125 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1556 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2703 :
    ∀ (K b R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.add k l) (Bool.or s t) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1867 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2704 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) ec76064_2162_1_29 (ec76064_2162_1_1153 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1817 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2707 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1562 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2708 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 (ec76064_2162_1_1538 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_125 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1558 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2711 :
    ∀ (K b R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1863 K b R) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R : Real) ↦ ec76064_2162_1_1871 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2715 :
    ∀ (K b R : Real), Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2706 K b R) :=
  fun (K b R : Real) (h : Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802)) ↦ ec76064_2162_1_846 (ec76064_2162_1_2706 K b R) ec76064_2162_1_1974 (ec76064_2162_1_2714 K b R h)

omit [Fintype I] in
theorem ec76064_2162_1_2716 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2694 K b) :=
  fun (K b R : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (h : Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_2162_1_2694 K b) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_2694 K b) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_2162_1_2713 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec76064_2162_1_31 R (ec76064_2162_1_2694 K b)).2.2.2.2.2.1 hR) (ec76064_2162_1_202 (ec76064_2162_1_1538 K b R) (Nat.add ec76064_2162_1_360 ec76064_2162_1_588) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2713 K b R) (nat_lit 0) ec76064_2162_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_2162_1_2712 K b R)) (ec76064_2162_1_2708 K b R (nat_lit 1) (ec76064_2162_1_2713 K b R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_2704 K b R)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_2712 K b R) ec76064_2162_1_360 ec76064_2162_1_588 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_2712 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2706 K b R) (nat_lit 0) ec76064_2162_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_2712 K b R)) (ec76064_2162_1_2702 K b R ec76064_2162_1_29 (ec76064_2162_1_2706 K b R) (ec76064_2162_1_2705 K b R) (ec76064_2162_1_2707 K b R)) (ec76064_2162_1_2715 K b R h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_2712 K b R) (ec76064_2162_1_2706 K b R) (ec76064_2162_1_2709 K b R) ec76064_2162_1_313 ec76064_2162_1_266 (ec76064_2162_1_2708 K b R ec76064_2162_1_29 (ec76064_2162_1_2706 K b R) (ec76064_2162_1_2705 K b R) (ec76064_2162_1_2707 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_2712 K b R) (ec76064_2162_1_2713 K b R) ec76064_2162_1_169 (nat_lit 2) (ec76064_2162_1_2702 K b R (nat_lit 1) (ec76064_2162_1_2713 K b R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_2704 K b R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist R (ec76064_2162_1_2695 K b) (ec76064_2162_1_2696 K b) (ec76064_2162_1_2706 K b R) (ec76064_2162_1_2709 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_2162_1_2706 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale R (nat_lit 2) (ec76064_2162_1_2694 K b) (ec76064_2162_1_2713 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_2162_1_2713 K b R))) (ec76064_2162_1_2698 K b))))))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


