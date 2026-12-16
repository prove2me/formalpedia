-- Prove2me | Definitions.hex_61.hex_3c.Def_OAIQ844VE153
-- name    : OAIQ844VE153
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:50:26.530341+00:00
-- url     : https://prove2.me/theorems/613c2865-f387-531e-8748-5359e7e277dc
-- title:
--   Definitions bundle OAIQ844VE153 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 543 declarations of OpenAI's Lean: 169 definitions and 374 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_303`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_198` and 129 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE133`, `OAIQ844VE134` and `OAIQ844VE138` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE173`, `OAIQ844VE180` and `OAIQ844VE181`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_73.hex_78.Def_OAIQ844VE133
import Definitions.hex_f8.hex_f1.Def_OAIQ844VE134
import Definitions.hex_32.hex_8f.Def_OAIQ844VE138

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_8529_1_303 :
    Nat :=
  ec48127_8529_1_138 ec48127_8529_1_65

omit g in
@[reducible] noncomputable def ec48127_8529_1_336 :
    Nat :=
  Nat.mul (nat_lit 20) ec48127_8529_1_303

omit g in
theorem ec48127_8529_1_985 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) ec48127_8529_1_65 (ec48127_8529_1_562 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_805 B K ec48127_8529_1_65 ec48127_8529_1_395 (ec48127_8529_1_562 B K) (ec48127_8529_1_804 B K)

omit g in
theorem ec48127_8529_1_1018 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) ec48127_8529_1_38 (ec48127_8529_1_448 B K) :=
  fun (B K : Real) ↦ ec48127_8529_1_805 B K ec48127_8529_1_38 ec48127_8529_1_146 (ec48127_8529_1_448 B K) (ec48127_8529_1_985 B K)

omit g in
theorem ec48127_8529_1_1161 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_702 B K H a J i) ec48127_8529_1_781 → @Eq.{1} Real (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_702 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_663 ec48127_8529_1_781) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1095 B K H a J i (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_702 B K H a J i) ec48127_8529_1_663 ec48127_8529_1_781 (ec48127_8529_1_1150 B K H a J i)

omit g in
theorem ec48127_8529_1_1162 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_702 B K H a J i) ec48127_8529_1_777 → @Eq.{1} Real (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_702 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_665 ec48127_8529_1_777) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1096 B K H a J i (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_702 B K H a J i) ec48127_8529_1_665 ec48127_8529_1_777 (ec48127_8529_1_1154 B K H a J i)

omit g in
theorem ec48127_8529_1_1209 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_702 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_665 ec48127_8529_1_777) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1162 B K H a J i (ec48127_8529_1_1077 B K H a J i ec48127_8529_1_479 (ec48127_8529_1_702 B K H a J i) (ec48127_8529_1_1053 B K H a J i) (ec48127_8529_1_1081 B K H a J i))

omit g in
theorem ec48127_8529_1_1210 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_702 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_663 ec48127_8529_1_781) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1161 B K H a J i (ec48127_8529_1_1085 B K H a J i ec48127_8529_1_474 (ec48127_8529_1_702 B K H a J i) (ec48127_8529_1_1054 B K H a J i) (ec48127_8529_1_1080 B K H a J i))

omit g in
theorem ec48127_8529_1_1212 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_663 ec48127_8529_1_781) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1210 B K H a J i (ec48127_8529_1_626 B K H a J i)

omit g in
theorem ec48127_8529_1_1213 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_665 ec48127_8529_1_777) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1209 B K H a J i (ec48127_8529_1_626 B K H a J i)

omit g in
theorem ec48127_8529_1_1226 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_310 K J) ec48127_8529_1_608 → @Eq.{1} Real (ec48127_8529_1_310 K J) (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_621 ec48127_8529_1_608) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1098 B K H a J i (ec48127_8529_1_207 K J) (ec48127_8529_1_310 K J) ec48127_8529_1_621 ec48127_8529_1_608 (ec48127_8529_1_1204 B K H a J i)

omit g in
theorem ec48127_8529_1_1227 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_310 K J) ec48127_8529_1_609 → @Eq.{1} Real (ec48127_8529_1_310 K J) (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_623 ec48127_8529_1_609) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1102 B K H a J i (ec48127_8529_1_207 K J) (ec48127_8529_1_310 K J) ec48127_8529_1_623 ec48127_8529_1_609 (ec48127_8529_1_1202 B K H a J i)

omit g in
theorem ec48127_8529_1_1228 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_8529_1_900) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_900 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1212 B K H a J i)

omit g in
theorem ec48127_8529_1_1229 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_8529_1_901) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_901 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1213 B K H a J i)

omit g in
theorem ec48127_8529_1_1236 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_199) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_199 K (ec48127_8529_1_737 B) (ec48127_8529_1_1221 B K H a J i)

omit g in
theorem ec48127_8529_1_1237 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_198) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_198 K (ec48127_8529_1_734 B) (ec48127_8529_1_1219 B K H a J i)

omit g in
theorem ec48127_8529_1_1244 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_890 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_907 ec48127_8529_1_890) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_907 ec48127_8529_1_890 Bool.false Bool.false (ec48127_8529_1_1229 B K H a J i)

omit g in
theorem ec48127_8529_1_1252 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_111) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_111 B ec48127_8529_1_637 (ec48127_8529_1_1238 B K H a J i)

omit g in
theorem ec48127_8529_1_1253 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_112) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_112 B ec48127_8529_1_636 (ec48127_8529_1_1239 B K H a J i)

omit g in
theorem ec48127_8529_1_1258 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_42 K) ec48127_8529_1_766 → @Eq.{1} Real (ec48127_8529_1_42 K) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_594 ec48127_8529_1_766) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1102 B K H a J i K (ec48127_8529_1_42 K) ec48127_8529_1_594 ec48127_8529_1_766 (ec48127_8529_1_1236 B K H a J i)

omit g in
theorem ec48127_8529_1_1259 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_42 K) ec48127_8529_1_768 → @Eq.{1} Real (ec48127_8529_1_42 K) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_590 ec48127_8529_1_768) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1098 B K H a J i K (ec48127_8529_1_42 K) ec48127_8529_1_590 ec48127_8529_1_768 (ec48127_8529_1_1237 B K H a J i)

omit g in
theorem ec48127_8529_1_1274 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_395) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_62) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_62 ec48127_8529_1_395 ec48127_8529_1_411 (ec48127_8529_1_1254 B K H a J i)

omit g in
theorem ec48127_8529_1_1276 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_395) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_61) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_61 ec48127_8529_1_395 ec48127_8529_1_414 (ec48127_8529_1_1251 B K H a J i)

omit g in
theorem ec48127_8529_1_1280 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) K ec48127_8529_1_603 → @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_574 ec48127_8529_1_603) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1104 B K H a J i B K ec48127_8529_1_574 ec48127_8529_1_603 (ec48127_8529_1_1252 B K H a J i)

omit g in
theorem ec48127_8529_1_1281 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) K ec48127_8529_1_602 → @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_576 ec48127_8529_1_602) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1106 B K H a J i B K ec48127_8529_1_576 ec48127_8529_1_602 (ec48127_8529_1_1253 B K H a J i)

omit g in
theorem ec48127_8529_1_1290 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_12) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_12 ec48127_8529_1_146 ec48127_8529_1_225 (ec48127_8529_1_1273 B K H a J i)

omit g in
theorem ec48127_8529_1_1291 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_13) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_13 ec48127_8529_1_146 ec48127_8529_1_233 (ec48127_8529_1_1277 B K H a J i)

omit g in
theorem ec48127_8529_1_1292 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) ec48127_8529_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_13) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_13 ec48127_8529_1_146 ec48127_8529_1_233 (ec48127_8529_1_1277 B K H a J i)

omit g in
theorem ec48127_8529_1_1293 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) ec48127_8529_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_12) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_12 ec48127_8529_1_146 ec48127_8529_1_225 (ec48127_8529_1_1273 B K H a J i)

omit g in
theorem ec48127_8529_1_1296 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_8529_1_395)) (Nat.mul (nat_lit 100) ec48127_8529_1_551) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1087 B K H a J i ec48127_8529_1_395 ec48127_8529_1_551 (nat_lit 100) (ec48127_8529_1_1274 B K H a J i)

omit g in
theorem ec48127_8529_1_1298 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_8529_1_395)) (Nat.mul (nat_lit 100) ec48127_8529_1_556) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1097 B K H a J i ec48127_8529_1_395 ec48127_8529_1_556 (nat_lit 100) (ec48127_8529_1_1276 B K H a J i)

omit g in
theorem ec48127_8529_1_1311 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_27 J) ec48127_8529_1_775 → @LE.le.{0} Real Real.instLE ec48127_8529_1_146 (ec48127_8529_1_27 J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_526 ec48127_8529_1_775) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1104 B K H a J i ec48127_8529_1_146 (ec48127_8529_1_27 J) ec48127_8529_1_526 ec48127_8529_1_775 (ec48127_8529_1_1290 B K H a J i)

omit g in
theorem ec48127_8529_1_1312 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_27 J) ec48127_8529_1_769 → @LE.le.{0} Real Real.instLE ec48127_8529_1_146 (ec48127_8529_1_27 J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_522 ec48127_8529_1_769) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1106 B K H a J i ec48127_8529_1_146 (ec48127_8529_1_27 J) ec48127_8529_1_522 ec48127_8529_1_769 (ec48127_8529_1_1291 B K H a J i)

omit g in
theorem ec48127_8529_1_1313 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_136 ec48127_8529_1_539 → @LT.lt.{0} Real Real.instLT ec48127_8529_1_402 ec48127_8529_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_569 ec48127_8529_1_539) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1103 B K H a J i ec48127_8529_1_402 ec48127_8529_1_136 ec48127_8529_1_569 ec48127_8529_1_539 (ec48127_8529_1_1296 B K H a J i)

omit g in
theorem ec48127_8529_1_1314 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_136 ec48127_8529_1_541 → @LT.lt.{0} Real Real.instLT ec48127_8529_1_402 ec48127_8529_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_577 ec48127_8529_1_541) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1105 B K H a J i ec48127_8529_1_402 ec48127_8529_1_136 ec48127_8529_1_577 ec48127_8529_1_541 (ec48127_8529_1_1298 B K H a J i)

omit g in
theorem ec48127_8529_1_1319 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_789 B) (Nat.add ec48127_8529_1_437 ec48127_8529_1_440) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1265 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_789 B) ec48127_8529_1_420 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_789 B) ec48127_8529_1_519 (ec48127_8529_1_6 B) ec48127_8529_1_293 ec48127_8529_1_223 (ec48127_8529_1_785 B ec48127_8529_1_59 ec48127_8529_1_519 (ec48127_8529_1_380 B) (ec48127_8529_1_790 B)) (ec48127_8529_1_786 B ec48127_8529_1_9 (ec48127_8529_1_6 B) ec48127_8529_1_218 (ec48127_8529_1_980 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48127_8529_1_497 B (ec48127_8529_1_66 B K H g) ec48127_8529_1_1118)))

omit g in
theorem ec48127_8529_1_1321 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_891) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_891 Bool.false (nat_lit 1638399) (ec48127_8529_1_1304 B K H a J i)

omit g in
theorem ec48127_8529_1_1322 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real ec48127_8529_1_146 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_538) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1098 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_146 (nat_lit 0) ec48127_8529_1_538 (ec48127_8529_1_1101 B K H a J i) (ec48127_8529_1_1293 B K H a J i)

omit g in
theorem ec48127_8529_1_1323 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real ec48127_8529_1_146 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_540) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1102 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_146 (nat_lit 0) ec48127_8529_1_540 (ec48127_8529_1_1099 B K H a J i) (ec48127_8529_1_1292 B K H a J i)

omit g in
theorem ec48127_8529_1_1324 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_538) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1322 B K H a J i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit g in
theorem ec48127_8529_1_1325 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_540) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1323 B K H a J i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit g in
theorem ec48127_8529_1_1328 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_8529_1_91) (Nat.mul (nat_lit 70) ec48127_8529_1_506) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1110 B K H a J i (nat_lit 70) (ec48127_8529_1_1309 B K H a J i)

omit g in
theorem ec48127_8529_1_1331 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_8529_1_91) (Nat.mul (nat_lit 70) ec48127_8529_1_504) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1109 B K H a J i (nat_lit 70) (ec48127_8529_1_1308 B K H a J i)

omit g in
theorem ec48127_8529_1_1332 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_969) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_969 Bool.false (nat_lit 1638399) (ec48127_8529_1_1316 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1333 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 16382999892848639)) ec48127_8529_1_529) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_529 Bool.true (nat_lit 16382999892848639) (ec48127_8529_1_1318 B K H a J i)

omit g in
theorem ec48127_8529_1_1340 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_504) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1105 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_504 (ec48127_8529_1_1101 B K H a J i) (ec48127_8529_1_1308 B K H a J i)

omit g in
theorem ec48127_8529_1_1341 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_506) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1103 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_506 (ec48127_8529_1_1099 B K H a J i) (ec48127_8529_1_1309 B K H a J i)

omit g in
theorem ec48127_8529_1_1342 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_504) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1340 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_8529_1_1343 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add (nat_lit 0) ec48127_8529_1_506) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1341 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_8529_1_1344 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_893 ec48127_8529_1_822) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_893 ec48127_8529_1_822 Bool.false Bool.false (ec48127_8529_1_1321 B K H a J i)

omit g in
theorem ec48127_8529_1_1345 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_555) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_555 Bool.false (nat_lit 1638399) (ec48127_8529_1_1324 B K H a J i)

omit g in
theorem ec48127_8529_1_1346 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_557) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_557 Bool.false (nat_lit 1638399) (ec48127_8529_1_1325 B K H a J i)

omit g in
theorem ec48127_8529_1_1347 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_8529_1_149 (ec48127_8529_1_70 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_201 (ec48127_8529_1_759 B) ec48127_8529_1_673 ec48127_8529_1_149 (ec48127_8529_1_70 B) ec48127_8529_1_263 ec48127_8529_1_328 (ec48127_8529_1_794 B ec48127_8529_1_91 ec48127_8529_1_186 (nat_lit 5865) (ec48127_8529_1_786 B (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_8529_1_1008 B))) (ec48127_8529_1_791 B (ec48127_8529_1_6 B) ec48127_8529_1_259 (nat_lit 256) (ec48127_8529_1_785 B ec48127_8529_1_9 (ec48127_8529_1_6 B) ec48127_8529_1_218 (ec48127_8529_1_980 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1319 B K H g)

omit g in
theorem ec48127_8529_1_1351 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_515 B K) (Nat.add ec48127_8529_1_272 ec48127_8529_1_348) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_515 B K) ec48127_8529_1_149 (ec48127_8529_1_70 B) ec48127_8529_1_272 ec48127_8529_1_348 (ec48127_8529_1_533 B K ec48127_8529_1_91 ec48127_8529_1_204 (nat_lit 5865) (ec48127_8529_1_516 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_8529_1_942 B K))) (ec48127_8529_1_527 B K (ec48127_8529_1_6 B) ec48127_8529_1_309 (nat_lit 256) (ec48127_8529_1_513 B K ec48127_8529_1_59 (ec48127_8529_1_6 B) (ec48127_8529_1_378 K) (ec48127_8529_1_517 B K))) (ec48127_8529_1_1347 B K H g)

omit g in
theorem ec48127_8529_1_1352 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_515 B K) ec48127_8529_1_440 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_515 B K) (Nat.add ec48127_8529_1_437 ec48127_8529_1_440) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_515 B K) ec48127_8529_1_437 ec48127_8529_1_440 Bool.true Bool.false (ec48127_8529_1_1351 B K H g)

omit g in
theorem ec48127_8529_1_1353 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 495176015252983506361316802559)) ec48127_8529_1_536) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_536 Bool.true (nat_lit 495176015252983506361316802559) (ec48127_8529_1_1343 B K H a J i)

omit g in
theorem ec48127_8529_1_1354 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 990352030967135616320966492159)) ec48127_8529_1_532) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_532 Bool.true (nat_lit 990352030967135616320966492159) (ec48127_8529_1_1342 B K H a J i)

omit g in
theorem ec48127_8529_1_1355 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_834 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_578 ec48127_8529_1_834) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_578 ec48127_8529_1_834 Bool.false Bool.true (ec48127_8529_1_1346 B K H a J i)

omit g in
theorem ec48127_8529_1_1356 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_852 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_579 ec48127_8529_1_852) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_579 ec48127_8529_1_852 Bool.false Bool.false (ec48127_8529_1_1345 B K H a J i)

omit g in
theorem ec48127_8529_1_1357 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add ec48127_8529_1_313 ec48127_8529_1_387) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_778 B K (ec48127_8529_1_70 B) ec48127_8529_1_313 ec48127_8529_1_387 (ec48127_8529_1_1048 B K) (ec48127_8529_1_721 B K (ec48127_8529_1_6 B) ec48127_8529_1_358 (nat_lit 256) (ec48127_8529_1_715 B K ec48127_8529_1_102 (ec48127_8529_1_6 B) (ec48127_8529_1_501 B K) (ec48127_8529_1_714 B K))) (ec48127_8529_1_1347 B K H g)

omit g in
theorem ec48127_8529_1_1358 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_42 K) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_590 ec48127_8529_1_768) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1259 B K H a J i (ec48127_8529_1_1085 B K H a J i ec48127_8529_1_450 (ec48127_8529_1_42 K) (ec48127_8529_1_1047 B K H a J i) (ec48127_8529_1_1130 B K H a J i))

omit g in
theorem ec48127_8529_1_1359 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_42 K) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_594 ec48127_8529_1_766) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1258 B K H a J i (ec48127_8529_1_1077 B K H a J i ec48127_8529_1_452 (ec48127_8529_1_42 K) (ec48127_8529_1_1046 B K H a J i) (ec48127_8529_1_1129 B K H a J i))

omit g in
theorem ec48127_8529_1_1360 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_594 ec48127_8529_1_766) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1359 B K H a J i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2

omit g in
theorem ec48127_8529_1_1361 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_590 ec48127_8529_1_768) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1358 B K H a J i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2

omit g in
theorem ec48127_8529_1_1362 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.mul (Nat.succ (nat_lit 255)) ec48127_8529_1_480) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_727 B K ec48127_8529_1_480 Bool.true (nat_lit 255) (ec48127_8529_1_1357 B K H g)

omit g in
theorem ec48127_8529_1_1363 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) ec48127_8529_1_625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add ec48127_8529_1_496 ec48127_8529_1_625) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_731 B K ec48127_8529_1_496 ec48127_8529_1_625 Bool.true Bool.false (ec48127_8529_1_1362 B K H g)

omit g in
theorem ec48127_8529_1_1364 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_884) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_884 Bool.false (nat_lit 1638399) (ec48127_8529_1_1361 B K H a J i)

omit g in
theorem ec48127_8529_1_1365 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_885) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_885 Bool.false (nat_lit 1638399) (ec48127_8529_1_1360 B K H a J i)

omit g in
theorem ec48127_8529_1_1366 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE ec48127_8529_1_146 (ec48127_8529_1_27 J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_522 ec48127_8529_1_769) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1312 B K H a J i (ec48127_8529_1_1077 B K H a J i ec48127_8529_1_460 (ec48127_8529_1_27 J) (ec48127_8529_1_1050 B K H a J i) (ec48127_8529_1_1124 B K H a J i))

omit g in
theorem ec48127_8529_1_1367 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE ec48127_8529_1_146 (ec48127_8529_1_27 J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_526 ec48127_8529_1_775) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1311 B K H a J i (ec48127_8529_1_1085 B K H a J i ec48127_8529_1_459 (ec48127_8529_1_27 J) (ec48127_8529_1_1051 B K H a J i) (ec48127_8529_1_1125 B K H a J i))

omit g in
theorem ec48127_8529_1_1368 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_526 ec48127_8529_1_775) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1367 B K H a J i (ec48127_8529_1_270 J hJ)

omit g in
theorem ec48127_8529_1_1369 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_522 ec48127_8529_1_769) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1366 B K H a J i (ec48127_8529_1_270 J hJ)

omit g in
theorem ec48127_8529_1_1370 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_515 B K) (Nat.add ec48127_8529_1_437 ec48127_8529_1_440) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1352 B K H g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_515 B K) ec48127_8529_1_420 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_515 B K) (ec48127_8529_1_6 B) (ec48127_8529_1_30 K) ec48127_8529_1_293 ec48127_8529_1_223 (ec48127_8529_1_516 B K ec48127_8529_1_59 (ec48127_8529_1_6 B) (ec48127_8529_1_378 K) (ec48127_8529_1_517 B K)) (ec48127_8529_1_513 B K ec48127_8529_1_9 (ec48127_8529_1_30 K) ec48127_8529_1_218 (ec48127_8529_1_872 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false B K (ec48127_8529_1_74 B K H g) (ec48127_8529_1_1119 B K H g))))

omit g in
theorem ec48127_8529_1_1371 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_882 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_889 ec48127_8529_1_882) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_889 ec48127_8529_1_882 Bool.false Bool.false (ec48127_8529_1_1364 B K H a J i)

omit g in
theorem ec48127_8529_1_1372 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_876) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_876 Bool.false (nat_lit 1638399) (ec48127_8529_1_1368 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1373 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_875) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_875 Bool.false (nat_lit 1638399) (ec48127_8529_1_1369 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1374 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_8529_1_149 (ec48127_8529_1_53 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_201 (ec48127_8529_1_444 B K) ec48127_8529_1_673 ec48127_8529_1_149 (ec48127_8529_1_53 K) ec48127_8529_1_263 ec48127_8529_1_328 (ec48127_8529_1_527 B K ec48127_8529_1_91 ec48127_8529_1_186 (nat_lit 5865) (ec48127_8529_1_513 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_8529_1_942 B K))) (ec48127_8529_1_533 B K (ec48127_8529_1_30 K) ec48127_8529_1_259 (nat_lit 256) (ec48127_8529_1_516 B K ec48127_8529_1_9 (ec48127_8529_1_30 K) ec48127_8529_1_218 (ec48127_8529_1_872 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1370 B K H g)

omit g in
theorem ec48127_8529_1_1377 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_563 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_883 ec48127_8529_1_563) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_883 ec48127_8529_1_563 Bool.false Bool.true (ec48127_8529_1_1373 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1379 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add ec48127_8529_1_313 ec48127_8529_1_357) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_778 B K (ec48127_8529_1_53 K) ec48127_8529_1_313 ec48127_8529_1_357 (ec48127_8529_1_1048 B K) (ec48127_8529_1_721 B K (ec48127_8529_1_30 K) ec48127_8529_1_346 (nat_lit 256) (ec48127_8529_1_715 B K ec48127_8529_1_52 (ec48127_8529_1_30 K) (ec48127_8529_1_427 B K) (ec48127_8529_1_949 B K))) (ec48127_8529_1_1374 B K H g)

omit g in
theorem ec48127_8529_1_1380 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.mul (Nat.succ (nat_lit 255)) ec48127_8529_1_463) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_727 B K ec48127_8529_1_463 Bool.true (nat_lit 255) (ec48127_8529_1_1379 B K H g)

omit g in
theorem ec48127_8529_1_1381 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) ec48127_8529_1_836 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add ec48127_8529_1_482 ec48127_8529_1_836) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_731 B K ec48127_8529_1_482 ec48127_8529_1_836 Bool.true Bool.true (ec48127_8529_1_1380 B K H g)

omit g in
theorem ec48127_8529_1_1382 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_391 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_30 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_595 ec48127_8529_1_701) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1234 B K H a J i (ec48127_8529_1_1072 B K H a J i (ec48127_8529_1_30 K) ec48127_8529_1_684 (nat_lit 2) (ec48127_8529_1_1144 B K H a J i))

omit g in
theorem ec48127_8529_1_1383 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_595 ec48127_8529_1_701) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1382 B K H a J i (ec48127_8529_1_280 K).2.1

omit g in
theorem ec48127_8529_1_1386 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_874) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_874 Bool.false (nat_lit 1638399) (ec48127_8529_1_1383 B K H a J i)

omit g in
theorem ec48127_8529_1_1387 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add ec48127_8529_1_496 ec48127_8529_1_625) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1363 B K H g (ec48127_8529_1_727 B K ec48127_8529_1_607 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_8529_1_716 B K) (ec48127_8529_1_105 B K) (ec48127_8529_1_242 B K) ec48127_8529_1_473 ec48127_8529_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_8529_1_716 B K) (ec48127_8529_1_30 K) (ec48127_8529_1_6 B) ec48127_8529_1_350 ec48127_8529_1_354 (ec48127_8529_1_713 B K ec48127_8529_1_52 (ec48127_8529_1_30 K) (ec48127_8529_1_427 B K) (ec48127_8529_1_949 B K)) (ec48127_8529_1_713 B K ec48127_8529_1_102 (ec48127_8529_1_6 B) (ec48127_8529_1_501 B K) (ec48127_8529_1_714 B K))) (ec48127_8529_1_715 B K ec48127_8529_1_3 (ec48127_8529_1_242 B K) ec48127_8529_1_252 (ec48127_8529_1_996 B K)) (ec48127_8529_1_1128 B K H g)))

omit g in
theorem ec48127_8529_1_1388 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638324)) ec48127_8529_1_866) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_866 Bool.false (nat_lit 1638324) (ec48127_8529_1_1385 B K H a g J i)

omit g in
theorem ec48127_8529_1_1390 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_972 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_877 ec48127_8529_1_972) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_877 ec48127_8529_1_972 Bool.false Bool.false (ec48127_8529_1_1386 B K H a J i)

omit g in
theorem ec48127_8529_1_1391 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_873 ec48127_8529_1_850) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_873 ec48127_8529_1_850 Bool.false Bool.false (ec48127_8529_1_1388 B K H a g J i)

omit g in
theorem ec48127_8529_1_1396 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638299)) ec48127_8529_1_857) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_857 Bool.false (nat_lit 1638299) (ec48127_8529_1_1393 B K H a g J i)

omit g in
theorem ec48127_8529_1_1403 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_310 K J) (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_621 ec48127_8529_1_608) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1226 B K H a J i (ec48127_8529_1_1218 B K H a J i)

omit g in
theorem ec48127_8529_1_1404 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_310 K J) (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_623 ec48127_8529_1_609) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1227 B K H a J i (ec48127_8529_1_1220 B K H a J i)

omit g in
theorem ec48127_8529_1_1405 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_623 ec48127_8529_1_609) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1404 B K H a J i (ec48127_8529_1_278 K J)

omit g in
theorem ec48127_8529_1_1406 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_621 ec48127_8529_1_608) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1403 B K H a J i (ec48127_8529_1_278 K J)

omit g in
theorem ec48127_8529_1_1407 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_8529_1_858) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_858 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1405 B K H a J i)

omit g in
theorem ec48127_8529_1_1408 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_8529_1_856) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_856 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1406 B K H a J i)

omit g in
theorem ec48127_8529_1_1412 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_865 ec48127_8529_1_906) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_865 ec48127_8529_1_906 Bool.false Bool.false (ec48127_8529_1_1408 B K H a J i)

omit g in
theorem ec48127_8529_1_1428 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638299)) ec48127_8529_1_838) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_838 Bool.false (nat_lit 1638299) (ec48127_8529_1_1423 B K H a J i)

omit g in
theorem ec48127_8529_1_1437 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_810) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_810 Bool.false (nat_lit 1638399) (ec48127_8529_1_1430 B K H a J i)

omit g in
theorem ec48127_8529_1_1442 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 32767)) ec48127_8529_1_830) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_830 Bool.true (nat_lit 32767) (ec48127_8529_1_1439 B K H a J i)

omit g in
theorem ec48127_8529_1_1446 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_863 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_839 ec48127_8529_1_863) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_839 ec48127_8529_1_863 Bool.true Bool.false (ec48127_8529_1_1442 B K H a J i)

omit g in
theorem ec48127_8529_1_1449 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_907 ec48127_8529_1_890) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1244 B K H a J i (ec48127_8529_1_1365 B K H a J i)

omit g in
theorem ec48127_8529_1_1450 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT ec48127_8529_1_402 ec48127_8529_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_569 ec48127_8529_1_539) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1313 B K H a J i (ec48127_8529_1_1328 B K H a J i)

omit g in
theorem ec48127_8529_1_1451 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT ec48127_8529_1_402 ec48127_8529_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_577 ec48127_8529_1_541) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1314 B K H a J i (ec48127_8529_1_1331 B K H a J i)

omit g in
theorem ec48127_8529_1_1452 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_577 ec48127_8529_1_541) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1451 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec48127_8529_1_1453 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_569 ec48127_8529_1_539) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1450 B K H a J i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec48127_8529_1_1456 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 536870911)) ec48127_8529_1_815) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_815 Bool.true (nat_lit 536870911) (ec48127_8529_1_1452 B K H a J i)

omit g in
theorem ec48127_8529_1_1457 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 536870911)) ec48127_8529_1_813) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_813 Bool.true (nat_lit 536870911) (ec48127_8529_1_1453 B K H a J i)

omit g in
theorem ec48127_8529_1_1459 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_566 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_833 ec48127_8529_1_566) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_833 ec48127_8529_1_566 Bool.true Bool.true (ec48127_8529_1_1456 B K H a J i)

omit g in
theorem ec48127_8529_1_1470 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_730 ec48127_8529_1_844) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1462 B K H a J i (ec48127_8529_1_1120 B K H g)

omit g in
theorem ec48127_8529_1_1474 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 24)) ec48127_8529_1_924) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_924 Bool.true (nat_lit 24) (ec48127_8529_1_1470 B K H a g J i)

omit g in
theorem ec48127_8529_1_1476 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_883 ec48127_8529_1_563) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1377 B K H a J hJ i (ec48127_8529_1_1353 B K H a J i)

omit g in
theorem ec48127_8529_1_1477 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_929 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_930 ec48127_8529_1_929) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_930 ec48127_8529_1_929 Bool.true Bool.true (ec48127_8529_1_1474 B K H a g J i)

omit g in
theorem ec48127_8529_1_1482 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_910 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_927 ec48127_8529_1_910) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_927 ec48127_8529_1_910 Bool.true Bool.true (ec48127_8529_1_1476 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1483 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_865 ec48127_8529_1_906) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1412 B K H a J i (ec48127_8529_1_1228 B K H a J i)

omit g in
theorem ec48127_8529_1_1484 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_889 ec48127_8529_1_882) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1371 B K H a J i (ec48127_8529_1_1372 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1487 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_877 ec48127_8529_1_972) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1390 B K H a J i (ec48127_8529_1_1332 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1492 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_983 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_986 ec48127_8529_1_983) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_986 ec48127_8529_1_983 Bool.false Bool.false (ec48127_8529_1_1483 B K H a J i)

omit g in
theorem ec48127_8529_1_1495 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_1014 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_1010 ec48127_8529_1_1014) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_1010 ec48127_8529_1_1014 Bool.false Bool.true (ec48127_8529_1_1487 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1502 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_716 B K) (Nat.add ec48127_8529_1_482 ec48127_8529_1_836) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1381 B K H g (ec48127_8529_1_1387 B K H g)

omit g in
theorem ec48127_8529_1_1503 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_8529_1_149 (ec48127_8529_1_312 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K) (Nat.add ec48127_8529_1_482 ec48127_8529_1_836) ec48127_8529_1_149 (ec48127_8529_1_312 B K) (Nat.mul (nat_lit 5865) ec48127_8529_1_274) (Nat.mul (nat_lit 128) ec48127_8529_1_317) (ec48127_8529_1_721 B K ec48127_8529_1_91 ec48127_8529_1_274 (nat_lit 5865) (ec48127_8529_1_715 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12797952)) (ec48127_8529_1_1019 B K))) (ec48127_8529_1_722 B K (ec48127_8529_1_242 B K) ec48127_8529_1_317 (nat_lit 128) (ec48127_8529_1_713 B K ec48127_8529_1_3 (ec48127_8529_1_242 B K) ec48127_8529_1_252 (ec48127_8529_1_996 B K))) (nat_lit 511) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1502 B K H g)

omit g in
theorem ec48127_8529_1_1504 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) (Nat.add ec48127_8529_1_273 ec48127_8529_1_302) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_655 B K ec48127_8529_1_149 (ec48127_8529_1_312 B K) ec48127_8529_1_273 ec48127_8529_1_302 (ec48127_8529_1_654 B K ec48127_8529_1_91 ec48127_8529_1_197 (nat_lit 5865) (ec48127_8529_1_641 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1571029504)) (ec48127_8529_1_982 B K))) (ec48127_8529_1_650 B K (ec48127_8529_1_242 B K) ec48127_8529_1_265 (nat_lit 128) (ec48127_8529_1_635 B K ec48127_8529_1_37 (ec48127_8529_1_242 B K) ec48127_8529_1_249 (ec48127_8529_1_915 B K))) (ec48127_8529_1_1503 B K H g)

omit g in
theorem ec48127_8529_1_1505 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) (Nat.mul (Nat.succ (nat_lit 65535)) ec48127_8529_1_419) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_652 B K ec48127_8529_1_419 Bool.true (nat_lit 65535) (ec48127_8529_1_1504 B K H g)

omit g in
theorem ec48127_8529_1_1506 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) ec48127_8529_1_565 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) (Nat.add ec48127_8529_1_438 ec48127_8529_1_565) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_644 B K) ec48127_8529_1_438 ec48127_8529_1_565 Bool.true Bool.true (ec48127_8529_1_1505 B K H g)

omit g in
theorem ec48127_8529_1_1508 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_893 ec48127_8529_1_822) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1344 B K H a J i (ec48127_8529_1_1437 B K H a J i)

omit g in
theorem ec48127_8529_1_1509 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_644 B K) (Nat.add ec48127_8529_1_438 ec48127_8529_1_565) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1506 B K H g (ec48127_8529_1_652 B K ec48127_8529_1_523 Bool.true (nat_lit 127) (ec48127_8529_1_655 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_8529_1_242 B K)) (ec48127_8529_1_210 B K ec48127_8529_1_151) ec48127_8529_1_305 ec48127_8529_1_416 (ec48127_8529_1_654 B K (ec48127_8529_1_242 B K) ec48127_8529_1_230 (nat_lit 65536) (ec48127_8529_1_641 B K ec48127_8529_1_37 (ec48127_8529_1_242 B K) ec48127_8529_1_249 (ec48127_8529_1_915 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_8529_1_644 B K) (ec48127_8529_1_200 B K) ec48127_8529_1_151 ec48127_8529_1_321 ec48127_8529_1_224 (ec48127_8529_1_635 B K ec48127_8529_1_78 (ec48127_8529_1_200 B K) (ec48127_8529_1_429 B K) (ec48127_8529_1_643 B K)) (ec48127_8529_1_776 B K (nat_lit 1048576) (ec48127_8529_1_1006 B K))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_8529_1_200 B K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_200 B K) (ec48127_8529_1_1127 B K H g)))))

omit g in
theorem ec48127_8529_1_1510 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_8529_1_152 (ec48127_8529_1_200 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K) (Nat.add ec48127_8529_1_438 ec48127_8529_1_565) ec48127_8529_1_152 (ec48127_8529_1_200 B K) (Nat.mul (nat_lit 1954304) ec48127_8529_1_172) (ec48127_8529_1_145 ec48127_8529_1_78) (ec48127_8529_1_776 B K (nat_lit 1954304) (ec48127_8529_1_1006 B K)) (ec48127_8529_1_641 B K ec48127_8529_1_78 (ec48127_8529_1_200 B K) (ec48127_8529_1_429 B K) (ec48127_8529_1_643 B K)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1509 B K H g)

omit g in
theorem ec48127_8529_1_1511 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_467 B K) (Nat.add ec48127_8529_1_176 ec48127_8529_1_173) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_478 B K ec48127_8529_1_152 (ec48127_8529_1_200 B K) ec48127_8529_1_176 ec48127_8529_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_467 B K) ec48127_8529_1_91 ec48127_8529_1_122 (nat_lit 1954304) (ec48127_8529_1_470 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817220)) (ec48127_8529_1_837 B K))) (ec48127_8529_1_472 B K ec48127_8529_1_0 (ec48127_8529_1_200 B K) ec48127_8529_1_245 (ec48127_8529_1_468 B K)) (ec48127_8529_1_1510 B K H g)

omit g in
theorem ec48127_8529_1_1512 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_467 B K) ec48127_8529_1_284 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_467 B K) (Nat.add ec48127_8529_1_379 ec48127_8529_1_284) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_467 B K) ec48127_8529_1_379 ec48127_8529_1_284 Bool.true Bool.true (ec48127_8529_1_1511 B K H g)

omit g in
theorem ec48127_8529_1_1513 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_467 B K) (Nat.add ec48127_8529_1_379 ec48127_8529_1_284) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1512 B K H g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_467 B K) ec48127_8529_1_170 Bool.true (nat_lit 1954302) (ec48127_8529_1_478 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_467 B K)) (ec48127_8529_1_905 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec48127_8529_1_1514 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_749 B K) (Nat.add ec48127_8529_1_268 ec48127_8529_1_292) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_749 B K) ec48127_8529_1_152 (ec48127_8529_1_200 B K) ec48127_8529_1_268 ec48127_8529_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_749 B K) ec48127_8529_1_91 ec48127_8529_1_182 (nat_lit 1954304) (ec48127_8529_1_1020 B K)) (ec48127_8529_1_746 B K ec48127_8529_1_64 (ec48127_8529_1_200 B K) (ec48127_8529_1_518 B K) (ec48127_8529_1_742 B K)) (ec48127_8529_1_1510 B K H g)

omit g in
theorem ec48127_8529_1_1515 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_749 B K) ec48127_8529_1_486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_749 B K) (Nat.add ec48127_8529_1_422 ec48127_8529_1_486) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_749 B K) ec48127_8529_1_422 ec48127_8529_1_486 Bool.true Bool.false (ec48127_8529_1_1514 B K H g)

omit g in
theorem ec48127_8529_1_1516 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE ec48127_8529_1_91 (ec48127_8529_1_200 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K) (Nat.add ec48127_8529_1_379 ec48127_8529_1_284) ec48127_8529_1_91 (ec48127_8529_1_200 B K) ec48127_8529_1_123 (ec48127_8529_1_86 ec48127_8529_1_0) (ec48127_8529_1_905 B K) (ec48127_8529_1_470 B K ec48127_8529_1_0 (ec48127_8529_1_200 B K) ec48127_8529_1_245 (ec48127_8529_1_468 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec48127_8529_1_1513 B K H g)

omit g in
theorem ec48127_8529_1_1517 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_578 ec48127_8529_1_834) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1355 B K H a J i (ec48127_8529_1_1457 B K H a J i)

omit g in
theorem ec48127_8529_1_1518 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_744 B K) (Nat.add ec48127_8529_1_202 ec48127_8529_1_326) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_744 B K) ec48127_8529_1_91 (ec48127_8529_1_200 B K) ec48127_8529_1_202 ec48127_8529_1_326 (ec48127_8529_1_754 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_8529_1_1005 B K)) (ec48127_8529_1_960 B K) (ec48127_8529_1_1516 B K H g)

omit g in
theorem ec48127_8529_1_1519 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_833 ec48127_8529_1_566) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1459 B K H a J i (ec48127_8529_1_1354 B K H a J i)

omit g in
theorem ec48127_8529_1_1520 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_749 B K) (Nat.add ec48127_8529_1_422 ec48127_8529_1_486) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1515 B K H g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_8529_1_749 B K) (ec48127_8529_1_351 B K) (ec48127_8529_1_398 B K) ec48127_8529_1_401 ec48127_8529_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_8529_1_749 B K) (ec48127_8529_1_200 B K) ec48127_8529_1_91 ec48127_8529_1_319 ec48127_8529_1_182 (ec48127_8529_1_748 B K ec48127_8529_1_64 (ec48127_8529_1_200 B K) (ec48127_8529_1_518 B K) (ec48127_8529_1_742 B K)) (ec48127_8529_1_1020 B K)) (ec48127_8529_1_746 B K ec48127_8529_1_16 (ec48127_8529_1_398 B K) ec48127_8529_1_250 (ec48127_8529_1_958 B K)) (ec48127_8529_1_353 B K))

omit g in
theorem ec48127_8529_1_1521 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_873 ec48127_8529_1_850) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1391 B K H a g J i (ec48127_8529_1_1428 B K H a J i)

omit g in
theorem ec48127_8529_1_1522 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_909 ec48127_8529_1_913) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_909 ec48127_8529_1_913 Bool.true Bool.false (ec48127_8529_1_1519 B K H a J i)

omit g in
theorem ec48127_8529_1_1523 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_744 B K) (Nat.add ec48127_8529_1_489 ec48127_8529_1_400) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_744 B K) ec48127_8529_1_489 ec48127_8529_1_400 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_8529_1_744 B K) (ec48127_8529_1_398 B K) (ec48127_8529_1_351 B K) ec48127_8529_1_221 ec48127_8529_1_403 (ec48127_8529_1_754 B K ec48127_8529_1_25 (ec48127_8529_1_398 B K) ec48127_8529_1_241 (ec48127_8529_1_959 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_8529_1_744 B K) (ec48127_8529_1_200 B K) ec48127_8529_1_91 ec48127_8529_1_326 ec48127_8529_1_195 (ec48127_8529_1_960 B K) (ec48127_8529_1_750 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_8529_1_1005 B K))) (ec48127_8529_1_353 B K)) (ec48127_8529_1_1518 B K H g)

omit g in
theorem ec48127_8529_1_1524 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_8529_1_139 (ec48127_8529_1_398 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K) (Nat.add ec48127_8529_1_422 ec48127_8529_1_486) ec48127_8529_1_139 (ec48127_8529_1_398 B K) (Nat.mul (nat_lit 1954305) ec48127_8529_1_193) (ec48127_8529_1_132 ec48127_8529_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_749 B K) ec48127_8529_1_91 ec48127_8529_1_193 (nat_lit 1954305) (ec48127_8529_1_746 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817228)) (ec48127_8529_1_1004 B K))) (ec48127_8529_1_748 B K ec48127_8529_1_16 (ec48127_8529_1_398 B K) ec48127_8529_1_250 (ec48127_8529_1_958 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1520 B K H g)

omit g in
theorem ec48127_8529_1_1525 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_978 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_973 ec48127_8529_1_978) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_973 ec48127_8529_1_978 Bool.false Bool.false (ec48127_8529_1_1521 B K H a g J i)

omit g in
theorem ec48127_8529_1_1526 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_598 B K) (Nat.add ec48127_8529_1_162 ec48127_8529_1_163) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_604 B K ec48127_8529_1_139 (ec48127_8529_1_398 B K) ec48127_8529_1_162 ec48127_8529_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_598 B K) ec48127_8529_1_91 ec48127_8529_1_125 (nat_lit 1954305) (ec48127_8529_1_592 B K (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817224)) (ec48127_8529_1_903 B K))) (ec48127_8529_1_601 B K ec48127_8529_1_22 (ec48127_8529_1_398 B K) ec48127_8529_1_239 (ec48127_8529_1_597 B K)) (ec48127_8529_1_1524 B K H g)

omit g in
theorem ec48127_8529_1_1527 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_598 B K) ec48127_8529_1_285 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_598 B K) (Nat.add ec48127_8529_1_385 ec48127_8529_1_285) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_598 B K) ec48127_8529_1_385 ec48127_8529_1_285 Bool.true Bool.true (ec48127_8529_1_1526 B K H g)

omit g in
theorem ec48127_8529_1_1528 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_8529_1_398 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_200 B K)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K) (Nat.add ec48127_8529_1_489 ec48127_8529_1_400) (ec48127_8529_1_398 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_200 B K)) (ec48127_8529_1_133 ec48127_8529_1_25) (Nat.mul (nat_lit 2) ec48127_8529_1_298) (ec48127_8529_1_750 B K ec48127_8529_1_25 (ec48127_8529_1_398 B K) ec48127_8529_1_241 (ec48127_8529_1_959 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_744 B K) (ec48127_8529_1_200 B K) ec48127_8529_1_298 (nat_lit 2) (ec48127_8529_1_754 B K ec48127_8529_1_57 (ec48127_8529_1_200 B K) (ec48127_8529_1_514 B K) (ec48127_8529_1_751 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec48127_8529_1_1523 B K H g)

omit g in
theorem ec48127_8529_1_1529 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_598 B K) (Nat.add ec48127_8529_1_385 ec48127_8529_1_285) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_1527 B K H g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_598 B K) ec48127_8529_1_181 Bool.true (nat_lit 905728) (ec48127_8529_1_604 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_598 B K)) (ec48127_8529_1_964 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec48127_8529_1_1530 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_8529_1_151 (ec48127_8529_1_398 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K) (Nat.add ec48127_8529_1_385 ec48127_8529_1_285) ec48127_8529_1_151 (ec48127_8529_1_398 B K) (Nat.mul (nat_lit 1048576) ec48127_8529_1_117) (ec48127_8529_1_92 ec48127_8529_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_598 B K) ec48127_8529_1_91 ec48127_8529_1_117 (nat_lit 1048576) (ec48127_8529_1_964 B K)) (ec48127_8529_1_592 B K ec48127_8529_1_22 (ec48127_8529_1_398 B K) ec48127_8529_1_239 (ec48127_8529_1_597 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1529 B K H g)

omit g in
theorem ec48127_8529_1_1531 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 20) ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec48127_8529_1_398 B K)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 20) (nat_lit 0) ec48127_8529_1_91 (ec48127_8529_1_398 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec48127_8529_1_1530 B K H g)

omit g in
theorem ec48127_8529_1_1534 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_839 ec48127_8529_1_863) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1446 B K H a J i (ec48127_8529_1_1396 B K H a g J i)

omit g in
theorem ec48127_8529_1_1551 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_986 ec48127_8529_1_983) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1492 B K H a J i (ec48127_8529_1_1484 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1557 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_927 ec48127_8529_1_910) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1482 B K H a J hJ i (ec48127_8529_1_1517 B K H a J i)

omit g in
theorem ec48127_8529_1_1558 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_1040 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_1007 ec48127_8529_1_1040) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_1007 ec48127_8529_1_1040 Bool.true Bool.false (ec48127_8529_1_1557 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1560 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_973 ec48127_8529_1_978) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1525 B K H a g J i (ec48127_8529_1_1508 B K H a J i)

omit g in
theorem ec48127_8529_1_1575 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i

omit g in
theorem ec48127_8529_1_1577 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i

omit g in
theorem ec48127_8529_1_1579 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i

omit g in
theorem ec48127_8529_1_1580 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i

omit g in
theorem ec48127_8529_1_1581 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i

omit g in
theorem ec48127_8529_1_1583 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i

omit g in
theorem ec48127_8529_1_1588 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec48127_8529_1_1574 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec48127_8529_1_200 B K)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J))) ↦ ec48127_8529_1_83 (ec48127_8529_1_1574 B K) (ec48127_8529_1_200 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48127_8529_1_1574 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_8529_1_1574 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48127_8529_1_1578 B K H a J i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_8529_1_1574 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_707 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_8529_1_1578 B K H a J i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48127_8529_1_1582 B K H a J i).1 ((ec48127_8529_1_617 B K H a J i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_430 K J) (ec48127_8529_1_436 K J).1))) (ec48127_8529_1_1586 B K H a J i h))) (ec48127_8529_1_1528 B K H g)

omit g in
@[reducible] noncomputable def ec48127_9062_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_71

omit g in
@[reducible] noncomputable def ec48127_9062_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_61

omit g in
@[reducible] noncomputable def ec48127_9062_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_61

omit g in
@[reducible] noncomputable def ec48127_9062_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_71

omit g in
@[reducible] noncomputable def ec48127_9062_1_94 :
    Nat :=
  ec48127_9062_1_87 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_95 :
    Nat :=
  ec48127_9062_1_81 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_107 :
    Nat :=
  ec48127_9062_1_75 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_108 :
    Nat :=
  ec48127_9062_1_89 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_110

omit g in
@[reducible] noncomputable def ec48127_9062_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_93

omit g in
@[reducible] noncomputable def ec48127_9062_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_109

omit g in
@[reducible] noncomputable def ec48127_9062_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_99

omit g in
@[reducible] noncomputable def ec48127_9062_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_109

omit g in
@[reducible] noncomputable def ec48127_9062_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_91

omit g in
@[reducible] noncomputable def ec48127_9062_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_91

omit g in
@[reducible] noncomputable def ec48127_9062_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_110

omit g in
@[reducible] noncomputable def ec48127_9062_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_99

omit g in
@[reducible] noncomputable def ec48127_9062_1_138 :
    Nat :=
  ec48127_9062_1_130 (nat_lit 1)

omit g in
theorem ec48127_9062_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_93), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 s ec48127_9062_1_93 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec48127_9062_1_93

omit g in
theorem ec48127_9062_1_142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_93) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec48127_9062_1_93

omit g in
@[reducible] noncomputable def ec48127_9062_1_143 :
    Nat :=
  ec48127_9062_1_125 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_145 :
    Nat :=
  ec48127_9062_1_87 ec48127_9062_1_29

omit g in
@[reducible] noncomputable def ec48127_9062_1_148 :
    Nat :=
  ec48127_9062_1_75 ec48127_9062_1_6

omit g in
@[reducible] noncomputable def ec48127_9062_1_149 :
    Nat :=
  ec48127_9062_1_123 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_150 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_9062_1_108

omit g in
theorem ec48127_9062_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_93) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec48127_9062_1_93

omit g in
@[reducible] noncomputable def ec48127_9062_1_155 :
    Nat :=
  ec48127_9062_1_126 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_156 :
    Nat :=
  ec48127_9062_1_137 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_158 :
    Nat :=
  ec48127_9062_1_113 (nat_lit 1)

omit g in
theorem ec48127_9062_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_93) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec48127_9062_1_93

omit g in
@[reducible] noncomputable def ec48127_9062_1_160 :
    Nat :=
  ec48127_9062_1_115 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_161 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_9062_1_95

omit g in
@[reducible] noncomputable def ec48127_9062_1_162 :
    Nat :=
  ec48127_9062_1_116 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_167 :
    Nat :=
  ec48127_9062_1_119 (nat_lit 1)

omit g in
theorem ec48127_9062_1_170 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_9062_1_93) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec48127_9062_1_93 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec48127_9062_1_93

omit g in
@[reducible] noncomputable def ec48127_9062_1_171 :
    Nat :=
  ec48127_9062_1_81 ec48127_9062_1_29

omit g in
@[reducible] noncomputable def ec48127_9062_1_172 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_107

omit g in
@[reducible] noncomputable def ec48127_9062_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_147

omit g in
@[reducible] noncomputable def ec48127_9062_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_147

omit g in
@[reducible] noncomputable def ec48127_9062_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_169

omit g in
@[reducible] noncomputable def ec48127_9062_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_169

omit g in
@[reducible] noncomputable def ec48127_9062_1_184 :
    Nat :=
  ec48127_9062_1_113 ec48127_9062_1_16

omit g in
@[reducible] noncomputable def ec48127_9062_1_190 :
    Nat :=
  ec48127_9062_1_123 ec48127_9062_1_7

omit g in
@[reducible] noncomputable def ec48127_9062_1_191 :
    Nat :=
  ec48127_9062_1_130 ec48127_9062_1_16

omit g in
@[reducible] noncomputable def ec48127_9062_1_192 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_9062_1_145

omit g in
@[reducible] noncomputable def ec48127_9062_1_193 :
    Nat :=
  ec48127_9062_1_174 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_195 :
    Nat :=
  ec48127_9062_1_176 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_197 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_9062_1_160

omit g in
@[reducible] noncomputable def ec48127_9062_1_198 :
    Nat :=
  ec48127_9062_1_126 ec48127_9062_1_8

omit g in
@[reducible] noncomputable def ec48127_9062_1_200 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_9062_1_152

omit g in
@[reducible] noncomputable def ec48127_9062_1_202 :
    Nat :=
  ec48127_9062_1_137 ec48127_9062_1_3

omit g in
@[reducible] noncomputable def ec48127_9062_1_206 :
    Nat :=
  ec48127_9062_1_115 ec48127_9062_1_15

omit g in
@[reducible] noncomputable def ec48127_9062_1_208 :
    Nat :=
  Nat.mul (nat_lit 20493) ec48127_9062_1_143

omit g in
@[reducible] noncomputable def ec48127_9062_1_209 :
    Nat :=
  ec48127_9062_1_178 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_210 :
    Nat :=
  ec48127_9062_1_116 ec48127_9062_1_7

omit g in
@[reducible] noncomputable def ec48127_9062_1_211 :
    Nat :=
  ec48127_9062_1_119 ec48127_9062_1_3

omit g in
@[reducible] noncomputable def ec48127_9062_1_212 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_9062_1_156

omit g in
@[reducible] noncomputable def ec48127_9062_1_219 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_9062_1_149

omit g in
@[reducible] noncomputable def ec48127_9062_1_222 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_9062_1_158

omit g in
@[reducible] noncomputable def ec48127_9062_1_226 :
    Nat :=
  ec48127_9062_1_173 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_232 :
    Nat :=
  ec48127_9062_1_125 ec48127_9062_1_8

omit g in
@[reducible] noncomputable def ec48127_9062_1_237 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec48127_9062_1_172

omit g in
@[reducible] noncomputable def ec48127_9062_1_240 :
    Nat → Nat :=
  Nat.add ec48127_9062_1_200

omit g in
@[reducible] noncomputable def ec48127_9062_1_247 :
    Nat :=
  ec48127_9062_1_178 ec48127_9062_1_5

omit g in
@[reducible] noncomputable def ec48127_9062_1_249 :
    Nat :=
  ec48127_9062_1_115 ec48127_9062_1_73

omit g in
@[reducible] noncomputable def ec48127_9062_1_250 :
    Nat :=
  ec48127_9062_1_125 ec48127_9062_1_58

omit g in
@[reducible] noncomputable def ec48127_9062_1_252 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_195

omit g in
@[reducible] noncomputable def ec48127_9062_1_253 :
    Nat :=
  ec48127_9062_1_130 ec48127_9062_1_60

omit g in
@[reducible] noncomputable def ec48127_9062_1_254 :
    Nat :=
  ec48127_9062_1_137 ec48127_9062_1_44

omit g in
@[reducible] noncomputable def ec48127_9062_1_256 :
    Nat :=
  ec48127_9062_1_123 ec48127_9062_1_70

omit g in
@[reducible] noncomputable def ec48127_9062_1_257 :
    Nat :=
  Nat.mul (nat_lit 20493) ec48127_9062_1_226

omit g in
@[reducible] noncomputable def ec48127_9062_1_258 :
    Nat :=
  ec48127_9062_1_126 ec48127_9062_1_58

omit g in
@[reducible] noncomputable def ec48127_9062_1_260 :
    Nat :=
  ec48127_9062_1_113 ec48127_9062_1_60

omit g in
@[reducible] noncomputable def ec48127_9062_1_263 :
    Nat :=
  Nat.mul (nat_lit 7) ec48127_9062_1_195

omit g in
@[reducible] noncomputable def ec48127_9062_1_265 :
    Nat :=
  ec48127_9062_1_173 ec48127_9062_1_12

omit g in
@[reducible] noncomputable def ec48127_9062_1_266 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_9062_1_209

omit g in
@[reducible] noncomputable def ec48127_9062_1_268 :
    Nat :=
  ec48127_9062_1_176 ec48127_9062_1_5

omit g in
@[reducible] noncomputable def ec48127_9062_1_270 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_9062_1_210

omit g in
@[reducible] noncomputable def ec48127_9062_1_271 :
    Nat :=
  ec48127_9062_1_119 ec48127_9062_1_44

omit g in
@[reducible] noncomputable def ec48127_9062_1_272 :
    Nat :=
  ec48127_9062_1_116 ec48127_9062_1_70

omit g in
@[reducible] noncomputable def ec48127_9062_1_275 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_9062_1_226

omit g in
@[reducible] noncomputable def ec48127_9062_1_276 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_206

omit g in
@[reducible] noncomputable def ec48127_9062_1_277 :
    Nat :=
  ec48127_9062_1_135 ec48127_9062_1_73

omit g in
@[reducible] noncomputable def ec48127_9062_1_278 :
    Nat :=
  ec48127_9062_1_174 ec48127_9062_1_12

omit g in
@[reducible] noncomputable def ec48127_9062_1_279 :
    Nat :=
  Nat.mul (nat_lit 594) ec48127_9062_1_190

omit g in
@[reducible] noncomputable def ec48127_9062_1_285 :
    Nat :=
  ec48127_9062_1_178 ec48127_9062_1_56

omit g in
@[reducible] noncomputable def ec48127_9062_1_286 :
    Nat :=
  ec48127_9062_1_176 ec48127_9062_1_56

omit g in
@[reducible] noncomputable def ec48127_9062_1_288 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_277

omit g in
@[reducible] noncomputable def ec48127_9062_1_290 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_249

omit g in
@[reducible] noncomputable def ec48127_9062_1_292 :
    Nat :=
  ec48127_9062_1_174 ec48127_9062_1_57

omit g in
@[reducible] noncomputable def ec48127_9062_1_294 :
    Nat :=
  ec48127_9062_1_173 ec48127_9062_1_57

omit g in
@[reducible] noncomputable def ec48127_9062_1_295 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_9062_1_253

omit g in
@[reducible] noncomputable def ec48127_9062_1_300 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_271

omit g in
@[reducible] noncomputable def ec48127_9062_1_302 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_9062_1_250

omit g in
@[reducible] noncomputable def ec48127_9062_1_303 :
    Nat :=
  Nat.mul (nat_lit 12800) ec48127_9062_1_258

omit g in
@[reducible] noncomputable def ec48127_9062_1_305 :
    Nat :=
  Nat.mul (nat_lit 2) ec48127_9062_1_254

omit g in
@[reducible] noncomputable def ec48127_9062_1_306 :
    Nat :=
  Nat.add ec48127_9062_1_247 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec48127_9062_1_307 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_9062_1_272

omit g in
@[reducible] noncomputable def ec48127_9062_1_312 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1305)) ec48127_9062_1_252

omit g in
@[reducible] noncomputable def ec48127_9062_1_313 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_9062_1_294

omit g in
@[reducible] noncomputable def ec48127_9062_1_314 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_9062_1_285

omit g in
@[reducible] noncomputable def ec48127_9062_1_317 :
    Nat :=
  ec48127_9062_1_173 ec48127_9062_1_100

omit g in
@[reducible] noncomputable def ec48127_9062_1_318 :
    Nat :=
  ec48127_9062_1_176 ec48127_9062_1_103

omit g in
@[reducible] noncomputable def ec48127_9062_1_322 :
    Nat :=
  ec48127_9062_1_174 ec48127_9062_1_100

omit g in
@[reducible] noncomputable def ec48127_9062_1_323 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_9062_1_286

omit g in
@[reducible] noncomputable def ec48127_9062_1_327 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_9062_1_292

omit g in
@[reducible] noncomputable def ec48127_9062_1_334 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec48127_9062_1_306

omit g in
@[reducible] noncomputable def ec48127_9062_1_335 :
    Nat :=
  Nat.add ec48127_9062_1_150 ec48127_9062_1_148

omit g in
@[reducible] noncomputable def ec48127_9062_1_337 :
    Nat :=
  Nat.mul (nat_lit 1280) ec48127_9062_1_322

omit g in
@[reducible] noncomputable def ec48127_9062_1_342 :
    Nat :=
  Nat.mul (nat_lit 128) ec48127_9062_1_318

omit g in
@[reducible] noncomputable def ec48127_9062_1_379 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_369

omit g in
@[reducible] noncomputable def ec48127_9062_1_380 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_369

omit g in
@[reducible] noncomputable def ec48127_9062_1_382 :
    Nat :=
  ec48127_9062_1_240 ec48127_9062_1_276

omit g in
@[reducible] noncomputable def ec48127_9062_1_385 :
    Nat :=
  Nat.add ec48127_9062_1_277 ec48127_9062_1_206

omit g in
@[reducible] noncomputable def ec48127_9062_1_387 :
    Nat :=
  ec48127_9062_1_379 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_393 :
    Nat :=
  Nat.add ec48127_9062_1_219 ec48127_9062_1_270

omit g in
@[reducible] noncomputable def ec48127_9062_1_394 :
    Nat :=
  Nat.add ec48127_9062_1_224 ec48127_9062_1_249

omit g in
@[reducible] noncomputable def ec48127_9062_1_395 :
    Nat :=
  Nat.add ec48127_9062_1_260 ec48127_9062_1_191

omit g in
@[reducible] noncomputable def ec48127_9062_1_398 :
    Nat :=
  ec48127_9062_1_380 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_403 :
    Nat :=
  Nat.add ec48127_9062_1_208 ec48127_9062_1_303

omit g in
@[reducible] noncomputable def ec48127_9062_1_406 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_9062_1_398

omit g in
@[reducible] noncomputable def ec48127_9062_1_407 :
    Nat :=
  Nat.add ec48127_9062_1_305 ec48127_9062_1_211

omit g in
@[reducible] noncomputable def ec48127_9062_1_409 :
    Nat :=
  ec48127_9062_1_240 ec48127_9062_1_290

omit g in
@[reducible] noncomputable def ec48127_9062_1_410 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_9062_1_387

omit g in
@[reducible] noncomputable def ec48127_9062_1_412 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_9062_1_387

omit g in
@[reducible] noncomputable def ec48127_9062_1_414 :
    Nat :=
  Nat.add ec48127_9062_1_212 ec48127_9062_1_300

omit g in
@[reducible] noncomputable def ec48127_9062_1_416 :
    Nat :=
  Nat.add ec48127_9062_1_302 ec48127_9062_1_198

omit g in
@[reducible] noncomputable def ec48127_9062_1_418 :
    Nat :=
  Nat.add ec48127_9062_1_222 ec48127_9062_1_295

omit g in
@[reducible] noncomputable def ec48127_9062_1_420 :
    Nat :=
  ec48127_9062_1_23 ec48127_9062_1_385

omit g in
@[reducible] noncomputable def ec48127_9062_1_421 :
    Nat :=
  ec48127_9062_1_9 ec48127_9062_1_395

omit g in
@[reducible] noncomputable def ec48127_9062_1_423 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec48127_9062_1_393

omit g in
@[reducible] noncomputable def ec48127_9062_1_426 :
    Nat :=
  ec48127_9062_1_23 ec48127_9062_1_394

omit g in
@[reducible] noncomputable def ec48127_9062_1_437 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_48

omit g in
@[reducible] noncomputable def ec48127_9062_1_438 :
    Nat :=
  Nat.add ec48127_9062_1_279 ec48127_9062_1_307

omit g in
@[reducible] noncomputable def ec48127_9062_1_440 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec48127_9062_1_414

omit g in
@[reducible] noncomputable def ec48127_9062_1_441 :
    Nat :=
  ec48127_9062_1_18 ec48127_9062_1_403

omit g in
@[reducible] noncomputable def ec48127_9062_1_442 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191749969198079)) ec48127_9062_1_412

omit g in
@[reducible] noncomputable def ec48127_9062_1_443 :
    Nat :=
  ec48127_9062_1_23 ec48127_9062_1_407

omit g in
@[reducible] noncomputable def ec48127_9062_1_444 :
    Nat :=
  ec48127_9062_1_13 ec48127_9062_1_416

omit g in
@[reducible] noncomputable def ec48127_9062_1_447 :
    Nat :=
  Nat.add ec48127_9062_1_275 ec48127_9062_1_327

omit g in
@[reducible] noncomputable def ec48127_9062_1_452 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_90

omit g in
@[reducible] noncomputable def ec48127_9062_1_453 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_90

omit g in
@[reducible] noncomputable def ec48127_9062_1_455 :
    Nat :=
  Nat.add ec48127_9062_1_314 ec48127_9062_1_263

omit g in
@[reducible] noncomputable def ec48127_9062_1_456 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_9062_1_437

omit g in
@[reducible] noncomputable def ec48127_9062_1_461 :
    Nat :=
  ec48127_9062_1_9 ec48127_9062_1_438

omit g in
@[reducible] noncomputable def ec48127_9062_1_464 :
    Nat :=
  Nat.add ec48127_9062_1_257 ec48127_9062_1_337

omit g in
@[reducible] noncomputable def ec48127_9062_1_470 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_157

omit g in
@[reducible] noncomputable def ec48127_9062_1_474 :
    Nat :=
  Nat.add ec48127_9062_1_266 ec48127_9062_1_342

omit g in
@[reducible] noncomputable def ec48127_9062_1_476 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_157

omit g in
@[reducible] noncomputable def ec48127_9062_1_480 :
    Nat :=
  ec48127_9062_1_13 ec48127_9062_1_447

omit g in
@[reducible] noncomputable def ec48127_9062_1_483 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec48127_9062_1_455

omit g in
@[reducible] noncomputable def ec48127_9062_1_486 :
    Nat :=
  Nat.add ec48127_9062_1_313 ec48127_9062_1_317

omit g in
@[reducible] noncomputable def ec48127_9062_1_496 :
    Nat :=
  ec48127_9062_1_9 ec48127_9062_1_464

omit g in
@[reducible] noncomputable def ec48127_9062_1_498 :
    Nat :=
  ec48127_9062_1_18 ec48127_9062_1_474

omit g in
@[reducible] noncomputable def ec48127_9062_1_505 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_248

omit g in
theorem ec48127_9062_1_507 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_93 d) :=
  fun (B K : Real) ↦ ec48127_9062_1_159 (ec48127_9062_1_430 B K)

omit g in
theorem ec48127_9062_1_508 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K) d t :=
  fun (B K : Real) ↦ ec48127_9062_1_153 (ec48127_9062_1_430 B K)

omit g in
theorem ec48127_9062_1_509 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K) ec48127_9062_1_93 (ec48127_9062_1_430 B K) :=
  fun (B K : Real) ↦ ec48127_9062_1_140 (ec48127_9062_1_430 B K)

omit g in
theorem ec48127_9062_1_512 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_93 d) :=
  fun (B K : Real) ↦ ec48127_9062_1_142 (ec48127_9062_1_430 B K)

omit g in
theorem ec48127_9062_1_515 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_510 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_510 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_9062_1_510 B K)

omit g in
theorem ec48127_9062_1_518 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_510 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_510 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_510 B K)

omit g in
theorem ec48127_9062_1_523 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454

omit g in
theorem ec48127_9062_1_524 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454

omit g in
theorem ec48127_9062_1_526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454

omit g in
theorem ec48127_9062_1_527 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 ec48127_9062_1_91 ec48127_9062_1_454 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454

omit g in
theorem ec48127_9062_1_529 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_528 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_9062_1_528

omit g in
theorem ec48127_9062_1_533 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_528 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_528 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_9062_1_528

omit g in
theorem ec48127_9062_1_536 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_9062_1_528

omit g in
theorem ec48127_9062_1_545 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501

omit g in
theorem ec48127_9062_1_547 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501 ec48127_9062_1_61 ec48127_9062_1_501 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501

omit g in
theorem ec48127_9062_1_548 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501

omit g in
theorem ec48127_9062_1_550 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_544 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_544 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_9062_1_544

omit g in
theorem ec48127_9062_1_554 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_544 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_544 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_9062_1_544

omit g in
@[reducible] noncomputable def ec48127_9062_1_572 :
    Nat :=
  Nat.add ec48127_9062_1_486 ec48127_9062_1_278

omit g in
@[reducible] noncomputable def ec48127_9062_1_580 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec48127_9062_1_572

omit g in
@[reducible] noncomputable def ec48127_9062_1_581 :
    Nat :=
  Nat.add ec48127_9062_1_498 ec48127_9062_1_312

omit g in
@[reducible] noncomputable def ec48127_9062_1_583 :
    Nat :=
  Nat.add ec48127_9062_1_334 ec48127_9062_1_483

omit g in
@[reducible] noncomputable def ec48127_9062_1_585 :
    Nat :=
  Nat.add ec48127_9062_1_382 ec48127_9062_1_426

omit g in
theorem ec48127_9062_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543

omit g in
theorem ec48127_9062_1_592 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543

omit g in
theorem ec48127_9062_1_593 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) ec48127_9062_1_99 (ec48127_9062_1_558 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K)

omit g in
theorem ec48127_9062_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 ec48127_9062_1_147 ec48127_9062_1_543 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543

omit g in
theorem ec48127_9062_1_596 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_99 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K)

omit g in
theorem ec48127_9062_1_598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543

omit g in
theorem ec48127_9062_1_599 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K)

omit g in
theorem ec48127_9062_1_602 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_99 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K)

omit g in
theorem ec48127_9062_1_603 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_589 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_589 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_589 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_9062_1_589

omit g in
theorem ec48127_9062_1_604 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_589 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_9062_1_589

omit g in
theorem ec48127_9062_1_605 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_597 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_597 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_597 K)

omit g in
theorem ec48127_9062_1_606 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_589 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_589 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_9062_1_589

omit g in
theorem ec48127_9062_1_607 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_597 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_597 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_9062_1_597 K)

omit g in
theorem ec48127_9062_1_608 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_9062_1_589

omit g in
theorem ec48127_9062_1_609 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_597 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_597 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_597 K)

omit g in
theorem ec48127_9062_1_610 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_9062_1_589

omit g in
theorem ec48127_9062_1_615 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568

omit g in
theorem ec48127_9062_1_616 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570

omit g in
theorem ec48127_9062_1_617 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568

omit g in
theorem ec48127_9062_1_618 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 ec48127_9062_1_109 ec48127_9062_1_568 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568

omit g in
theorem ec48127_9062_1_619 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 ec48127_9062_1_110 ec48127_9062_1_570 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570

omit g in
theorem ec48127_9062_1_620 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568

omit g in
theorem ec48127_9062_1_622 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570

omit g in
theorem ec48127_9062_1_623 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570

omit g in
theorem ec48127_9062_1_624 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_613 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_613 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_9062_1_613

omit g in
theorem ec48127_9062_1_626 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_9062_1_613

omit g in
theorem ec48127_9062_1_627 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_611 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_9062_1_611

omit g in
theorem ec48127_9062_1_628 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_613 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_9062_1_613

omit g in
theorem ec48127_9062_1_629 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_9062_1_611

omit g in
theorem ec48127_9062_1_630 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577

omit g in
theorem ec48127_9062_1_631 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577

omit g in
@[reducible] noncomputable def ec48127_9062_1_633 :
    Nat :=
  Nat.add ec48127_9062_1_406 ec48127_9062_1_453

omit g in
@[reducible] noncomputable def ec48127_9062_1_634 :
    Nat :=
  Nat.add ec48127_9062_1_456 ec48127_9062_1_410

omit g in
theorem ec48127_9062_1_636 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577 ec48127_9062_1_71 ec48127_9062_1_577 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577

omit g in
@[reducible] noncomputable def ec48127_9062_1_641 :
    Nat :=
  ec48127_9062_1_28 ec48127_9062_1_633

omit g in
@[reducible] noncomputable def ec48127_9062_1_642 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec48127_9062_1_634

omit g in
@[reducible] noncomputable def ec48127_9062_1_647 :
    Nat :=
  Nat.add ec48127_9062_1_452 ec48127_9062_1_476

omit g in
@[reducible] noncomputable def ec48127_9062_1_651 :
    Nat :=
  ec48127_9062_1_28 ec48127_9062_1_647

omit g in
@[reducible] noncomputable def ec48127_9062_1_653 :
    Nat :=
  Nat.add ec48127_9062_1_470 ec48127_9062_1_505

omit g in
theorem ec48127_9062_1_654 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_93 d) :=
  fun (B : Real) ↦ ec48127_9062_1_159 (ec48127_9062_1_644 B)

omit g in
theorem ec48127_9062_1_655 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_9062_1_78) ec48127_9062_1_226 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_9062_1_78)) (Nat.mul n ec48127_9062_1_226) :=
  ec48127_9062_1_608 ec48127_9062_1_78 ec48127_9062_1_226

omit g in
theorem ec48127_9062_1_656 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B) ec48127_9062_1_93 (ec48127_9062_1_644 B) :=
  fun (B : Real) ↦ ec48127_9062_1_140 (ec48127_9062_1_644 B)

omit g in
theorem ec48127_9062_1_657 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B) d t :=
  fun (B : Real) ↦ ec48127_9062_1_153 (ec48127_9062_1_644 B)

omit g in
theorem ec48127_9062_1_659 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_93 d) :=
  fun (B : Real) ↦ ec48127_9062_1_142 (ec48127_9062_1_644 B)

omit g in
theorem ec48127_9062_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_93 d) :=
  ec48127_9062_1_159 ec48127_9062_1_648

omit g in
@[reducible] noncomputable def ec48127_9062_1_661 :
    Nat :=
  ec48127_9062_1_28 ec48127_9062_1_653

omit g in
theorem ec48127_9062_1_662 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648 ec48127_9062_1_93 ec48127_9062_1_648 :=
  ec48127_9062_1_140 ec48127_9062_1_648

omit g in
theorem ec48127_9062_1_664 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648 d t :=
  ec48127_9062_1_153 ec48127_9062_1_648

omit g in
theorem ec48127_9062_1_666 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_658 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_658 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_9062_1_658 B)

omit g in
theorem ec48127_9062_1_667 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_658 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_658 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_658 B)

omit g in
theorem ec48127_9062_1_668 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_93 d) :=
  ec48127_9062_1_142 ec48127_9062_1_648

omit g in
theorem ec48127_9062_1_669 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_663 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_9062_1_663

omit g in
theorem ec48127_9062_1_670 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_9062_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_9062_1_663

omit g in
@[reducible] noncomputable def ec48127_9062_1_693 :
    Nat :=
  Nat.add ec48127_9062_1_496 ec48127_9062_1_580

omit g in
theorem ec48127_9062_1_697 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) ec48127_9062_1_169 (ec48127_9062_1_681 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)

omit g in
theorem ec48127_9062_1_698 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_169 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)

omit g in
theorem ec48127_9062_1_699 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)

omit g in
theorem ec48127_9062_1_702 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_169 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)

omit g in
theorem ec48127_9062_1_703 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_700 K)

omit g in
theorem ec48127_9062_1_704 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_700 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_700 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_9062_1_700 K)

omit g in
theorem ec48127_9062_1_705 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_700 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_700 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_700 K)

omit g in
theorem ec48127_9062_1_706 :
    ∀ (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_700 K)

omit g in
theorem ec48127_9062_1_707 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_700 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_700 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_700 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_715 :
    Nat :=
  Nat.add ec48127_9062_1_651 ec48127_9062_1_442

omit g in
theorem ec48127_9062_1_723 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K) ec48127_9062_1_73 (ec48127_9062_1_343 K) :=
  fun (B K : Real) ↦ ec48127_9062_1_508 B K ec48127_9062_1_73 (ec48127_9062_1_4 B) (ec48127_9062_1_343 K) (ec48127_9062_1_509 B K)

omit g in
theorem ec48127_9062_1_732 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 ec48127_9062_1_58 ec48127_9062_1_355 :=
  ec48127_9062_1_524 ec48127_9062_1_58 ec48127_9062_1_41 ec48127_9062_1_355 ec48127_9062_1_527

omit g in
theorem ec48127_9062_1_760 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501 ec48127_9062_1_29 ec48127_9062_1_186 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501 ec48127_9062_1_29 ec48127_9062_1_359 ec48127_9062_1_186 ec48127_9062_1_547

omit g in
@[reducible] noncomputable def ec48127_9062_1_766 :
    Nat :=
  Nat.add ec48127_9062_1_661 ec48127_9062_1_641

omit g in
theorem ec48127_9062_1_772 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 ec48127_9062_1_100 ec48127_9062_1_450 :=
  ec48127_9062_1_592 ec48127_9062_1_100 ec48127_9062_1_37 ec48127_9062_1_450 ec48127_9062_1_594

omit g in
theorem ec48127_9062_1_774 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) ec48127_9062_1_44 (ec48127_9062_1_495 K) :=
  fun (K : Real) ↦ ec48127_9062_1_599 K ec48127_9062_1_44 (ec48127_9062_1_0 K) (ec48127_9062_1_495 K) (ec48127_9062_1_593 K)

omit g in
theorem ec48127_9062_1_776 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_430 B K) ec48127_9062_1_15 ec48127_9062_1_194 :=
  fun (B K : Real) ↦ ec48127_9062_1_508 B K ec48127_9062_1_15 (ec48127_9062_1_0 K) ec48127_9062_1_194 (ec48127_9062_1_723 B K)

omit g in
theorem ec48127_9062_1_777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 ec48127_9062_1_70 ec48127_9062_1_503 :=
  ec48127_9062_1_615 ec48127_9062_1_70 ec48127_9062_1_41 ec48127_9062_1_503 ec48127_9062_1_618

omit g in
theorem ec48127_9062_1_778 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 ec48127_9062_1_60 ec48127_9062_1_356 :=
  ec48127_9062_1_623 ec48127_9062_1_60 ec48127_9062_1_359 ec48127_9062_1_356 ec48127_9062_1_619

omit g in
theorem ec48127_9062_1_780 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 ec48127_9062_1_8 ec48127_9062_1_199 :=
  ec48127_9062_1_524 ec48127_9062_1_8 ec48127_9062_1_37 ec48127_9062_1_199 ec48127_9062_1_732

omit g in
theorem ec48127_9062_1_781 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577 ec48127_9062_1_6 ec48127_9062_1_213 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577 ec48127_9062_1_6 ec48127_9062_1_493 ec48127_9062_1_213 ec48127_9062_1_636

omit g in
@[reducible] noncomputable def ec48127_9062_1_796 :
    Nat :=
  Nat.add ec48127_9062_1_642 ec48127_9062_1_766

omit g in
theorem ec48127_9062_1_812 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B) ec48127_9062_1_73 ec48127_9062_1_586 :=
  fun (B : Real) ↦ ec48127_9062_1_657 B ec48127_9062_1_73 (ec48127_9062_1_4 B) ec48127_9062_1_586 (ec48127_9062_1_656 B)

omit g in
theorem ec48127_9062_1_813 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648 ec48127_9062_1_73 ec48127_9062_1_353 :=
  ec48127_9062_1_664 ec48127_9062_1_73 ec48127_9062_1_511 ec48127_9062_1_353 ec48127_9062_1_662

omit g in
theorem ec48127_9062_1_821 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 ec48127_9062_1_16 ec48127_9062_1_230 :=
  ec48127_9062_1_623 ec48127_9062_1_16 ec48127_9062_1_42 ec48127_9062_1_230 ec48127_9062_1_778

omit g in
theorem ec48127_9062_1_822 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 ec48127_9062_1_57 ec48127_9062_1_352 :=
  ec48127_9062_1_592 ec48127_9062_1_57 ec48127_9062_1_42 ec48127_9062_1_352 ec48127_9062_1_772

omit g in
theorem ec48127_9062_1_825 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) ec48127_9062_1_3 ec48127_9062_1_214 :=
  fun (K : Real) ↦ ec48127_9062_1_599 K ec48127_9062_1_3 (ec48127_9062_1_354 K) ec48127_9062_1_214 (ec48127_9062_1_774 K)

omit g in
theorem ec48127_9062_1_827 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 ec48127_9062_1_7 ec48127_9062_1_205 :=
  ec48127_9062_1_615 ec48127_9062_1_7 ec48127_9062_1_359 ec48127_9062_1_205 ec48127_9062_1_777

omit g in
theorem ec48127_9062_1_830 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) ec48127_9062_1_103 ec48127_9062_1_578 :=
  fun (K : Real) ↦ ec48127_9062_1_699 K ec48127_9062_1_103 (ec48127_9062_1_354 K) ec48127_9062_1_578 (ec48127_9062_1_697 K)

omit g in
theorem ec48127_9062_1_835 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 ec48127_9062_1_648 ec48127_9062_1_15 ec48127_9062_1_194 :=
  ec48127_9062_1_664 ec48127_9062_1_15 ec48127_9062_1_40 ec48127_9062_1_194 ec48127_9062_1_813

omit g in
theorem ec48127_9062_1_836 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)

omit g in
theorem ec48127_9062_1_837 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) d t :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)

omit g in
theorem ec48127_9062_1_838 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_369 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)

omit g in
theorem ec48127_9062_1_839 :
    ∀ (B K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000058982200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000058982200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000058982200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_369 d) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)

omit g in
theorem ec48127_9062_1_841 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_842 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add k l) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_845 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add k l) Bool.false :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_846 :
    ∀ (B K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_847 :
    ∀ (B K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add k l) Bool.true :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_848 :
    ∀ (B K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_849 :
    ∀ (B K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_840 B K J)

omit g in
theorem ec48127_9062_1_851 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 ec48127_9062_1_12 ec48127_9062_1_221 :=
  ec48127_9062_1_592 ec48127_9062_1_12 ec48127_9062_1_40 ec48127_9062_1_221 ec48127_9062_1_822

omit g in
theorem ec48127_9062_1_857 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_9062_1_93 (ec48127_9062_1_644 B) ec48127_9062_1_15 ec48127_9062_1_194 :=
  fun (B : Real) ↦ ec48127_9062_1_657 B ec48127_9062_1_15 ec48127_9062_1_511 ec48127_9062_1_194 (ec48127_9062_1_812 B)

omit g in
theorem ec48127_9062_1_858 :
    ∀ (B K J : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) ec48127_9062_1_78 ec48127_9062_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_840 B K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_9062_1_78) (Nat.mul n ec48127_9062_1_387) :=
  fun (B K J : Real) ↦ ec48127_9062_1_848 B K J ec48127_9062_1_78 ec48127_9062_1_387

omit g in
theorem ec48127_9062_1_862 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_9062_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_147 (nat_lit 1)) :=
  ec48127_9062_1_598 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec48127_9062_1_851

omit g in
theorem ec48127_9062_1_865 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) ec48127_9062_1_56 ec48127_9062_1_381 :=
  fun (K : Real) ↦ ec48127_9062_1_699 K ec48127_9062_1_56 ec48127_9062_1_359 ec48127_9062_1_381 (ec48127_9062_1_830 K)

omit g in
theorem ec48127_9062_1_880 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_882 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_9062_1_874 K J)

omit g in
theorem ec48127_9062_1_885 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) ec48127_9062_1_5 ec48127_9062_1_196 :=
  fun (K : Real) ↦ ec48127_9062_1_699 K ec48127_9062_1_5 ec48127_9062_1_131 ec48127_9062_1_196 (ec48127_9062_1_865 K)

omit g in
theorem ec48127_9062_1_894 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K)) ec48127_9062_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_169 (nat_lit 1)) :=
  fun (K : Real) ↦ ec48127_9062_1_702 K (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520)) (ec48127_9062_1_885 K)

omit g in
theorem ec48127_9062_1_898 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_360 (ec48127_9062_1_826 B K J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_360 (ec48127_9062_1_238 K J) (ec48127_9062_1_826 B K J) (ec48127_9062_1_836 B K J)

omit g in
theorem ec48127_9062_1_903 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_346 (ec48127_9062_1_816 B K J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_346 (ec48127_9062_1_0 K) (ec48127_9062_1_816 B K J) (ec48127_9062_1_898 B K J)

omit g in
theorem ec48127_9062_1_905 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_493 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec48127_9062_1_71 ec48127_9062_1_577 (Nat.add ec48127_9062_1_237 ec48127_9062_1_335) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_493 (nat_lit 0) (ec48127_9062_1_89 ec48127_9062_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48127_9062_1_632) (ec48127_9062_1_631 ec48127_9062_1_6 ec48127_9062_1_493 ec48127_9062_1_213 ec48127_9062_1_636) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_9062_1_632 ec48127_9062_1_237 ec48127_9062_1_335 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_9062_1_632 ec48127_9062_1_172 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_9062_1_632 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_78 (nat_lit 0) ec48127_9062_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48127_9062_1_632) (ec48127_9062_1_630 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_9062_1_781) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_9062_1_632 ec48127_9062_1_133 ec48127_9062_1_493 ec48127_9062_1_150 ec48127_9062_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_9062_1_632 ec48127_9062_1_78 ec48127_9062_1_108 (nat_lit 10000000000) (ec48127_9062_1_631 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_9062_1_781)) (ec48127_9062_1_630 ec48127_9062_1_6 ec48127_9062_1_493 ec48127_9062_1_213 ec48127_9062_1_636) ec48127_9062_1_672))

omit g in
theorem ec48127_9062_1_907 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_493 B ec48127_9062_1_905 (ec48127_9062_1_66 B K H g)

omit g in
theorem ec48127_9062_1_908 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B K (ec48127_9062_1_907 B K H g) (ec48127_9062_1_49 B K H g)

omit g in
theorem ec48127_9062_1_909 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_9062_1_68) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec48127_9062_1_234 K).1 (ec48127_9062_1_908 B K H g)

omit g in
theorem ec48127_9062_1_912 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_319 (ec48127_9062_1_789 B K J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_319 (ec48127_9062_1_39 K) (ec48127_9062_1_789 B K J) (ec48127_9062_1_903 B K J)

omit g in
theorem ec48127_9062_1_916 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_298 (ec48127_9062_1_779 B K J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_298 (ec48127_9062_1_354 K) (ec48127_9062_1_779 B K J) (ec48127_9062_1_912 B K J)

omit g in
theorem ec48127_9062_1_919 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)) K (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_369 ec48127_9062_1_248) :=
  fun (B K J : Real) ↦ ec48127_9062_1_838 B K J ec48127_9062_1_248 K (ec48127_9062_1_768 B K J) (ec48127_9062_1_916 B K J)

omit g in
theorem ec48127_9062_1_920 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_248 (ec48127_9062_1_768 B K J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_248 K (ec48127_9062_1_768 B K J) (ec48127_9062_1_916 B K J)

omit g in
theorem ec48127_9062_1_922 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_207 (ec48127_9062_1_725 B J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_207 (ec48127_9062_1_425 K J) (ec48127_9062_1_725 B J) (ec48127_9062_1_920 B K J)

omit g in
theorem ec48127_9062_1_923 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_157 (ec48127_9062_1_701 J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_157 B (ec48127_9062_1_701 J) (ec48127_9062_1_922 B K J)

omit g in
theorem ec48127_9062_1_924 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_90 (ec48127_9062_1_559 J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_90 ec48127_9062_1_493 (ec48127_9062_1_559 J) (ec48127_9062_1_923 B K J)

omit g in
theorem ec48127_9062_1_926 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_48 (ec48127_9062_1_345 J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_48 ec48127_9062_1_359 (ec48127_9062_1_345 J) (ec48127_9062_1_924 B K J)

omit g in
theorem ec48127_9062_1_927 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) ec48127_9062_1_19 ec48127_9062_1_201 :=
  fun (B K J : Real) ↦ ec48127_9062_1_837 B K J ec48127_9062_1_19 (ec48127_9062_1_34 J) ec48127_9062_1_201 (ec48127_9062_1_926 B K J)

omit g in
theorem ec48127_9062_1_929 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)) ec48127_9062_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_369 (nat_lit 1)) :=
  fun (B K J : Real) ↦ ec48127_9062_1_838 B K J (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32767000058982200)) (ec48127_9062_1_927 B K J)

omit g in
theorem ec48127_9062_1_933 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (ec48127_9062_1_189 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_9062_1_432 ec48127_9062_1_255) :=
  fun (K J : Real) ↦ ec48127_9062_1_875 K J ec48127_9062_1_255 (ec48127_9062_1_189 K J) (ec48127_9062_1_818 K J) (ec48127_9062_1_931 K J)

omit g in
theorem ec48127_9062_1_938 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_589 (Nat.add ec48127_9062_1_480 ec48127_9062_1_693) (Bool.or Bool.true Bool.true) :=
  ec48127_9062_1_603 ec48127_9062_1_480 ec48127_9062_1_693 Bool.true Bool.true (ec48127_9062_1_606 ec48127_9062_1_447 Bool.true (nat_lit 12799) (ec48127_9062_1_604 ec48127_9062_1_118 ec48127_9062_1_82 ec48127_9062_1_275 ec48127_9062_1_327 (ec48127_9062_1_655 (nat_lit 69) ec48127_9062_1_862) (ec48127_9062_1_610 ec48127_9062_1_42 ec48127_9062_1_292 (nat_lit 100) (ec48127_9062_1_590 ec48127_9062_1_57 ec48127_9062_1_42 ec48127_9062_1_352 ec48127_9062_1_772)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec48127_9062_1_110 ec48127_9062_1_570 (Nat.add ec48127_9062_1_418 ec48127_9062_1_421) ec48127_9062_1_118 ec48127_9062_1_82 (Nat.mul (nat_lit 69) ec48127_9062_1_138) (Nat.mul (nat_lit 100) ec48127_9062_1_184) (ec48127_9062_1_627 ec48127_9062_1_78 ec48127_9062_1_138 (nat_lit 69) (ec48127_9062_1_622 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec48127_9062_1_821)) (ec48127_9062_1_629 ec48127_9062_1_42 ec48127_9062_1_184 (nat_lit 100) (ec48127_9062_1_616 ec48127_9062_1_16 ec48127_9062_1_42 ec48127_9062_1_230 ec48127_9062_1_778)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_9062_1_611 ec48127_9062_1_418 ec48127_9062_1_421 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_9062_1_611 ec48127_9062_1_118 ec48127_9062_1_368 ec48127_9062_1_222 ec48127_9062_1_295 (ec48127_9062_1_629 ec48127_9062_1_78 ec48127_9062_1_158 (nat_lit 69) (ec48127_9062_1_616 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec48127_9062_1_821)) (ec48127_9062_1_627 ec48127_9062_1_359 ec48127_9062_1_253 (nat_lit 100) (ec48127_9062_1_622 ec48127_9062_1_60 ec48127_9062_1_359 ec48127_9062_1_356 ec48127_9062_1_619)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_9062_1_611 ec48127_9062_1_395 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_9062_1_611 ec48127_9062_1_359 ec48127_9062_1_42 ec48127_9062_1_260 ec48127_9062_1_191 (ec48127_9062_1_616 ec48127_9062_1_60 ec48127_9062_1_359 ec48127_9062_1_356 ec48127_9062_1_619) (ec48127_9062_1_622 ec48127_9062_1_16 ec48127_9062_1_42 ec48127_9062_1_230 ec48127_9062_1_778) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec48127_9062_1_603 ec48127_9062_1_496 ec48127_9062_1_580 Bool.true Bool.false (ec48127_9062_1_606 ec48127_9062_1_464 Bool.true (nat_lit 99) (ec48127_9062_1_604 ec48127_9062_1_120 ec48127_9062_1_76 ec48127_9062_1_257 ec48127_9062_1_337 (ec48127_9062_1_655 (nat_lit 20493) ec48127_9062_1_862) (ec48127_9062_1_610 ec48127_9062_1_37 ec48127_9062_1_322 (nat_lit 1280) (ec48127_9062_1_590 ec48127_9062_1_100 ec48127_9062_1_37 ec48127_9062_1_450 ec48127_9062_1_594)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec48127_9062_1_91 ec48127_9062_1_454 (Nat.add ec48127_9062_1_441 ec48127_9062_1_444) ec48127_9062_1_120 ec48127_9062_1_76 (Nat.mul (nat_lit 20493) ec48127_9062_1_155) (Nat.mul (nat_lit 1280) ec48127_9062_1_232) (ec48127_9062_1_529 ec48127_9062_1_78 ec48127_9062_1_155 (nat_lit 20493) (ec48127_9062_1_526 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec48127_9062_1_780)) (ec48127_9062_1_536 ec48127_9062_1_37 ec48127_9062_1_232 (nat_lit 1280) (ec48127_9062_1_523 ec48127_9062_1_8 ec48127_9062_1_37 ec48127_9062_1_199 ec48127_9062_1_732)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_9062_1_528 ec48127_9062_1_441 ec48127_9062_1_444 Bool.true Bool.false (ec48127_9062_1_533 ec48127_9062_1_403 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_9062_1_528 ec48127_9062_1_120 ec48127_9062_1_84 ec48127_9062_1_208 ec48127_9062_1_303 (ec48127_9062_1_536 ec48127_9062_1_78 ec48127_9062_1_143 (nat_lit 20493) (ec48127_9062_1_523 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec48127_9062_1_780)) (ec48127_9062_1_529 ec48127_9062_1_41 ec48127_9062_1_258 (nat_lit 12800) (ec48127_9062_1_526 ec48127_9062_1_58 ec48127_9062_1_41 ec48127_9062_1_355 ec48127_9062_1_527)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec48127_9062_1_109 ec48127_9062_1_568 (Nat.add ec48127_9062_1_423 ec48127_9062_1_461) ec48127_9062_1_120 ec48127_9062_1_84 (Nat.mul (nat_lit 20493) ec48127_9062_1_162) (Nat.mul (nat_lit 12800) ec48127_9062_1_256) (ec48127_9062_1_628 ec48127_9062_1_78 ec48127_9062_1_162 (nat_lit 20493) (ec48127_9062_1_620 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec48127_9062_1_827)) (ec48127_9062_1_626 ec48127_9062_1_41 ec48127_9062_1_256 (nat_lit 12800) (ec48127_9062_1_617 ec48127_9062_1_70 ec48127_9062_1_41 ec48127_9062_1_503 ec48127_9062_1_618)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_9062_1_613 ec48127_9062_1_423 ec48127_9062_1_461 Bool.true Bool.false (ec48127_9062_1_624 ec48127_9062_1_393 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_9062_1_613 ec48127_9062_1_118 ec48127_9062_1_368 ec48127_9062_1_219 ec48127_9062_1_270 (ec48127_9062_1_626 ec48127_9062_1_78 ec48127_9062_1_149 (nat_lit 69) (ec48127_9062_1_617 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec48127_9062_1_827)) (ec48127_9062_1_628 ec48127_9062_1_359 ec48127_9062_1_210 (nat_lit 100) (ec48127_9062_1_620 ec48127_9062_1_7 ec48127_9062_1_359 ec48127_9062_1_205 ec48127_9062_1_777)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec48127_9062_1_624 ec48127_9062_1_438 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_9062_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48127_9062_1_359) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_9062_1_41) ec48127_9062_1_279 ec48127_9062_1_307 (ec48127_9062_1_626 ec48127_9062_1_359 ec48127_9062_1_190 (nat_lit 594) (ec48127_9062_1_617 ec48127_9062_1_7 ec48127_9062_1_359 ec48127_9062_1_205 ec48127_9062_1_777)) (ec48127_9062_1_628 ec48127_9062_1_41 ec48127_9062_1_272 (nat_lit 256) (ec48127_9062_1_620 ec48127_9062_1_70 ec48127_9062_1_41 ec48127_9062_1_503 ec48127_9062_1_618)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec48127_9062_1_533 ec48127_9062_1_416 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_9062_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_9062_1_41) ec48127_9062_1_37 ec48127_9062_1_302 ec48127_9062_1_198 (ec48127_9062_1_536 ec48127_9062_1_41 ec48127_9062_1_250 (nat_lit 10) (ec48127_9062_1_523 ec48127_9062_1_58 ec48127_9062_1_41 ec48127_9062_1_355 ec48127_9062_1_527)) (ec48127_9062_1_526 ec48127_9062_1_8 ec48127_9062_1_37 ec48127_9062_1_199 ec48127_9062_1_732) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec48127_9062_1_606 ec48127_9062_1_572 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_9062_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_9062_1_85 ec48127_9062_1_37) ec48127_9062_1_40 ec48127_9062_1_486 ec48127_9062_1_278 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec48127_9062_1_589 ec48127_9062_1_85 ec48127_9062_1_37 ec48127_9062_1_313 ec48127_9062_1_317 (ec48127_9062_1_608 ec48127_9062_1_42 ec48127_9062_1_294 (nat_lit 10) (ec48127_9062_1_598 ec48127_9062_1_57 ec48127_9062_1_42 ec48127_9062_1_352 ec48127_9062_1_772)) (ec48127_9062_1_598 ec48127_9062_1_100 ec48127_9062_1_37 ec48127_9062_1_450 ec48127_9062_1_594)) (ec48127_9062_1_590 ec48127_9062_1_12 ec48127_9062_1_40 ec48127_9062_1_221 ec48127_9062_1_822) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit g in
theorem ec48127_9062_1_939 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) ec48127_9062_1_129 ec48127_9062_1_467 → @LT.lt.{0} Real Real.instLT ec48127_9062_1_368 ec48127_9062_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_531 ec48127_9062_1_467) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_879 K J ec48127_9062_1_368 ec48127_9062_1_129 ec48127_9062_1_531 ec48127_9062_1_467 (ec48127_9062_1_880 K J ec48127_9062_1_359 ec48127_9062_1_517 (nat_lit 100) (ec48127_9062_1_871 K J ec48127_9062_1_168 ec48127_9062_1_359 (ec48127_9062_1_782 K J) (ec48127_9062_1_934 K J)))

omit g in
theorem ec48127_9062_1_940 :
    ∀ (B K J : Real), @Eq.{1} Real ec48127_9062_1_493 ec48127_9062_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_406 ec48127_9062_1_453) Bool.false :=
  fun (B K J : Real) ↦ ec48127_9062_1_845 B K J ec48127_9062_1_133 ec48127_9062_1_493 ec48127_9062_1_406 ec48127_9062_1_453 (ec48127_9062_1_841 B K J ec48127_9062_1_78 ec48127_9062_1_398 (nat_lit 10000000000) (ec48127_9062_1_839 B K J (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32767000058982200)) (ec48127_9062_1_927 B K J))) (ec48127_9062_1_838 B K J ec48127_9062_1_90 ec48127_9062_1_493 (ec48127_9062_1_559 J) (ec48127_9062_1_923 B K J))

omit g in
theorem ec48127_9062_1_942 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (ec48127_9062_1_34 J) ec48127_9062_1_573 → @LE.le.{0} Real Real.instLE ec48127_9062_1_131 (ec48127_9062_1_34 J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_502 ec48127_9062_1_573) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_9062_1_874 K J) ec48127_9062_1_131 (ec48127_9062_1_34 J) ec48127_9062_1_502 ec48127_9062_1_573 (ec48127_9062_1_871 K J ec48127_9062_1_105 ec48127_9062_1_131 (ec48127_9062_1_771 K J) (ec48127_9062_1_935 K J))

omit g in
theorem ec48127_9062_1_943 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_406 ec48127_9062_1_453) Bool.false :=
  fun (B K J : Real) ↦ ec48127_9062_1_940 B K J ec48127_9062_1_672

omit g in
theorem ec48127_9062_1_947 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.mul (Nat.succ (nat_lit 819174)) ec48127_9062_1_633) Bool.false :=
  fun (B K J : Real) ↦ ec48127_9062_1_849 B K J ec48127_9062_1_633 Bool.false (nat_lit 819174) (ec48127_9062_1_943 B K J)

omit g in
theorem ec48127_9062_1_948 :
    ∀ (K J : Real), @Eq.{1} Real ec48127_9062_1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add (nat_lit 0) ec48127_9062_1_504) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_877 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_131 (nat_lit 0) ec48127_9062_1_504 (ec48127_9062_1_882 K J) (ec48127_9062_1_875 K J ec48127_9062_1_105 ec48127_9062_1_131 (ec48127_9062_1_771 K J) (ec48127_9062_1_935 K J))

omit g in
theorem ec48127_9062_1_949 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add (nat_lit 0) ec48127_9062_1_504) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_948 K J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit g in
theorem ec48127_9062_1_950 :
    ∀ (K J : Real), @Eq.{1} Real (ec48127_9062_1_53 K) (Real.exp K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_575 ec48127_9062_1_563) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_877 K J (Real.exp K) (ec48127_9062_1_53 K) ec48127_9062_1_575 ec48127_9062_1_563 (ec48127_9062_1_871 K J ec48127_9062_1_366 (Real.exp K) (ec48127_9062_1_855 K J) (ec48127_9062_1_921 K J)) (ec48127_9062_1_875 K J ec48127_9062_1_315 (ec48127_9062_1_53 K) (ec48127_9062_1_833 K J) (ec48127_9062_1_928 K J))

omit g in
theorem ec48127_9062_1_951 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_575 ec48127_9062_1_563) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_950 K J (ec48127_9062_1_36 K)

omit g in
theorem ec48127_9062_1_952 :
    ∀ (B K J : Real), @LT.lt.{0} Real Real.instLT ec48127_9062_1_368 ec48127_9062_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_456 ec48127_9062_1_410) Bool.true :=
  fun (B K J : Real) ↦ ec48127_9062_1_847 B K J ec48127_9062_1_368 ec48127_9062_1_129 ec48127_9062_1_456 ec48127_9062_1_410 (ec48127_9062_1_841 B K J ec48127_9062_1_359 ec48127_9062_1_437 (nat_lit 100) (ec48127_9062_1_839 B K J ec48127_9062_1_48 ec48127_9062_1_359 (ec48127_9062_1_345 J) (ec48127_9062_1_924 B K J))) (ec48127_9062_1_858 B K J (nat_lit 70) (ec48127_9062_1_929 B K J))

omit g in
theorem ec48127_9062_1_953 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_456 ec48127_9062_1_410) Bool.true :=
  fun (B K J : Real) ↦ ec48127_9062_1_952 B K J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec48127_9062_1_962 :
    @LT.lt.{0} Real Real.instLT ec48127_9062_1_134 ec48127_9062_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec48127_9062_1_147 ec48127_9062_1_543 (Nat.add ec48127_9062_1_480 ec48127_9062_1_693) ec48127_9062_1_134 ec48127_9062_1_77 (Nat.mul (nat_lit 5865) ec48127_9062_1_193) (Nat.mul (nat_lit 256) ec48127_9062_1_265) (ec48127_9062_1_610 ec48127_9062_1_78 ec48127_9062_1_193 (nat_lit 5865) (ec48127_9062_1_590 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec48127_9062_1_851)) (ec48127_9062_1_608 ec48127_9062_1_40 ec48127_9062_1_265 (nat_lit 256) (ec48127_9062_1_598 ec48127_9062_1_12 ec48127_9062_1_40 ec48127_9062_1_221 ec48127_9062_1_822)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec48127_9062_1_938

omit g in
theorem ec48127_9062_1_963 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.mul (Nat.succ (nat_lit 65535)) ec48127_9062_1_634) Bool.true :=
  fun (B K J : Real) ↦ ec48127_9062_1_849 B K J ec48127_9062_1_634 Bool.true (nat_lit 65535) (ec48127_9062_1_953 B K J)

omit g in
theorem ec48127_9062_1_964 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 417791999)) ec48127_9062_1_522) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_883 K J ec48127_9062_1_522 Bool.false (nat_lit 417791999) (ec48127_9062_1_949 K J)

omit g in
theorem ec48127_9062_1_966 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 417791999)) ec48127_9062_1_716) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_883 K J ec48127_9062_1_716 Bool.false (nat_lit 417791999) (ec48127_9062_1_951 K J)

omit g in
theorem ec48127_9062_1_968 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7891867750444299252918091980800) ec48127_9062_1_432 (ec48127_9062_1_870 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_9062_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_9062_1_432 (nat_lit 1)) :=
  fun (K J : Real) ↦ ec48127_9062_1_871 K J (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7891867750444299252918091980800)) (ec48127_9062_1_956 K J)

omit g in
theorem ec48127_9062_1_1013 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) ec48127_9062_1_766 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_642 ec48127_9062_1_766) (Bool.or Bool.true Bool.false) :=
  fun (B K J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_642 ec48127_9062_1_766 Bool.true Bool.false (ec48127_9062_1_963 B K J)

omit g in
theorem ec48127_9062_1_1014 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_676 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_538 ec48127_9062_1_676) (Bool.or Bool.false Bool.true) :=
  fun (K J : Real) ↦ ec48127_9062_1_878 K J ec48127_9062_1_538 ec48127_9062_1_676 Bool.false Bool.true (ec48127_9062_1_964 K J)

omit g in
theorem ec48127_9062_1_1016 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_9062_1_78)) (Nat.mul (nat_lit 18446744073709551616) ec48127_9062_1_459) :=
  fun (K J : Real) ↦ ec48127_9062_1_880 K J ec48127_9062_1_78 ec48127_9062_1_459 (nat_lit 18446744073709551616) (ec48127_9062_1_968 K J)

omit g in
theorem ec48127_9062_1_1017 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_9062_1_78) (Nat.mul (nat_lit 70) ec48127_9062_1_458) :=
  fun (K J : Real) ↦ ec48127_9062_1_888 K J (nat_lit 70) (ec48127_9062_1_967 K J)

omit g in
theorem ec48127_9062_1_1021 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_663 (Nat.add ec48127_9062_1_200 ec48127_9062_1_276) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_9062_1_663 ec48127_9062_1_134 ec48127_9062_1_77 ec48127_9062_1_200 ec48127_9062_1_276 (ec48127_9062_1_670 ec48127_9062_1_78 ec48127_9062_1_152 (nat_lit 5865) (ec48127_9062_1_668 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec48127_9062_1_835)) (ec48127_9062_1_669 ec48127_9062_1_40 ec48127_9062_1_206 (nat_lit 256) (ec48127_9062_1_660 ec48127_9062_1_15 ec48127_9062_1_40 ec48127_9062_1_194 ec48127_9062_1_813)) ec48127_9062_1_962

omit g in
theorem ec48127_9062_1_1023 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_663 ec48127_9062_1_426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_663 (Nat.add ec48127_9062_1_382 ec48127_9062_1_426) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_9062_1_663 ec48127_9062_1_382 ec48127_9062_1_426 Bool.true Bool.false ec48127_9062_1_1021

omit g in
theorem ec48127_9062_1_1025 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add (nat_lit 0) ec48127_9062_1_458) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_879 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_78 (nat_lit 0) ec48127_9062_1_458 (ec48127_9062_1_882 K J) (ec48127_9062_1_967 K J)

omit g in
theorem ec48127_9062_1_1026 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add (nat_lit 0) ec48127_9062_1_458) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_1025 K J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_9062_1_1027 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (ec48127_9062_1_328 K) ec48127_9062_1_584 → @LT.lt.{0} Real Real.instLT ec48127_9062_1_112 (ec48127_9062_1_328 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_478 ec48127_9062_1_584) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_879 K J ec48127_9062_1_112 (ec48127_9062_1_328 K) ec48127_9062_1_478 ec48127_9062_1_584 (ec48127_9062_1_1016 K J)

omit g in
theorem ec48127_9062_1_1032 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 1972966937611074813113794551039)) ec48127_9062_1_477) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_883 K J ec48127_9062_1_477 Bool.true (nat_lit 1972966937611074813113794551039) (ec48127_9062_1_1026 K J)

omit g in
theorem ec48127_9062_1_1033 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_9062_1_663 (Nat.add ec48127_9062_1_382 ec48127_9062_1_426) (Bool.or Bool.true Bool.false) :=
  ec48127_9062_1_1023 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_9062_1_663 ec48127_9062_1_394 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_9062_1_663 ec48127_9062_1_40 ec48127_9062_1_511 ec48127_9062_1_224 ec48127_9062_1_249 (ec48127_9062_1_668 ec48127_9062_1_15 ec48127_9062_1_40 ec48127_9062_1_194 ec48127_9062_1_813) (ec48127_9062_1_660 ec48127_9062_1_73 ec48127_9062_1_511 ec48127_9062_1_353 ec48127_9062_1_662) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec48127_9062_1_493 Bool.false (nat_lit 10000000000) (nat_lit 1) ec48127_9062_1_433)))

omit g in
theorem ec48127_9062_1_1037 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_759 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_494 ec48127_9062_1_759) (Bool.or Bool.true Bool.true) :=
  fun (K J : Real) ↦ ec48127_9062_1_878 K J ec48127_9062_1_494 ec48127_9062_1_759 Bool.true Bool.true (ec48127_9062_1_1032 K J)

omit g in
theorem ec48127_9062_1_1040 :
    @LT.lt.{0} Real Real.instLT ec48127_9062_1_134 ec48127_9062_1_525 :=
  ec48127_9062_1_170 ec48127_9062_1_648 ec48127_9062_1_585 ec48127_9062_1_134 ec48127_9062_1_525 ec48127_9062_1_197 ec48127_9062_1_288 (ec48127_9062_1_669 ec48127_9062_1_78 ec48127_9062_1_160 (nat_lit 5865) (ec48127_9062_1_660 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec48127_9062_1_835)) (ec48127_9062_1_670 ec48127_9062_1_511 ec48127_9062_1_277 (nat_lit 256) (ec48127_9062_1_668 ec48127_9062_1_73 ec48127_9062_1_511 ec48127_9062_1_353 ec48127_9062_1_662)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec48127_9062_1_1033

omit g in
theorem ec48127_9062_1_1042 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_658 B) (Nat.add ec48127_9062_1_200 ec48127_9062_1_276) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_658 B) ec48127_9062_1_134 ec48127_9062_1_525 ec48127_9062_1_200 ec48127_9062_1_276 (ec48127_9062_1_667 B ec48127_9062_1_78 ec48127_9062_1_152 (nat_lit 5865) (ec48127_9062_1_659 B (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_9062_1_857 B))) (ec48127_9062_1_666 B ec48127_9062_1_511 ec48127_9062_1_206 (nat_lit 256) (ec48127_9062_1_654 B ec48127_9062_1_15 ec48127_9062_1_511 ec48127_9062_1_194 (ec48127_9062_1_812 B))) ec48127_9062_1_1040

omit g in
theorem ec48127_9062_1_1043 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE ec48127_9062_1_131 (ec48127_9062_1_34 J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_502 ec48127_9062_1_573) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_942 K J (ec48127_9062_1_875 K J ec48127_9062_1_341 (ec48127_9062_1_34 J) (ec48127_9062_1_850 K J) (ec48127_9062_1_925 K J))

omit g in
theorem ec48127_9062_1_1044 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_502 ec48127_9062_1_573) Bool.false :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1043 K J (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48127_9062_1_78 J hJ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

omit g in
theorem ec48127_9062_1_1045 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_658 B) ec48127_9062_1_426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_658 B) (Nat.add ec48127_9062_1_382 ec48127_9062_1_426) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_658 B) ec48127_9062_1_382 ec48127_9062_1_426 Bool.true Bool.false (ec48127_9062_1_1042 B)

omit g in
theorem ec48127_9062_1_1046 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_651 ec48127_9062_1_442) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_651 ec48127_9062_1_442 Bool.false Bool.true (ec48127_9062_1_849 B K J ec48127_9062_1_647 Bool.false (nat_lit 819174) (ec48127_9062_1_842 B K J ec48127_9062_1_493 B ec48127_9062_1_452 ec48127_9062_1_476 (ec48127_9062_1_839 B K J ec48127_9062_1_90 ec48127_9062_1_493 (ec48127_9062_1_559 J) (ec48127_9062_1_923 B K J)) (ec48127_9062_1_838 B K J ec48127_9062_1_157 B (ec48127_9062_1_701 J) (ec48127_9062_1_922 B K J)) (ec48127_9062_1_66 B K H g))) (ec48127_9062_1_849 B K J ec48127_9062_1_412 Bool.true (nat_lit 8191749969198079) (ec48127_9062_1_847 B K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_78 (nat_lit 0) ec48127_9062_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_9062_1_840 B K J)) (ec48127_9062_1_929 B K J) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec48127_9062_1_1047 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 417791999)) ec48127_9062_1_688) Bool.false :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_883 K J ec48127_9062_1_688 Bool.false (nat_lit 417791999) (ec48127_9062_1_1044 K J hJ)

omit g in
theorem ec48127_9062_1_1048 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT ec48127_9062_1_112 (ec48127_9062_1_328 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_478 ec48127_9062_1_584) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_1027 K J (ec48127_9062_1_875 K J ec48127_9062_1_374 (ec48127_9062_1_328 K) (ec48127_9062_1_861 K J) (ec48127_9062_1_915 K J))

omit g in
theorem ec48127_9062_1_1049 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) ec48127_9062_1_796 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_715 ec48127_9062_1_796) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_715 ec48127_9062_1_796 Bool.true Bool.true (ec48127_9062_1_1046 B K H g J)

omit g in
theorem ec48127_9062_1_1050 :
    ∀ (K J : Real), @Eq.{1} Real (ec48127_9062_1_283 K J) (ec48127_9062_1_189 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_540 ec48127_9062_1_530) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_877 K J (ec48127_9062_1_189 K J) (ec48127_9062_1_283 K J) ec48127_9062_1_540 ec48127_9062_1_530 (ec48127_9062_1_871 K J ec48127_9062_1_255 (ec48127_9062_1_189 K J) (ec48127_9062_1_818 K J) (ec48127_9062_1_931 K J)) (ec48127_9062_1_875 K J ec48127_9062_1_216 (ec48127_9062_1_283 K J) (ec48127_9062_1_795 K J) (ec48127_9062_1_932 K J))

omit g in
theorem ec48127_9062_1_1051 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_540 ec48127_9062_1_530) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_1050 K J (ec48127_9062_1_242 K J).2

omit g in
theorem ec48127_9062_1_1052 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 6399)) ec48127_9062_1_685) Bool.false :=
  fun (K J : Real) ↦ ec48127_9062_1_883 K J ec48127_9062_1_685 Bool.false (nat_lit 6399) (ec48127_9062_1_1051 K J)

omit g in
theorem ec48127_9062_1_1053 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_720 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_691 ec48127_9062_1_720) (Bool.or Bool.false Bool.false) :=
  fun (K J : Real) ↦ ec48127_9062_1_878 K J ec48127_9062_1_691 ec48127_9062_1_720 Bool.false Bool.false (ec48127_9062_1_1052 K J)

omit g in
theorem ec48127_9062_1_1054 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_658 B) (Nat.add ec48127_9062_1_382 ec48127_9062_1_426) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_1045 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_658 B) ec48127_9062_1_394 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_9062_1_658 B) ec48127_9062_1_511 (ec48127_9062_1_4 B) ec48127_9062_1_224 ec48127_9062_1_249 (ec48127_9062_1_659 B ec48127_9062_1_15 ec48127_9062_1_511 ec48127_9062_1_194 (ec48127_9062_1_812 B)) (ec48127_9062_1_654 B ec48127_9062_1_73 (ec48127_9062_1_4 B) ec48127_9062_1_586 (ec48127_9062_1_656 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48127_9062_1_493 B (ec48127_9062_1_66 B K H g) ec48127_9062_1_905)))

omit g in
theorem ec48127_9062_1_1055 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_661 ec48127_9062_1_641) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_661 ec48127_9062_1_641 Bool.false Bool.false (ec48127_9062_1_849 B K J ec48127_9062_1_653 Bool.false (nat_lit 819174) (ec48127_9062_1_842 B K J B K ec48127_9062_1_470 ec48127_9062_1_505 (ec48127_9062_1_839 B K J ec48127_9062_1_157 B (ec48127_9062_1_701 J) (ec48127_9062_1_922 B K J)) (ec48127_9062_1_919 B K J) (ec48127_9062_1_49 B K H g))) (ec48127_9062_1_947 B K J)

omit g in
theorem ec48127_9062_1_1056 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_9062_1_134 (ec48127_9062_1_74 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_170 (ec48127_9062_1_644 B) ec48127_9062_1_585 ec48127_9062_1_134 (ec48127_9062_1_74 B) ec48127_9062_1_197 ec48127_9062_1_288 (ec48127_9062_1_666 B ec48127_9062_1_78 ec48127_9062_1_160 (nat_lit 5865) (ec48127_9062_1_654 B (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_9062_1_857 B))) (ec48127_9062_1_667 B (ec48127_9062_1_4 B) ec48127_9062_1_277 (nat_lit 256) (ec48127_9062_1_659 B ec48127_9062_1_73 (ec48127_9062_1_4 B) ec48127_9062_1_586 (ec48127_9062_1_656 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_9062_1_1054 B K H g)

omit g in
theorem ec48127_9062_1_1059 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_510 B K) (Nat.add ec48127_9062_1_200 ec48127_9062_1_290) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_510 B K) ec48127_9062_1_134 (ec48127_9062_1_74 B) ec48127_9062_1_200 ec48127_9062_1_290 (ec48127_9062_1_518 B K ec48127_9062_1_78 ec48127_9062_1_152 (nat_lit 5865) (ec48127_9062_1_512 B K (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_9062_1_776 B K))) (ec48127_9062_1_515 B K (ec48127_9062_1_4 B) ec48127_9062_1_249 (nat_lit 256) (ec48127_9062_1_507 B K ec48127_9062_1_73 (ec48127_9062_1_4 B) (ec48127_9062_1_343 K) (ec48127_9062_1_509 B K))) (ec48127_9062_1_1056 B K H g)

omit g in
theorem ec48127_9062_1_1060 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_510 B K) ec48127_9062_1_420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_510 B K) (Nat.add ec48127_9062_1_409 ec48127_9062_1_420) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_510 B K) ec48127_9062_1_409 ec48127_9062_1_420 Bool.true Bool.false (ec48127_9062_1_1059 B K H g)

omit g in
theorem ec48127_9062_1_1063 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_9062_1_874 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_189 K J) ec48127_9062_1_121) (Nat.add ec48127_9062_1_539 ec48127_9062_1_469) :=
  fun (K J : Real) ↦ ec48127_9062_1_876 K J (ec48127_9062_1_189 K J) ec48127_9062_1_121 ec48127_9062_1_539 ec48127_9062_1_469 (ec48127_9062_1_933 K J) (ec48127_9062_1_1018 K J)

omit g in
theorem ec48127_9062_1_1066 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_510 B K) (Nat.add ec48127_9062_1_409 ec48127_9062_1_420) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_1060 B K H g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_510 B K) ec48127_9062_1_385 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_9062_1_510 B K) (ec48127_9062_1_4 B) (ec48127_9062_1_0 K) ec48127_9062_1_277 ec48127_9062_1_206 (ec48127_9062_1_512 B K ec48127_9062_1_73 (ec48127_9062_1_4 B) (ec48127_9062_1_343 K) (ec48127_9062_1_509 B K)) (ec48127_9062_1_507 B K ec48127_9062_1_15 (ec48127_9062_1_0 K) ec48127_9062_1_194 (ec48127_9062_1_723 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false B K (ec48127_9062_1_49 B K H g) (ec48127_9062_1_907 B K H g))))

omit g in
theorem ec48127_9062_1_1067 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_756 ec48127_9062_1_694) (Bool.or Bool.false Bool.false) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_878 K J ec48127_9062_1_756 ec48127_9062_1_694 Bool.false Bool.false (ec48127_9062_1_883 K J ec48127_9062_1_746 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_9062_1_874 K J) (ec48127_9062_1_269 K J) (ec48127_9062_1_177 K J) ec48127_9062_1_601 ec48127_9062_1_621 (ec48127_9062_1_871 K J ec48127_9062_1_397 (ec48127_9062_1_269 K J) (ec48127_9062_1_864 K J) (ec48127_9062_1_904 K J)) (ec48127_9062_1_875 K J ec48127_9062_1_404 (ec48127_9062_1_177 K J) (ec48127_9062_1_867 K J) (ec48127_9062_1_873 K J)) (ec48127_9062_1_233 K J))) (ec48127_9062_1_1047 K J hJ)

omit g in
theorem ec48127_9062_1_1068 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_9062_1_134 (ec48127_9062_1_59 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_170 (ec48127_9062_1_430 B K) (Nat.add ec48127_9062_1_409 ec48127_9062_1_420) ec48127_9062_1_134 (ec48127_9062_1_59 K) ec48127_9062_1_197 (Nat.mul (nat_lit 256) ec48127_9062_1_224) (ec48127_9062_1_515 B K ec48127_9062_1_78 ec48127_9062_1_160 (nat_lit 5865) (ec48127_9062_1_507 B K (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_9062_1_776 B K))) (ec48127_9062_1_518 B K (ec48127_9062_1_0 K) ec48127_9062_1_224 (nat_lit 256) (ec48127_9062_1_512 B K ec48127_9062_1_15 (ec48127_9062_1_0 K) ec48127_9062_1_194 (ec48127_9062_1_723 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_9062_1_1066 B K H g)

omit g in
theorem ec48127_9062_1_1069 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT ec48127_9062_1_368 ec48127_9062_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_531 ec48127_9062_1_467) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_939 K J (ec48127_9062_1_1017 K J)

omit g in
theorem ec48127_9062_1_1070 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_531 ec48127_9062_1_467) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_1069 K J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec48127_9062_1_1072 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 127)) ec48127_9062_1_673) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_883 K J ec48127_9062_1_673 Bool.true (nat_lit 127) (ec48127_9062_1_1070 K J)

omit g in
theorem ec48127_9062_1_1073 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_597 K) (Nat.add ec48127_9062_1_212 ec48127_9062_1_300) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_597 K) ec48127_9062_1_134 (ec48127_9062_1_59 K) ec48127_9062_1_212 ec48127_9062_1_300 (ec48127_9062_1_609 K ec48127_9062_1_78 ec48127_9062_1_156 (nat_lit 5865) (ec48127_9062_1_596 K (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992)) (ec48127_9062_1_825 K))) (ec48127_9062_1_607 K (ec48127_9062_1_0 K) ec48127_9062_1_271 (nat_lit 256) (ec48127_9062_1_602 K ec48127_9062_1_44 (ec48127_9062_1_0 K) (ec48127_9062_1_495 K) (ec48127_9062_1_593 K))) (ec48127_9062_1_1068 B K H g)

omit g in
theorem ec48127_9062_1_1074 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_597 K) (Nat.mul (Nat.succ (nat_lit 1)) ec48127_9062_1_414) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_605 K ec48127_9062_1_414 Bool.true (nat_lit 1) (ec48127_9062_1_1073 B K H g)

omit g in
theorem ec48127_9062_1_1075 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_597 K) ec48127_9062_1_443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_597 K) (Nat.add ec48127_9062_1_440 ec48127_9062_1_443) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_597 K) ec48127_9062_1_440 ec48127_9062_1_443 Bool.true Bool.false (ec48127_9062_1_1074 B K H g)

omit g in
theorem ec48127_9062_1_1077 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_597 K) (Nat.add ec48127_9062_1_440 ec48127_9062_1_443) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_1075 B K H g (ec48127_9062_1_605 K ec48127_9062_1_407 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_9062_1_597 K) (ec48127_9062_1_52 K) (ec48127_9062_1_354 K) ec48127_9062_1_305 ec48127_9062_1_211 (ec48127_9062_1_609 K (ec48127_9062_1_0 K) ec48127_9062_1_254 (nat_lit 2) (ec48127_9062_1_596 K ec48127_9062_1_44 (ec48127_9062_1_0 K) (ec48127_9062_1_495 K) (ec48127_9062_1_593 K))) (ec48127_9062_1_602 K ec48127_9062_1_3 (ec48127_9062_1_354 K) ec48127_9062_1_214 (ec48127_9062_1_774 K)) (ec48127_9062_1_244 K)))

omit g in
theorem ec48127_9062_1_1078 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_9062_1_134 (ec48127_9062_1_367 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 49992) ec48127_9062_1_99 (ec48127_9062_1_558 K) (Nat.add ec48127_9062_1_440 ec48127_9062_1_443) ec48127_9062_1_134 (ec48127_9062_1_367 K) (Nat.mul (nat_lit 5865) ec48127_9062_1_167) (Nat.mul (nat_lit 128) ec48127_9062_1_202) (ec48127_9062_1_607 K ec48127_9062_1_78 ec48127_9062_1_167 (nat_lit 5865) (ec48127_9062_1_602 K (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992)) (ec48127_9062_1_825 K))) (ec48127_9062_1_609 K (ec48127_9062_1_354 K) ec48127_9062_1_202 (nat_lit 128) (ec48127_9062_1_596 K ec48127_9062_1_3 (ec48127_9062_1_354 K) ec48127_9062_1_214 (ec48127_9062_1_774 K))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec48127_9062_1_1077 B K H g)

omit g in
theorem ec48127_9062_1_1082 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.add ec48127_9062_1_266 ec48127_9062_1_342) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_707 K ec48127_9062_1_134 (ec48127_9062_1_367 K) ec48127_9062_1_266 ec48127_9062_1_342 (ec48127_9062_1_705 K ec48127_9062_1_78 ec48127_9062_1_209 (nat_lit 5865) (ec48127_9062_1_698 K (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520)) (ec48127_9062_1_885 K))) (ec48127_9062_1_704 K (ec48127_9062_1_354 K) ec48127_9062_1_318 (nat_lit 128) (ec48127_9062_1_702 K ec48127_9062_1_103 (ec48127_9062_1_354 K) ec48127_9062_1_578 (ec48127_9062_1_697 K))) (ec48127_9062_1_1078 B K H g)

omit g in
theorem ec48127_9062_1_1083 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.mul (Nat.succ (nat_lit 9)) ec48127_9062_1_474) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_703 K ec48127_9062_1_474 Bool.true (nat_lit 9) (ec48127_9062_1_1082 B K H g)

omit g in
theorem ec48127_9062_1_1084 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) ec48127_9062_1_312 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.add ec48127_9062_1_498 ec48127_9062_1_312) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_706 K ec48127_9062_1_498 ec48127_9062_1_312 Bool.true Bool.true (ec48127_9062_1_1083 B K H g)

omit g in
theorem ec48127_9062_1_1085 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.add ec48127_9062_1_498 ec48127_9062_1_312) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_1084 B K H g (ec48127_9062_1_703 K ec48127_9062_1_252 Bool.true (nat_lit 1305) (ec48127_9062_1_707 K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_78 (nat_lit 0) ec48127_9062_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_9062_1_700 K)) (ec48127_9062_1_894 K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec48127_9062_1_1087 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_9062_1_264 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_189 K J) ec48127_9062_1_121) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_561 ec48127_9062_1_675) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_879 K J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_9062_1_264 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_189 K J) ec48127_9062_1_121) ec48127_9062_1_561 ec48127_9062_1_675 (ec48127_9062_1_880 K J (ec48127_9062_1_264 K J) ec48127_9062_1_551 (nat_lit 65536) (ec48127_9062_1_871 K J ec48127_9062_1_301 (ec48127_9062_1_264 K J) (ec48127_9062_1_828 K J) (ec48127_9062_1_930 K J))) (ec48127_9062_1_1063 K J)

omit g in
theorem ec48127_9062_1_1088 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_561 ec48127_9062_1_675) Bool.true :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1087 K J ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_9062_1_189 K J)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_189 K J) (ec48127_9062_1_361 K J hJ)))

omit g in
theorem ec48127_9062_1_1089 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 6374)) ec48127_9062_1_762) Bool.true :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_883 K J ec48127_9062_1_762 Bool.true (nat_lit 6374) (ec48127_9062_1_1088 K J hJ)

omit g in
theorem ec48127_9062_1_1090 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_691 ec48127_9062_1_720) (Bool.or Bool.false Bool.false) :=
  fun (K J : Real) ↦ ec48127_9062_1_1053 K J (ec48127_9062_1_966 K J)

omit g in
theorem ec48127_9062_1_1091 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_788 ec48127_9062_1_809) (Bool.or Bool.false Bool.false) :=
  fun (K J : Real) ↦ ec48127_9062_1_878 K J ec48127_9062_1_788 ec48127_9062_1_809 Bool.false Bool.false (ec48127_9062_1_1090 K J)

omit g in
theorem ec48127_9062_1_1092 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_642 ec48127_9062_1_766) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_1013 B K J (ec48127_9062_1_1055 B K H g J)

omit g in
theorem ec48127_9062_1_1093 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_700 K) (Nat.add ec48127_9062_1_583 ec48127_9062_1_581) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_9062_1_706 K ec48127_9062_1_583 ec48127_9062_1_581 Bool.true Bool.true (ec48127_9062_1_706 K ec48127_9062_1_334 ec48127_9062_1_483 Bool.false Bool.true (ec48127_9062_1_703 K ec48127_9062_1_306 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_9062_1_700 K) ec48127_9062_1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_247 (nat_lit 0) (ec48127_9062_1_698 K ec48127_9062_1_5 ec48127_9062_1_131 ec48127_9062_1_196 (ec48127_9062_1_865 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_9062_1_700 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec48127_9062_1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec48127_9062_1_703 K ec48127_9062_1_455 Bool.true (nat_lit 8191) (ec48127_9062_1_707 K ec48127_9062_1_375 ec48127_9062_1_122 ec48127_9062_1_314 ec48127_9062_1_263 (ec48127_9062_1_705 K ec48127_9062_1_359 ec48127_9062_1_285 (nat_lit 10) (ec48127_9062_1_698 K ec48127_9062_1_56 ec48127_9062_1_359 ec48127_9062_1_381 (ec48127_9062_1_830 K))) (ec48127_9062_1_704 K ec48127_9062_1_78 ec48127_9062_1_195 (nat_lit 7) (ec48127_9062_1_894 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec48127_9062_1_61 ec48127_9062_1_501 (Nat.add ec48127_9062_1_192 ec48127_9062_1_161) ec48127_9062_1_375 ec48127_9062_1_122 (Nat.mul (nat_lit 10) ec48127_9062_1_171) (Nat.mul (nat_lit 7) ec48127_9062_1_94) (ec48127_9062_1_554 ec48127_9062_1_359 ec48127_9062_1_171 (nat_lit 10) (ec48127_9062_1_548 ec48127_9062_1_29 ec48127_9062_1_359 ec48127_9062_1_186 ec48127_9062_1_547)) (ec48127_9062_1_550 ec48127_9062_1_78 ec48127_9062_1_94 (nat_lit 7) (ec48127_9062_1_545 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_9062_1_760)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_9062_1_544 ec48127_9062_1_368 ec48127_9062_1_129 ec48127_9062_1_192 ec48127_9062_1_161 (ec48127_9062_1_550 ec48127_9062_1_359 ec48127_9062_1_145 (nat_lit 100) (ec48127_9062_1_545 ec48127_9062_1_29 ec48127_9062_1_359 ec48127_9062_1_186 ec48127_9062_1_547)) (ec48127_9062_1_554 ec48127_9062_1_78 ec48127_9062_1_95 (nat_lit 70) (ec48127_9062_1_548 (nat_lit 1) ec48127_9062_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_9062_1_760)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec48127_9062_1_1085 B K H g)

omit g in
theorem ec48127_9062_1_1095 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_9062_1_462 (ec48127_9062_1_354 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 572520) ec48127_9062_1_169 (ec48127_9062_1_681 K) (Nat.add ec48127_9062_1_583 ec48127_9062_1_581) ec48127_9062_1_462 (ec48127_9062_1_354 K) (Nat.add ec48127_9062_1_268 ec48127_9062_1_323) (ec48127_9062_1_178 ec48127_9062_1_103) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_9062_1_700 K) ec48127_9062_1_131 ec48127_9062_1_370 ec48127_9062_1_268 ec48127_9062_1_323 (ec48127_9062_1_702 K ec48127_9062_1_5 ec48127_9062_1_131 ec48127_9062_1_196 (ec48127_9062_1_865 K)) (ec48127_9062_1_704 K ec48127_9062_1_359 ec48127_9062_1_286 (nat_lit 64) (ec48127_9062_1_702 K ec48127_9062_1_56 ec48127_9062_1_359 ec48127_9062_1_381 (ec48127_9062_1_830 K)))) (ec48127_9062_1_698 K ec48127_9062_1_103 (ec48127_9062_1_354 K) ec48127_9062_1_578 (ec48127_9062_1_697 K)) (nat_lit 1279) (@Eq.refl.{1} Bool Bool.true) (ec48127_9062_1_1093 B K H g)

omit g in
theorem ec48127_9062_1_1096 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_9062_1_328 K) ec48127_9062_1_112 → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_9062_1_328 K) ec48127_9062_1_112) (ec48127_9062_1_354 K) ec48127_9062_1_462 (ec48127_9062_1_62 (nat_lit 64) (ec48127_9062_1_328 K) ec48127_9062_1_78 (ec48127_9062_1_909 B K H g)) (ec48127_9062_1_1095 B K H g)

omit g in
theorem ec48127_9062_1_1097 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_9062_1_112 (ec48127_9062_1_328 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48127_9062_1_328 K) ec48127_9062_1_112 (ec48127_9062_1_1096 B K H g)

omit g in
theorem ec48127_9062_1_1098 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_538 ec48127_9062_1_676) (Bool.or Bool.false Bool.true) :=
  fun (K J : Real) ↦ ec48127_9062_1_1014 K J (ec48127_9062_1_1072 K J)

omit g in
theorem ec48127_9062_1_1103 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_715 ec48127_9062_1_796) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_1049 B K H g J (ec48127_9062_1_1092 B K H g J)

omit g in
theorem ec48127_9062_1_1105 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_494 ec48127_9062_1_759) (Bool.or Bool.true Bool.true) :=
  fun (K J : Real) ↦ ec48127_9062_1_1037 K J (ec48127_9062_1_1098 K J)

omit g in
theorem ec48127_9062_1_1106 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_769 ec48127_9062_1_764) (Bool.or Bool.false Bool.true) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1065 K J hJ (ec48127_9062_1_1089 K J hJ)

omit g in
theorem ec48127_9062_1_1108 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_863 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_775 ec48127_9062_1_863) (Bool.or Bool.true Bool.false) :=
  fun (K J : Real) ↦ ec48127_9062_1_878 K J ec48127_9062_1_775 ec48127_9062_1_863 Bool.true Bool.false (ec48127_9062_1_1105 K J)

omit g in
theorem ec48127_9062_1_1109 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_478 ec48127_9062_1_584) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_1048 K J (ec48127_9062_1_1097 B K H g)

omit g in
theorem ec48127_9062_1_1110 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 106954751999)) ec48127_9062_1_689) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_883 K J ec48127_9062_1_689 Bool.true (nat_lit 106954751999) (ec48127_9062_1_1109 B K H g J)

omit g in
theorem ec48127_9062_1_1111 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_748 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_695 ec48127_9062_1_748) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_878 K J ec48127_9062_1_695 ec48127_9062_1_748 Bool.true Bool.true (ec48127_9062_1_1110 B K H g J)

omit g in
theorem ec48127_9062_1_1112 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_788 ec48127_9062_1_809) (Bool.or Bool.false Bool.false) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1091 K J (ec48127_9062_1_1067 K J hJ)

omit g in
theorem ec48127_9062_1_1114 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_775 ec48127_9062_1_863) (Bool.or Bool.true Bool.false) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1108 K J (ec48127_9062_1_1112 K J hJ)

omit g in
theorem ec48127_9062_1_1115 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_897 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_889 ec48127_9062_1_897) (Bool.or Bool.true Bool.true) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_878 K J ec48127_9062_1_889 ec48127_9062_1_897 Bool.true Bool.true (ec48127_9062_1_1114 K J hJ)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

lemma scale_S : g.scale.S = g.C ^ 4 := rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


