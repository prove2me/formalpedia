-- Prove2me | Definitions.hex_5b.hex_31.Def_OAIQ844VE187
-- name    : OAIQ844VE187
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:08:23.222674+00:00
-- url     : https://prove2.me/theorems/5b31b5d8-37f6-5e42-8318-af2506e53d0f
-- title:
--   Definitions bundle OAIQ844VE187 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 656 declarations of OpenAI's Lean: 655 definitions and 1 theorem. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1046`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1059`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1062`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1077`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1080`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1093`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1094`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1269`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1270`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1271`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1274`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1285`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1306`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1318`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1334`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1337`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1340`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1346`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1368`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1376` and 615 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE167`, `OAIQ844VE169` and `OAIQ844VE172` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE204`, `OAIQ844VE205`, `OAIQ844VE206` and `OAIQ844VE208`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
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
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_85.hex_2a.Def_OAIQ844VE167
import Definitions.hex_54.hex_47.Def_OAIQ844VE169
import Definitions.hex_46.hex_e2.Def_OAIQ844VE172

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv hasMean_logv light_choice logv_intCast)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec1702_3440_1_58

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) ec1702_3440_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec1702_3440_1_78

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1259078144) ec1702_3440_1_127

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) ec1702_3440_1_86

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) ec1702_3440_1_124

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec1702_3440_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) ec1702_3440_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec1702_3440_1_153

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) ec1702_3440_1_5

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) ec1702_3440_1_9

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) ec1702_3440_1_29

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_59

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_72

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec1702_3440_1_149

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) ec1702_3440_1_243

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_260

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec1702_3440_1_189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec1702_3440_1_244

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) ec1702_3440_1_254

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) ec1702_3440_1_232

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1259078144) ec1702_3440_1_222

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) ec1702_3440_1_237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec1702_3440_1_206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) ec1702_3440_1_199

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) ec1702_3440_1_253

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) ec1702_3440_1_258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_202

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec1702_3440_1_242

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec1702_3440_1_283

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_369

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) ec1702_3440_1_359

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_346

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) ec1702_3440_1_365

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec1702_3440_1_399

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) ec1702_3440_1_387

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) ec1702_3440_1_352

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_378

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) ec1702_3440_1_334

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_389

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_325

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) ec1702_3440_1_373

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) ec1702_3440_1_381

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_632 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_335

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_504

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_593

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_742 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_577

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_743 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_583

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_747 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_531

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_633

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_757 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_506

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_781 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_796 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_501

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_604

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_915 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_757

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_919 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_823

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_934 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_752

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_703

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_747

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_969 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_796

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_972 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_742

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_975 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_991 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_677

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_696

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1015 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_743

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1046 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_934

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_919

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1059 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_975

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_994

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_1015

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1080 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_969

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1093 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_972

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1094 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_991

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_943

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_949

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1094

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1058

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_1130

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1062

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1080

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1046

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1093

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1059

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_1174

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1161

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1167

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1200

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1203

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1181

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1162

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1269

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_1261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1270

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1283

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1271

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1274

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1346

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1334

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1308

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1434 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_341 (ec1702_3440_1_1187 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1368

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1390

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1409

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1386

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1442

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec1702_3440_1_120) :=
  ec1702_3440_1_210 ec1702_3440_1_1342 ec1702_3440_1_548

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1812 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec1702_3440_1_120) :=
  ec1702_3440_1_210 ec1702_3440_1_182 ec1702_3440_1_1493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1830 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_328 (ec1702_3440_1_502 I A C) (ec1702_3440_1_1256 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1833 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_88 I A))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1835 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_878 I A C (ec1702_3440_1_1415 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1836 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec1702_3440_1_89) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) ec1702_3440_1_89 (ec1702_3440_1_1296 n) ec1702_3440_1_811

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1837 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_882 I A C (ec1702_3440_1_1427 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1846 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_74) :=
  ec1702_3440_1_196 ec1702_3440_1_1342 ec1702_3440_1_795

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1847 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1698 I A C ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1849 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90) :=
  ec1702_3440_1_190 ec1702_3440_1_1332 ec1702_3440_1_720

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1851 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1822 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1856 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1672 I A C ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1858 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec1702_3440_1_157) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) ec1702_3440_1_157 ec1702_3440_1_1342 ec1702_3440_1_807

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1860 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_57) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_57 (ec1702_3440_1_1315 n) ec1702_3440_1_766

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1867 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_61) :=
  ec1702_3440_1_215 ec1702_3440_1_1342 ec1702_3440_1_732

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1870 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_12 ec1702_3440_1_1342 ec1702_3440_1_750

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1871 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1799 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1872 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_129) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_129 ec1702_3440_1_1332 ec1702_3440_1_797

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1877 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_98) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_98 ec1702_3440_1_1332 ec1702_3440_1_834

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1879 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_102 ec1702_3440_1_1342 ec1702_3440_1_740

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1880 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1883 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_90) :=
  ec1702_3440_1_787 ec1702_3440_1_1499

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1886 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (n : Real) ↦ ec1702_3440_1_323 (ec1702_3440_1_1037 n) (ec1702_3440_1_1190 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1887 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_529 ec1702_3440_1_1588

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1895 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_207) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_207 n (ec1702_3440_1_1651 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1897 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_270) :=
  fun (n : Real) ↦ ec1702_3440_1_324 n (ec1702_3440_1_1653 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1899 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec1702_3440_1_206) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec1702_3440_1_206 ec1702_3440_1_466 (ec1702_3440_1_1392 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1902 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_529 ec1702_3440_1_1622

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1910 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec1702_3440_1_270) :=
  fun (n : Real) ↦ ec1702_3440_1_324 (ec1702_3440_1_1037 n) (ec1702_3440_1_1208 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1911 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_201) :=
  fun (n : Real) ↦ ec1702_3440_1_315 (ec1702_3440_1_1037 n) (ec1702_3440_1_1182 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1913 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1880 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1915 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (n : Real) ↦ ec1702_3440_1_105 (ec1702_3440_1_1771 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1916 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec1702_3440_1_151) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) ec1702_3440_1_151 (ec1702_3440_1_1373 n) ec1702_3440_1_850

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1926 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1116 (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1937 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_1713 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1949 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec1702_3440_1_1880 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1950 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_1880 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1953 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1672 I A C ec1702_3440_1_466

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1957 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) ec1702_3440_1_51) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) ec1702_3440_1_51 (ec1702_3440_1_1412 I A C) ec1702_3440_1_695

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1958 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_1146 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_1164 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1964 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_906 (ec1702_3440_1_1526 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1967 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) ec1702_3440_1_52) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) ec1702_3440_1_52 (ec1702_3440_1_1420 I A C) ec1702_3440_1_726

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1979 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1038 I A C (ec1702_3440_1_1527 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2002 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1510 I A C (ec1702_3440_1_1037 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2003 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1165 I A C n) ec1702_3440_1_1381

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2010 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_341 ec1702_3440_1_1779

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2012 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_376 ec1702_3440_1_1794

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2019 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) ec1702_3440_1_17) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) ec1702_3440_1_17 (ec1702_3440_1_1495 I A C) ec1702_3440_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2022 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec1702_3440_1_135) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) ec1702_3440_1_135 (ec1702_3440_1_1494 I A C) ec1702_3440_1_724

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2024 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) ec1702_3440_1_141) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) ec1702_3440_1_141 (ec1702_3440_1_1495 I A C) ec1702_3440_1_686

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2027 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_376 ec1702_3440_1_1812

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2030 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec1702_3440_1_1964 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2043 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2052 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_346) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_346 ec1702_3440_1_182 (ec1702_3440_1_1638 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2074 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2082 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) (nat_lit 1) (ec1702_3440_1_1953 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2083 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_332) :=
  ec1702_3440_1_524 ec1702_3440_1_182 ec1702_3440_1_1699

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2085 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_599 (ec1702_3440_1_1830 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2089 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec1702_3440_1_332) :=
  ec1702_3440_1_524 ec1702_3440_1_167 ec1702_3440_1_1658

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2099 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.weightedDegreeCost I ec_h0 n (ec1702_3440_1_1722 n) (ec1702_3440_1_172 I A C) (ec1702_3440_1_184 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2117 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1041 I A C (ec1702_3440_1_1688 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2120 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) ec1702_3440_1_37) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) ec1702_3440_1_37 (ec1702_3440_1_1593 I A C) ec1702_3440_1_728

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2121 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_451 n (ec1702_3440_1_1856 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2123 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) ec1702_3440_1_253) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889804) ec1702_3440_1_253 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1663 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2129 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_1358 I A ec_h0 ec_h1 C u) (ec1702_3440_1_1164 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2132 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec1702_3440_1_189) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) ec1702_3440_1_189 (ec1702_3440_1_1287 n) (ec1702_3440_1_1260 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2133 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real → Prop :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec1702_3440_1_398 (@ec1702_3440_1_185 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec1702_3440_1_974)) (ec1702_3440_1_1205 I A C n) H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2134 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec1702_3440_1_224) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) ec1702_3440_1_224 (ec1702_3440_1_60 n) (ec1702_3440_1_1836 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259) :=
  fun (n : Real) ↦ ec1702_3440_1_328 (ec1702_3440_1_60 n) ec1702_3440_1_1849

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2152 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1103 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1206 (Real.log (ec1702_3440_1_115 (ec1702_3440_1_445 I A C u i))) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2169 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2170 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_557 (ec1702_3440_1_1910 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2174 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1206 (ec1702_3440_1_1604 I A ec_h0 C u) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2178 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1709 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2181 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_557 (ec1702_3440_1_1897 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2188 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_586 (ec1702_3440_1_1911 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2191 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2200 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259) :=
  fun (n : Real) ↦ ec1702_3440_1_1585 (ec1702_3440_1_1277 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2204 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_529 (ec1702_3440_1_1886 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2210 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_265) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_265 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1772 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2211 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_970 (ec1702_3440_1_1400 I A C ec1702_3440_1_874)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2213 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_323 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_1355 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2215 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_970 (ec1702_3440_1_1400 I A C ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259) :=
  ec1702_3440_1_328 ec1702_3440_1_165 ec1702_3440_1_1883

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_229) :=
  ec1702_3440_1_351 ec1702_3440_1_1342 ec1702_3440_1_1299

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2222 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1698 I A C (ec1702_3440_1_1184 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2223 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_970 (ec1702_3440_1_1153 (ec1702_3440_1_362 I A C) ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2224 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_1491 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec1702_3440_1_229) :=
  ec1702_3440_1_351 ec1702_3440_1_182 ec1702_3440_1_1846

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec1702_3440_1_259) :=
  ec1702_3440_1_1585 ec1702_3440_1_1294

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2234 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_828 (ec1702_3440_1_1358 I A ec_h0 ec_h1 C u) (ec1702_3440_1_1146 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2261 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec1702_3440_1_242) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) ec1702_3440_1_242 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1483 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2272 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_1227 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2276 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1564 I A C (ec1702_3440_1_1373 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2277 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_323 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1380 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2280 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_213) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_213 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_1870

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2282 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_201) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_315 (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1388 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2283 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2293 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_201) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_315 ec1702_3440_1_466 (ec1702_3440_1_1837 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2309 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_825 (ec1702_3440_1_1722 n) (ec1702_3440_1_362 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2313 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1352 I A C (ec1702_3440_1_1604 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2318 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1141 (ec1702_3440_1_1835 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2319 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec1702_3440_1_20) ec1702_3440_1_299 H :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @LT.lt.trans_le.{0} Real ec1702_3440_1_20 ec1702_3440_1_299 ec1702_3440_1_306 H (@zero_lt_one.{0} Real Real.instZero Real.instOne Real.partialOrder Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec1702_3440_1_279 ec1702_3440_1_685)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.one I ec_h0 A ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2322 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec1702_3440_1_283) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec1702_3440_1_283 (ec1702_3440_1_1296 n) (ec1702_3440_1_1453 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2323 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2283 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) ec1702_3440_1_243) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) ec1702_3440_1_243 ec1702_3440_1_1342 ec1702_3440_1_1413

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) ec1702_3440_1_258) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10476) ec1702_3440_1_258 ec1702_3440_1_1342 ec1702_3440_1_1425

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) ec1702_3440_1_232) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10732) ec1702_3440_1_232 ec1702_3440_1_1342 ec1702_3440_1_1421

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) ec1702_3440_1_237) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17460) ec1702_3440_1_237 ec1702_3440_1_1342 ec1702_3440_1_1430

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) ec1702_3440_1_199) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) ec1702_3440_1_199 ec1702_3440_1_1342 ec1702_3440_1_1422

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2332 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_1345 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2335 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2354 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec1702_3440_1_1276 (ec1702_3440_1_1477 (ec1702_3440_1_362 I A C) H) n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2362 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1593 I A C) ec1702_3440_1_1364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2369 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2335 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2370 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1510 I A C (ec1702_3440_1_1527 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2378 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_2335 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_705 ec1702_3440_1_2089

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2381 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_705 ec1702_3440_1_2083

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2414 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1770 I ec_h0 (ec1702_3440_1_1329 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2419 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1259078144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1259078144) ec1702_3440_1_222) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1259078144) ec1702_3440_1_222 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1686 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2420 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec1702_3440_1_383 (ec1702_3440_1_2134 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2438 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_970 (ec1702_3440_1_1153 (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2443 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412932) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412932) ec1702_3440_1_85) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412932) ec1702_3440_1_85 (ec1702_3440_1_1964 I A C) ec1702_3440_1_844

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2445 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_970 (ec1702_3440_1_1153 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2450 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_599 (ec1702_3440_1_2200 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2452 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_599 (ec1702_3440_1_2143 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2465 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_599 ec1702_3440_1_2220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2475 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1719 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_1437 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_613 ec1702_3440_1_2225

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2500 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_529 (ec1702_3440_1_2213 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_613 ec1702_3440_1_2221

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec1702_3440_1_599 ec1702_3440_1_2228

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2520 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_75) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_239 (ec1702_3440_1_2002 I A C n) ec1702_3440_1_852

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2524 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2223 I A C ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2530 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) ec1702_3440_1_246) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) ec1702_3440_1_246 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2024 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2534 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec1702_3440_1_217) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) ec1702_3440_1_217 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2022 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2535 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) ec1702_3440_1_231) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) ec1702_3440_1_231 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2019 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2537 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2215 I A C ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2539 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_200 (ec1702_3440_1_1227 I ec_h0) (ec1702_3440_1_1790 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2542 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_134 (ec1702_3440_1_2414 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2543 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_529 (ec1702_3440_1_2277 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2547 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_586 (ec1702_3440_1_2282 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2576 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_826 (ec1702_3440_1_2178 I A ec_h0 ec_h1 ec_h2 C u) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2586 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_529 (ec1702_3440_1_2318 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2587 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) ec1702_3440_1_254) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46724) ec1702_3440_1_254 (ec1702_3440_1_1593 I A C) ec1702_3440_1_1418

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2588 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_261) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_261 ec1702_3440_1_1332 (ec1702_3440_1_1712 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2594 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_586 (ec1702_3440_1_2293 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2596 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1937 I A C n (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2597 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2223 I A C ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2598 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2211 I A C ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2604 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2215 I A C ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2605 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1295104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1295104) ec1702_3440_1_399) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1295104) ec1702_3440_1_399 (ec1702_3440_1_60 n) (ec1702_3440_1_2261 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_335) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_335 ec1702_3440_1_1342 ec1702_3440_1_1702

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_389) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_389 ec1702_3440_1_1342 ec1702_3440_1_1687

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2618 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1876 I ec_h0 (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2620 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec1702_3440_1_244) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) ec1702_3440_1_244 (ec1702_3440_1_1296 n) (ec1702_3440_1_1775 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2630 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1876 I ec_h0 (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_397) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_397 ec1702_3440_1_1342 ec1702_3440_1_1666

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2636 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_582 (ec1702_3440_1_2313 I A ec_h0 C u) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2637 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec1702_3440_1_400 (ec1702_3440_1_2322 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2641 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1370 I A C (ec1702_3440_1_1770 I ec_h0 (ec1702_3440_1_184 I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2642 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1041 I A C (ec1702_3440_1_2174 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2646 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1352 I A C (ec1702_3440_1_582 (ec1702_3440_1_1604 I A ec_h0 C u) H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2647 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2596 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2649 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_863 (ec1702_3440_1_2309 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2650 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (n : Real) ↦ ec1702_3440_1_200 (ec1702_3440_1_2137 n) ec1702_3440_1_800

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2651 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_2596 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2653 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1251 (ec1702_3440_1_903 (ec1702_3440_1_427 I A ec_h0 ec_h1 ec_h2 C u)) (ec1702_3440_1_1348 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2654 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Prop :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @Eq.{1} Real (ec1702_3440_1_2604 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2657 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Prop :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @Eq.{1} Real (ec1702_3440_1_2597 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2659 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Prop :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @Eq.{1} Real (ec1702_3440_1_2598 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2663 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1163 (ec1702_3440_1_2129 I A ec_h0 ec_h1 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2670 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ Real.log (ec1702_3440_1_2653 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2672 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1913 I A ec_h0 C) ec1702_3440_1_1360

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2673 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2630 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2676 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2618 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2681 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2649 I A C n n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2689 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_200 (ec1702_3440_1_2190 I ec_h0 n) (ec1702_3440_1_812 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2693 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1259078144) ec1702_3440_1_363 (ec1702_3440_1_2419 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2697 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_358 (ec1702_3440_1_2475 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2702 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_267) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_267 ec1702_3440_1_1342 ec1702_3440_1_1872

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2703 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_208) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_208 ec1702_3440_1_1342 ec1702_3440_1_1877

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2708 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_1771 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2724 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_970 (ec1702_3440_1_1153 (ec1702_3440_1_1433 I A C) ec1702_3440_1_874)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2732 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec1702_3440_1_248) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) ec1702_3440_1_248 (ec1702_3440_1_1287 n) (ec1702_3440_1_1916 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2733 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_358 (ec1702_3440_1_2576 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2734 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2708 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2737 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2445 I A ec_h0 ec_h1 ec_h2 C u ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2738 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_323 (ec1702_3440_1_2562 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2748 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 175376) ec1702_3440_1_393 (ec1702_3440_1_2535 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2763 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2771 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2773 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec1702_3440_1_2708 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2783 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2438 I A ec_h0 ec_h1 ec_h2 C u ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2784 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_87) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_87 (ec1702_3440_1_2335 I A C n) ec1702_3440_1_804

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2788 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1251 (ec1702_3440_1_903 (ec1702_3440_1_1025 I A ec_h0 ec_h1 C u)) (ec1702_3440_1_1348 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2791 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2445 I A ec_h0 ec_h1 ec_h2 C u ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2812 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec1702_3440_1_343 (ec1702_3440_1_2620 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2813 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Prop :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @Eq.{1} Real (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2814 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Prop :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @Eq.{1} Real (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2819 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_191) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_191 (ec1702_3440_1_1495 I A C) ec1702_3440_1_1879

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2821 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1163 (ec1702_3440_1_826 (ec1702_3440_1_1070 I A ec_h0 ec_h1 ec_h2 C u) H) (ec1702_3440_1_826 (ec1702_3440_1_1074 I A ec_h0 ec_h1 ec_h2 C u) H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2823 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1719 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_1926 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2847 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1295104) ec1702_3440_1_550 (ec1702_3440_1_2605 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2849 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_2008 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2853 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_970 (ec1702_3440_1_1153 (ec1702_3440_1_1688 I A ec_h0 C H u) ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2854 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_2708 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2863 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_1141 (ec1702_3440_1_2539 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2876 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) ec1702_3440_1_223) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) ec1702_3440_1_223 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_1967 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2882 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2604 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2889 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2849 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2891 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1698 I A C (ec1702_3440_1_2067 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2892 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_2067 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2898 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_369) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_369 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1895 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2899 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_531) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_531 ec1702_3440_1_1342 (ec1702_3440_1_2052 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2901 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2724 I A C ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2907 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_358 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_44 I A)) (ec1702_3440_1_1926 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2910 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2915 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_268) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_268 n (ec1702_3440_1_2784 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2917 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_1688 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2925 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2724 I A C ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2932 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_235) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_408 (ec1702_3440_1_1037 n) (ec1702_3440_1_2520 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2933 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2369 I A C n) ec1702_3440_1_1381

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2934 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_325) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_325 ec1702_3440_1_165 ec1702_3440_1_2703

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2935 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_2153 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2936 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1370 I A C (ec1702_3440_1_2414 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2939 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_354) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_354 ec1702_3440_1_165 ec1702_3440_1_2702

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2940 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) ec1702_3440_1_192) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) ec1702_3440_1_192 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2120 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2946 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Prop :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @Eq.{1} Real (ec1702_3440_1_2925 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2954 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_604) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_604 (ec1702_3440_1_440 I ec_h0) ec1702_3440_1_2631

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2961 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_134 (ec1702_3440_1_2936 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2965 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17460) ec1702_3440_1_365) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17460) ec1702_3440_1_365 (ec1702_3440_1_1296 n) ec1702_3440_1_2328

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2968 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889804) ec1702_3440_1_381) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889804) ec1702_3440_1_381 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_2123 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2970 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2917 I A ec_h0 C n H u ec1702_3440_1_299

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2971 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2977 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_529 (ec1702_3440_1_2863 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2986 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2537 I A C) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2996 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2961 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3001 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1506 I A C (ec1702_3440_1_2542 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3008 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2356 n (ec1702_3440_1_1688 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3011 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) ec1702_3440_1_387) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10476) ec1702_3440_1_387 (ec1702_3440_1_1373 n) ec1702_3440_1_2326

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3012 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2853 I A ec_h0 C H u ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3016 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (n : Real) ↦ ec1702_3440_1_200 (ec1702_3440_1_2008 n) (ec1702_3440_1_1915 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3019 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2882 I A C ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3020 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2597 I A C) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3021 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2598 I A C) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3022 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_317) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_317 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_2280 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3023 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1320 I A C) (ec1702_3440_1_2676 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3024 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Prop :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @Eq.{1} Real (ec1702_3440_1_3012 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3025 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2647 I A C n) ec1702_3440_1_1381

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3028 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_451 n (ec1702_3440_1_2935 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3031 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1163 (Real.log (ec1702_3440_1_2788 I A ec_h0 ec_h1 C u))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3036 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) ec1702_3440_1_359) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10732) ec1702_3440_1_359 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2327

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3038 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42628) ec1702_3440_1_388 (ec1702_3440_1_2940 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3039 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1506 I A C (ec1702_3440_1_2618 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3052 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_380) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_380 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2819 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3063 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3039 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3065 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1953 I A C) (ec1702_3440_1_2272 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3072 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_275) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_275 (ec1702_3440_1_2137 n) (ec1702_3440_1_1860 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3075 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_2562 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3076 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46724) ec1702_3440_1_352) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46724) ec1702_3440_1_352 ec1702_3440_1_1342 (ec1702_3440_1_2587 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3077 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412932) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412932) ec1702_3440_1_250) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412932) ec1702_3440_1_250 (ec1702_3440_1_1526 I A C) (ec1702_3440_1_2443 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3086 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3075 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3091 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_3075 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3093 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_336) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_336 (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_2210 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3094 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_337) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_337 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2915 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3095 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_747) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_747 ec1702_3440_1_167 (ec1702_3440_1_2899 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3100 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17460) ec1702_3440_1_544 (ec1702_3440_1_2965 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_501) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_501 ec1702_3440_1_167 ec1702_3440_1_2939

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3109 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889804) ec1702_3440_1_615 (ec1702_3440_1_2968 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3111 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2649 I A C n (ec1702_3440_1_1688 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3112 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2783 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3118 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_596) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_596 ec1702_3440_1_167 ec1702_3440_1_2934

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3122 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_506) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_506 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2898 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3126 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_2961 I A ec_h0 C) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3138 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3143 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3047 n (ec1702_3440_1_362 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3171 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_109) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec1702_3440_1_109 (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2082 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3175 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_633) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_633 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2610

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3177 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_593) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_593 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2615

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3179 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3192 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412932) ec1702_3440_1_344 (ec1702_3440_1_3077 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3193 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_105 (ec1702_3440_1_3126 I A ec_h0 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3199 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2901 I A C) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3202 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2029 n (ec1702_3440_1_2537 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3217 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46724) ec1702_3440_1_564 (ec1702_3440_1_3076 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3226 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2029 n (ec1702_3440_1_2604 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3228 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_2925 I A C) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3234 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (n : Real) ↦ ec1702_3440_1_323 (ec1702_3440_1_1771 n) (ec1702_3440_1_2650 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3242 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_105 (ec1702_3440_1_3196 I ec_h0 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3248 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_514) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_514 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3022 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3263 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2996 I A ec_h0 C) ec1702_3440_1_1401

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3278 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3012 I A ec_h0 C H u) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3281 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2697 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2117 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_696) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_696 ec1702_3440_1_182 ec1702_3440_1_3120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_796) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_796 ec1702_3440_1_182 ec1702_3440_1_3106

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3286 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1460 (ec1702_3440_1_3019 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3300 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_529 (ec1702_3440_1_3234 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3304 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3047 n (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3306 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3047 n (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3334 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_3226 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3335 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_353) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_595 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_2932 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3338 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1163 (ec1702_3440_1_2178 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2313 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3342 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3086 I A ec_h0 C n) ec1702_3440_1_1381

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3346 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1163 (ec1702_3440_1_2234 I A ec_h0 ec_h1 ec_h2 C u) (ec1702_3440_1_2313 I A ec_h0 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3352 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2554 n (ec1702_3440_1_2524 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3353 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2557 n (ec1702_3440_1_2524 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3358 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_823) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_823 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_2954 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3362 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2554 n (ec1702_3440_1_2597 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3364 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2557 n (ec1702_3440_1_2597 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3369 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3258 I ec_h0 n (ec1702_3440_1_362 I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3399 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1956 n (ec1702_3440_1_3008 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3415 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2438 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2801 H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3416 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2544 H (ec1702_3440_1_2737 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3417 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1672 I A C (ec1702_3440_1_3127 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3419 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Prop :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (_a : Real) ↦ ec1702_3440_1_398 _a (ec1702_3440_1_3346 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3424 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_759 (ec1702_3440_1_3335 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3434 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_632) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_632 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3094 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3436 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_826 (ec1702_3440_1_3338 I A ec_h0 ec_h1 ec_h2 C u) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3437 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3334 I A C n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3439 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2438 I A ec_h0 ec_h1 ec_h2 C u (ec1702_3440_1_2824 H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3441 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2544 H (ec1702_3440_1_2791 I A ec_h0 ec_h1 ec_h2 C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3448 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_949) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_949 ec1702_3440_1_1332 (ec1702_3440_1_3095 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3452 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_2738 I ec_h0 n (ec1702_3440_1_2689 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3457 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_757) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_757 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3122 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3462 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3258 I ec_h0 n (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3464 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2853 I A ec_h0 C H u (ec1702_3440_1_2524 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3466 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3258 I ec_h0 n (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3478 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_703) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_703 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3177 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3479 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_3362 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3482 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_3364 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3483 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2853 I A ec_h0 C H u (ec1702_3440_1_2597 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3493 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_3281 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_1205 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3507 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_674) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_674 (ec1702_3440_1_1278 I ec_h0) (ec1702_3440_1_3248 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3509 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_752) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_752 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3175 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3512 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3415 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3515 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_529 (ec1702_3440_1_3452 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3520 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2734 I A C n (ec1702_3440_1_2849 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3522 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_372 (ec1702_3440_1_3399 I A ec_h0 C n H u) (ec1702_3440_1_362 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3528 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1163 (ec1702_3440_1_2576 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_826 (ec1702_3440_1_2313 I A ec_h0 C u) H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3530 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3439 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3531 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3441 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3542 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3258 I ec_h0 n (ec1702_3440_1_1856 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3543 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2557 n (ec1702_3440_1_3012 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3545 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3143 I A C n) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3547 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_200 (ec1702_3440_1_1771 n) (ec1702_3440_1_3242 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3550 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3479 I A C n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3552 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3482 I A C n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3555 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_3522 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3558 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3483 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3570 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_994) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_994 (ec1702_3440_1_1373 n) ec1702_3440_1_3284

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3572 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_504) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_504 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3052 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3575 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3531 I A ec_h0 ec_h1 ec_h2 C H u ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3577 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3530 I A ec_h0 ec_h1 ec_h2 C H u ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3581 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3586 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_919) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_919 (ec1702_3440_1_1320 I A C) (ec1702_3440_1_3358 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3587 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3464 I A ec_h0 C H u) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3591 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3543 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3593 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2734 I A C n (ec1702_3440_1_3075 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3599 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_241) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec1702_3440_1_241 (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_3171 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3602 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3558 I A ec_h0 C H u ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3605 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2029 n (ec1702_3440_1_3353 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3611 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_340) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_340 (ec1702_3440_1_2644 I ec_h0 n) (ec1702_3440_1_3072 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3612 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3620 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_934) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_934 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3509 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3622 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2029 n (ec1702_3440_1_3364 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3624 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3612 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3633 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_105 (ec1702_3440_1_3612 I A C n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3635 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_130 (ec1702_3440_1_3612 I A C n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3644 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_969) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_969 (ec1702_3440_1_2048 n) ec1702_3440_1_3285

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3645 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3591 I A ec_h0 C n H u ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3660 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_1130) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_1130 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3448 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3667 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (n : Real) ↦ ec1702_3440_1_323 (ec1702_3440_1_2959 n) (ec1702_3440_1_3016 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3672 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_3622 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3674 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_577) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_577 ec1702_3440_1_165 (ec1702_3440_1_3611 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3675 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2882 I A C (ec1702_3440_1_3228 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3677 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 182435421196911966792187904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 182435421196911966792187904) ec1702_3440_1_71) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 182435421196911966792187904) ec1702_3440_1_71 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_682

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3681 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_75) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_239 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_852

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3699 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec1702_3440_1_529 (ec1702_3440_1_3667 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3710 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1062) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_1062 (ec1702_3440_1_1296 n) (ec1702_3440_1_3570 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3715 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_677) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_677 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3572 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3716 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3555 I A ec_h0 C n H u (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3717 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3672 I A C n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3723 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2557 n (ec1702_3440_1_3464 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3724 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3545 I A C n) (ec1702_3440_1_1926 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3732 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_2557 n (ec1702_3440_1_3483 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3739 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3369 I A ec_h0 C n (ec1702_3440_1_1316 I A ec_h0 C ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3756 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3334 I A C n (ec1702_3440_1_3019 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3763 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_1964 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3764 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1046) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_1046 (ec1702_3440_1_1373 n) (ec1702_3440_1_3620 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3768 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_378) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec1702_3440_1_378 (ec1702_3440_1_1880 I A ec_h0 C) (ec1702_3440_1_3599 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3771 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_3493 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_2681 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3772 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3732 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3774 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_975) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_975 (ec1702_3440_1_2323 I A ec_h0 C) (ec1702_3440_1_3507 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3779 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_1926 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3781 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_1174) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_1174 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_3660 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3782 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1181) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_1181 (ec1702_3440_1_60 n) (ec1702_3440_1_3710 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3786 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1080) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1080 (ec1702_3440_1_1373 n) (ec1702_3440_1_3644 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3787 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3779 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3788 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_2738 I ec_h0 n (ec1702_3440_1_3547 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3791 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_273 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3635 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3796 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_3353 I A C n) (ec1702_3440_1_2986 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3798 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_1205 I A C n) (ec1702_3440_1_3724 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3804 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3772 I A ec_h0 C n H u ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3805 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3482 I A C n (ec1702_3440_1_3019 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3810 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1708 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3716 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3811 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_529 (ec1702_3440_1_3788 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3823 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_3555 I A ec_h0 C n H u (ec1702_3440_1_1316 I A ec_h0 C ec1702_3440_1_299)) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3825 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 182435421196911966792187904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 182435421196911966792187904) ec1702_3440_1_264) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 182435421196911966792187904) ec1702_3440_1_264 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3677 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3828 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3830 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_991) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_991 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3715 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3838 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1200) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1200 (ec1702_3440_1_60 n) (ec1702_3440_1_3786 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3839 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3558 I A ec_h0 C H u (ec1702_3440_1_3019 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3842 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3846 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 182435421196911966792187904) ec1702_3440_1_330 (ec1702_3440_1_3825 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3849 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3842 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3857 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec1702_3440_1_3849 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3861 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_742) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_742 (ec1702_3440_1_2226 n) (ec1702_3440_1_3674 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3862 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_943) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_943 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3478 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3867 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) ec1702_3440_1_1261) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) ec1702_3440_1_1261 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3781 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3868 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_583) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec1702_3440_1_583 (ec1702_3440_1_1429 I A C) (ec1702_3440_1_3768 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3869 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3531 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3199 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3870 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1203) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_1203 (ec1702_3440_1_1287 n) (ec1702_3440_1_3764 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3872 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1059) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1059 (ec1702_3440_1_1313 I ec_h0) (ec1702_3440_1_3774 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3882 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1283) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_1283 (ec1702_3440_1_1287 n) (ec1702_3440_1_3782 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3894 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3901 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3904 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1058) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1058 (ec1702_3440_1_3063 I A ec_h0 C) (ec1702_3440_1_3586 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3916 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1274) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_1274 (ec1702_3440_1_60 n) (ec1702_3440_1_3870 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3919 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3591 I A ec_h0 C n H u (ec1702_3440_1_3278 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3922 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2767 n (ec1702_3440_1_3756 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3924 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1094) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_1094 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3830 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3928 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1271) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1271 (ec1702_3440_1_1287 n) (ec1702_3440_1_3838 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3929 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_972) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_972 ec1702_3440_1_1342 (ec1702_3440_1_3861 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3932 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3935 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) ec1702_3440_1_320) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) ec1702_3440_1_320 (ec1702_3440_1_3787 I A C n) (ec1702_3440_1_2588 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3938 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1110) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1110 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3862 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3940 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3942 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Prop :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_3940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3944 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3945 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_200 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3633 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3946 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec1702_3440_1_3944 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3949 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_329 (ec1702_3440_1_3940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3950 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1219) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1219 (ec1702_3440_1_1491 I A C) (ec1702_3440_1_3872 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3951 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3479 I A C n (ec1702_3440_1_3587 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3953 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3482 I A C n (ec1702_3440_1_3602 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3955 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3512 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3575 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3956 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_956 (ec1702_3440_1_3940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3957 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1460 (ec1702_3440_1_3922 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3959 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1093) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1093 ec1702_3440_1_182 (ec1702_3440_1_3929 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3960 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) ec1702_3440_1_334) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) ec1702_3440_1_334 (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_2324

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3961 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_3956 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3962 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_235) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_408 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3681 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3963 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213696) ec1702_3440_1_84) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213696) ec1702_3440_1_84 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_862

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3964 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3531 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3587 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3965 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1161) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_1161 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3924 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3966 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec1702_3440_1_3961 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3970 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1334) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_1334 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3882 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3973 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1340) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1340 (ec1702_3440_1_292 n) (ec1702_3440_1_3928 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3976 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3983 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3984 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3990 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1162) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1162 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3904 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3993 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3482 I A C n (ec1702_3440_1_3675 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3995 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_101) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_273 (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_765

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3996 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213704) ec1702_3440_1_53) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213704) ec1702_3440_1_53 (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_680

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4000 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_630) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_630 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3093 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4002 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_61) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_215 (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_732

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4004 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_743) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec1702_3440_1_743 (ec1702_3440_1_2630 I A ec_h0 C) (ec1702_3440_1_3868 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4006 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_412 (ec1702_3440_1_3798 I A C n) (ec1702_3440_1_3111 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4008 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3672 I A C n (ec1702_3440_1_3552 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4009 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1210) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1210 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3959 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4015 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_278) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_367 (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1867

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4020 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_214) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_323 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3945 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4022 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1376) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_1376 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3970 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4024 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3334 I A C n (ec1702_3440_1_3805 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4026 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1269) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1269 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3950 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4028 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec1702_3440_1_96) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_200 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_3193 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4029 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1285) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1285 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3990 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4031 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec1702_3440_1_195) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) ec1702_3440_1_195 (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_1858

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4032 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1265) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_1265 ec1702_3440_1_1332 (ec1702_3440_1_3965 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4037 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_529 (ec1702_3440_1_4020 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4044 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1346) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_1346 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_3916 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4045 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) ec1702_3440_1_373) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) ec1702_3440_1_373 (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_2331

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4046 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_278) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_367 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_4002 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4047 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) ec1702_3440_1_353) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_595 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3962 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4050 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3010 n (ec1702_3440_1_3919 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4052 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_1015) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec1702_3440_1_1015 (ec1702_3440_1_1412 I A C) (ec1702_3440_1_4004 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4057 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4063 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4076 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_759 (ec1702_3440_1_4047 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4079 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) ec1702_3440_1_754) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) ec1702_3440_1_754 (ec1702_3440_1_1799 I A C n) (ec1702_3440_1_4000 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4082 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3772 I A ec_h0 C n H u (ec1702_3440_1_3602 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4083 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1167) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1167 (ec1702_3440_1_2673 I A ec_h0 C) (ec1702_3440_1_3938 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4085 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205424) ec1702_3440_1_1306) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205424) ec1702_3440_1_1306 (ec1702_3440_1_60 n) (ec1702_3440_1_4029 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4086 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3482 I A C n (ec1702_3440_1_3839 I A ec_h0 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4087 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1390) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1390 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_3973 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4089 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1337) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_1337 (ec1702_3440_1_60 n) (ec1702_3440_1_4032 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4095 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1258) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1258 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4009 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4097 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1368) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_1368 ec1702_3440_1_167 (ec1702_3440_1_4044 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4104 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) ec1702_3440_1_1438) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) ec1702_3440_1_1438 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_4022 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4107 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1308) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1308 ec1702_3440_1_1332 (ec1702_3440_1_4026 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4113 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1270) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1270 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4083 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4114 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1409) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_1409 ec1702_3440_1_165 (ec1702_3440_1_4089 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4117 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1012 (ec1702_3440_1_2823 I A ec_h0 ec_h1 ec_h2 C H u) (ec1702_3440_1_4006 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4122 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1386) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1386 (ec1702_3440_1_60 n) (ec1702_3440_1_4107 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4128 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec1702_3440_1_1446) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec1702_3440_1_1446 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4087 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4129 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_910 (ec1702_3440_1_3723 I A ec_h0 C n H u) (ec1702_3440_1_3796 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4130 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) ec1702_3440_1_1321) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) ec1702_3440_1_1321 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_4095 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4132 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55902212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55902212) ec1702_3440_1_1318) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55902212) ec1702_3440_1_1318 (ec1702_3440_1_60 n) (ec1702_3440_1_4113 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4137 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) ec1702_3440_1_1442) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) ec1702_3440_1_1442 ec1702_3440_1_1332 (ec1702_3440_1_4097 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4139 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3772 I A ec_h0 C n H u (ec1702_3440_1_3805 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4140 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3334 I A C n (ec1702_3440_1_3993 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4141 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec1702_3440_1_201) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_315 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3791 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4142 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13584) ec1702_3440_1_1484) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13584) ec1702_3440_1_1484 ec1702_3440_1_167 (ec1702_3440_1_4114 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4143 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3531 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3951 I A ec_h0 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4146 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec1702_3440_1_1077) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec1702_3440_1_1077 (ec1702_3440_1_2618 I A ec_h0 C) (ec1702_3440_1_4052 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4149 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) ec1702_3440_1_781) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) ec1702_3440_1_781 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3434 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4151 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_586 (ec1702_3440_1_4141 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4153 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_3512 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_3964 I A ec_h0 ec_h1 ec_h2 C H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4154 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec1702_3440_1_1012 (ec1702_3440_1_3810 I A ec_h0 ec_h1 ec_h2 C n H u) (ec1702_3440_1_3771 I A ec_h0 ec_h1 ec_h2 C n H u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4155 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) ec1702_3440_1_915) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) ec1702_3440_1_915 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3457 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4156 :
    (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58429456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58429456) ec1702_3440_1_1486) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58429456) ec1702_3440_1_1486 ec1702_3440_1_165 (ec1702_3440_1_4122 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4159 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3479 I A C n (ec1702_3440_1_3993 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4162 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

omit g in
@[reducible] noncomputable def ec48127_5092_1_446 :
    Nat :=
  ec48127_5092_1_9 ec48127_5092_1_432

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end


