-- Prove2me | Definitions.hex_98.hex_ff.Def_OAIQ844VE419
-- name    : OAIQ844VE419
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:54:58.834482+00:00
-- url     : https://prove2.me/theorems/98fff432-9b5c-59df-9f15-0c0e5da1a395
-- title:
--   Definitions bundle OAIQ844VE419 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 205 declarations of OpenAI's Lean: 104 definitions and 101 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_268`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_274`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_277`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_297`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_302`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_307`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_321`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_324`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_326`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_336`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_338`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_342`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_348`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_363`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_368`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_369`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_370`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_371`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_374`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_382`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_383`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_387`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_392`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_393`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_394`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_396`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_397`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_398` and 64 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE408`, `OAIQ844VE410`, `OAIQ844VE411` and `OAIQ844VE412` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE424` and `OAIQ844VE426`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_99.hex_9f.Def_OAIQ844VE408
import Definitions.hex_e2.hex_61.Def_OAIQ844VE410
import Definitions.hex_b8.hex_16.Def_OAIQ844VE411
import Definitions.hex_e7.hex_99.Def_OAIQ844VE412

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec85815_2805_1_268 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_42

@[reducible] noncomputable def ec85815_2805_1_274 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_42

@[reducible] noncomputable def ec85815_2805_1_277 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_2805_1_274

@[reducible] noncomputable def ec85815_2805_1_292 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_82

@[reducible] noncomputable def ec85815_2805_1_296 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_96

@[reducible] noncomputable def ec85815_2805_1_297 :
    Nat :=
  Nat.mul (nat_lit 230) ec85815_2805_1_292

@[reducible] noncomputable def ec85815_2805_1_302 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_99

@[reducible] noncomputable def ec85815_2805_1_307 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_101

@[reducible] noncomputable def ec85815_2805_1_310 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_106

@[reducible] noncomputable def ec85815_2805_1_319 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_127

@[reducible] noncomputable def ec85815_2805_1_321 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_135

@[reducible] noncomputable def ec85815_2805_1_324 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_2805_1_321

@[reducible] noncomputable def ec85815_2805_1_326 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_150

@[reducible] noncomputable def ec85815_2805_1_334 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_164

@[reducible] noncomputable def ec85815_2805_1_336 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_174

@[reducible] noncomputable def ec85815_2805_1_338 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_2805_1_334

@[reducible] noncomputable def ec85815_2805_1_342 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_178

@[reducible] noncomputable def ec85815_2805_1_343 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_178

@[reducible] noncomputable def ec85815_2805_1_346 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_183

@[reducible] noncomputable def ec85815_2805_1_347 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_183

@[reducible] noncomputable def ec85815_2805_1_348 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_188

@[reducible] noncomputable def ec85815_2805_1_349 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_188

@[reducible] noncomputable def ec85815_2805_1_354 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_2805_1_348

@[reducible] noncomputable def ec85815_2805_1_358 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_195

@[reducible] noncomputable def ec85815_2805_1_363 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_204

@[reducible] noncomputable def ec85815_2805_1_368 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_215

@[reducible] noncomputable def ec85815_2805_1_369 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_219

@[reducible] noncomputable def ec85815_2805_1_370 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_219

@[reducible] noncomputable def ec85815_2805_1_371 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_2805_1_367

@[reducible] noncomputable def ec85815_2805_1_374 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_223

@[reducible] noncomputable def ec85815_2805_1_382 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_232

@[reducible] noncomputable def ec85815_2805_1_383 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_232

@[reducible] noncomputable def ec85815_2805_1_387 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_237

@[reducible] noncomputable def ec85815_2805_1_392 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_239

@[reducible] noncomputable def ec85815_2805_1_393 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_239

@[reducible] noncomputable def ec85815_2805_1_394 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_2805_1_387

@[reducible] noncomputable def ec85815_2805_1_396 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_243

@[reducible] noncomputable def ec85815_2805_1_397 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_243

@[reducible] noncomputable def ec85815_2805_1_398 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_2805_1_397

@[reducible] noncomputable def ec85815_2805_1_399 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_2805_1_396

@[reducible] noncomputable def ec85815_2805_1_419 :
    Nat :=
  Nat.add ec85815_2805_1_277 ec85815_2805_1_302

@[reducible] noncomputable def ec85815_2805_1_421 :
    Nat :=
  Nat.add ec85815_2805_1_310 ec85815_2805_1_265

@[reducible] noncomputable def ec85815_2805_1_431 :
    Nat :=
  Nat.add ec85815_2805_1_347 ec85815_2805_1_265

@[reducible] noncomputable def ec85815_2805_1_433 :
    Nat :=
  Nat.add ec85815_2805_1_268 ec85815_2805_1_342

@[reducible] noncomputable def ec85815_2805_1_436 :
    Nat :=
  ec85815_2805_1_20 ec85815_2805_1_433

@[reducible] noncomputable def ec85815_2805_1_438 :
    Nat :=
  Nat.add ec85815_2805_1_296 ec85815_2805_1_336

@[reducible] noncomputable def ec85815_2805_1_439 :
    Nat :=
  ec85815_2805_1_19 ec85815_2805_1_438

@[reducible] noncomputable def ec85815_2805_1_441 :
    Nat :=
  Nat.add ec85815_2805_1_297 ec85815_2805_1_349

@[reducible] noncomputable def ec85815_2805_1_445 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 28147497649590763519)) ec85815_2805_1_441

@[reducible] noncomputable def ec85815_2805_1_449 :
    Nat :=
  Nat.add ec85815_2805_1_343 ec85815_2805_1_324

@[reducible] noncomputable def ec85815_2805_1_452 :
    Nat :=
  Nat.add ec85815_2805_1_307 ec85815_2805_1_363

@[reducible] noncomputable def ec85815_2805_1_453 :
    Nat :=
  ec85815_2805_1_20 ec85815_2805_1_449

@[reducible] noncomputable def ec85815_2805_1_455 :
    Nat :=
  Nat.add ec85815_2805_1_326 ec85815_2805_1_346

@[reducible] noncomputable def ec85815_2805_1_456 :
    Nat :=
  ec85815_2805_1_4 ec85815_2805_1_452

@[reducible] noncomputable def ec85815_2805_1_458 :
    Nat :=
  ec85815_2805_1_15 ec85815_2805_1_455

@[reducible] noncomputable def ec85815_2805_1_459 :
    Nat :=
  Nat.add ec85815_2805_1_319 ec85815_2805_1_368

@[reducible] noncomputable def ec85815_2805_1_463 :
    Nat :=
  ec85815_2805_1_0 ec85815_2805_1_459

@[reducible] noncomputable def ec85815_2805_1_475 :
    Nat :=
  Nat.add ec85815_2805_1_371 ec85815_2805_1_358

@[reducible] noncomputable def ec85815_2805_1_477 :
    Nat :=
  ec85815_2805_1_4 ec85815_2805_1_475

@[reducible] noncomputable def ec85815_2805_1_480 :
    Nat :=
  Nat.add ec85815_2805_1_370 ec85815_2805_1_374

@[reducible] noncomputable def ec85815_2805_1_482 :
    Nat :=
  ec85815_2805_1_14 ec85815_2805_1_480

@[reducible] noncomputable def ec85815_2805_1_483 :
    Nat :=
  Nat.add ec85815_2805_1_383 ec85815_2805_1_369

@[reducible] noncomputable def ec85815_2805_1_485 :
    Nat :=
  ec85815_2805_1_14 ec85815_2805_1_483

@[reducible] noncomputable def ec85815_2805_1_487 :
    Nat :=
  Nat.add ec85815_2805_1_394 ec85815_2805_1_392

@[reducible] noncomputable def ec85815_2805_1_488 :
    Nat :=
  Nat.add ec85815_2805_1_338 ec85815_2805_1_421

@[reducible] noncomputable def ec85815_2805_1_489 :
    Nat :=
  Nat.add ec85815_2805_1_398 ec85815_2805_1_393

@[reducible] noncomputable def ec85815_2805_1_490 :
    Nat :=
  ec85815_2805_1_4 ec85815_2805_1_488

@[reducible] noncomputable def ec85815_2805_1_492 :
    Nat :=
  ec85815_2805_1_14 ec85815_2805_1_489

@[reducible] noncomputable def ec85815_2805_1_496 :
    Nat :=
  Nat.add ec85815_2805_1_354 ec85815_2805_1_431

@[reducible] noncomputable def ec85815_2805_1_497 :
    Nat :=
  ec85815_2805_1_15 ec85815_2805_1_496

@[reducible] noncomputable def ec85815_2805_1_515 :
    Nat :=
  Nat.add ec85815_2805_1_436 ec85815_2805_1_445

@[reducible] noncomputable def ec85815_2805_1_517 :
    Nat :=
  Nat.add ec85815_2805_1_487 ec85815_2805_1_382

@[reducible] noncomputable def ec85815_2805_1_518 :
    Nat :=
  ec85815_2805_1_14 ec85815_2805_1_517

@[reducible] noncomputable def ec85815_2805_1_520 :
    Nat :=
  Nat.add ec85815_2805_1_453 ec85815_2805_1_458

@[reducible] noncomputable def ec85815_2805_1_521 :
    Nat :=
  Nat.add ec85815_2805_1_456 ec85815_2805_1_463

@[reducible] noncomputable def ec85815_2805_1_525 :
    Nat :=
  Nat.add ec85815_2805_1_482 ec85815_2805_1_439

@[reducible] noncomputable def ec85815_2805_1_532 :
    Nat :=
  Nat.add ec85815_2805_1_477 ec85815_2805_1_485

@[reducible] noncomputable def ec85815_2805_1_538 :
    Nat :=
  Nat.add ec85815_2805_1_490 ec85815_2805_1_497

@[reducible] noncomputable def ec85815_2805_1_564 :
    Nat :=
  Nat.add ec85815_2805_1_521 ec85815_2805_1_538

@[reducible] noncomputable def ec85815_2805_1_586 :
    Nat :=
  Nat.add ec85815_2805_1_535 ec85815_2805_1_554

@[reducible] noncomputable def ec85815_2805_1_616 :
    Nat :=
  Nat.add ec85815_2805_1_564 ec85815_2805_1_586

theorem ec85815_2805_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) ec85815_2805_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_237 ec85815_2805_1_28 (ec85815_2805_1_594 P f C) (ec85815_2805_1_624 P f C)

theorem ec85815_2805_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_237 ec85815_2805_1_28 (ec85815_2805_1_594 P f C) (ec85815_2805_1_624 P f C)

theorem ec85815_2805_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_2805_1_28)) (Nat.mul (nat_lit 6) ec85815_2805_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C ec85815_2805_1_28 ec85815_2805_1_387 (nat_lit 6) (ec85815_2805_1_631 P f C)

theorem ec85815_2805_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_232 ec85815_2805_1_27 (ec85815_2805_1_592 P f C) (ec85815_2805_1_632 P f C)

theorem ec85815_2805_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) ec85815_2805_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_232 ec85815_2805_1_27 (ec85815_2805_1_592 P f C) (ec85815_2805_1_632 P f C)

theorem ec85815_2805_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_25) ec85815_2805_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_2805_1_48 ec85815_2805_1_25)) (Nat.add ec85815_2805_1_394 ec85815_2805_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_611 P f C ec85815_2805_1_48 ec85815_2805_1_25 ec85815_2805_1_394 ec85815_2805_1_392 (ec85815_2805_1_641 P f C)

theorem ec85815_2805_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_151 ec85815_2805_1_369 → @Eq.{1} Real ec85815_2805_1_151 ec85815_2805_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_383 ec85815_2805_1_369) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C ec85815_2805_1_27 ec85815_2805_1_151 ec85815_2805_1_383 ec85815_2805_1_369 (ec85815_2805_1_646 P f C)

theorem ec85815_2805_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec85815_2805_1_25 ec85815_2805_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_398 ec85815_2805_1_393) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C ec85815_2805_1_49 ec85815_2805_1_25 ec85815_2805_1_398 ec85815_2805_1_393 (ec85815_2805_1_613 P f C ec85815_2805_1_26 ec85815_2805_1_397 (nat_lit 6) (ec85815_2805_1_601 P f C ec85815_2805_1_243 ec85815_2805_1_26 (ec85815_2805_1_598 P f C) (ec85815_2805_1_604 P f C))) (ec85815_2805_1_600 P f C ec85815_2805_1_239 ec85815_2805_1_25 (ec85815_2805_1_597 P f C) (ec85815_2805_1_621 P f C))

theorem ec85815_2805_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_398 ec85815_2805_1_393) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_660 P f C ec85815_2805_1_68

theorem ec85815_2805_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 6473924459405875609599)) ec85815_2805_1_489) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_489 Bool.false (nat_lit 6473924459405875609599) (ec85815_2805_1_661 P f C)

theorem ec85815_2805_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_223 (ec85815_2805_1_64 P) (ec85815_2805_1_588 P f C) (ec85815_2805_1_667 P f C)

theorem ec85815_2805_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_2805_1_48 ec85815_2805_1_25)) (Nat.add ec85815_2805_1_394 ec85815_2805_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_652 P f C (ec85815_2805_1_601 P f C ec85815_2805_1_239 ec85815_2805_1_25 (ec85815_2805_1_597 P f C) (ec85815_2805_1_621 P f C))

theorem ec85815_2805_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) ec85815_2805_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_219 ec85815_2805_1_151 (ec85815_2805_1_584 P f C) (ec85815_2805_1_685 P f C)

theorem ec85815_2805_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_219 ec85815_2805_1_151 (ec85815_2805_1_584 P f C) (ec85815_2805_1_685 P f C)

theorem ec85815_2805_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_64 P) ec85815_2805_1_374 → @LE.le.{0} Real Real.instLE ec85815_2805_1_151 (ec85815_2805_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_370 ec85815_2805_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C ec85815_2805_1_151 (ec85815_2805_1_64 P) ec85815_2805_1_370 ec85815_2805_1_374 (ec85815_2805_1_710 P f C)

theorem ec85815_2805_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_27 ec85815_2805_1_382 → @Eq.{1} Real ec85815_2805_1_27 ec85815_2805_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_487 ec85815_2805_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C ec85815_2805_1_84 ec85815_2805_1_27 ec85815_2805_1_487 ec85815_2805_1_382 (ec85815_2805_1_707 P f C)

theorem ec85815_2805_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_2 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_215) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_215 (ec85815_2805_1_2 f) (ec85815_2805_1_583 P f C) (ec85815_2805_1_708 P f C)

theorem ec85815_2805_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_2 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_215) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_215 (ec85815_2805_1_2 f) (ec85815_2805_1_583 P f C) (ec85815_2805_1_708 P f C)

theorem ec85815_2805_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_2 f))) (Nat.mul (nat_lit 5) ec85815_2805_1_367) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (ec85815_2805_1_2 f) ec85815_2805_1_367 (nat_lit 5) (ec85815_2805_1_729 P f C)

theorem ec85815_2805_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_66 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_204 (ec85815_2805_1_66 P C) (ec85815_2805_1_582 P f C) (ec85815_2805_1_731 P f C)

theorem ec85815_2805_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_120 f) ec85815_2805_1_358 → @Eq.{1} Real (ec85815_2805_1_120 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_2 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_371 ec85815_2805_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_2 f)) (ec85815_2805_1_120 f) ec85815_2805_1_371 ec85815_2805_1_358 (ec85815_2805_1_746 P f C)

theorem ec85815_2805_1_763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_120 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_195 (ec85815_2805_1_120 f) (ec85815_2805_1_581 P f C) (ec85815_2805_1_751 P f C)

theorem ec85815_2805_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_131 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_188 (ec85815_2805_1_131 P) (ec85815_2805_1_560 P f C) (ec85815_2805_1_772 P f C)

theorem ec85815_2805_1_784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_131 P))) (Nat.mul (nat_lit 65536) ec85815_2805_1_348) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (ec85815_2805_1_131 P) ec85815_2805_1_348 (nat_lit 65536) (ec85815_2805_1_783 P f C)

theorem ec85815_2805_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_116 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_183 (ec85815_2805_1_116 P) (ec85815_2805_1_557 P f C) (ec85815_2805_1_781 P f C)

theorem ec85815_2805_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_183 (ec85815_2805_1_116 P) (ec85815_2805_1_557 P f C) (ec85815_2805_1_781 P f C)

theorem ec85815_2805_1_790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec85815_2805_1_151 ec85815_2805_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_383 ec85815_2805_1_369) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_658 P f C (ec85815_2805_1_709 P f C)

theorem ec85815_2805_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec85815_2805_1_27 ec85815_2805_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_487 ec85815_2805_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_722 P f C (ec85815_2805_1_647 P f C)

theorem ec85815_2805_1_792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_487 ec85815_2805_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_791 P f C ec85815_2805_1_91

theorem ec85815_2805_1_793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_383 ec85815_2805_1_369) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_790 P f C ec85815_2805_1_222

theorem ec85815_2805_1_796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_154 P) ec85815_2805_1_431 → @LT.lt.{0} Real Real.instLT (ec85815_2805_1_142 P) (ec85815_2805_1_154 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_354 ec85815_2805_1_431) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_607 P f C (ec85815_2805_1_142 P) (ec85815_2805_1_154 P) ec85815_2805_1_354 ec85815_2805_1_431 (ec85815_2805_1_784 P f C)

theorem ec85815_2805_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_67 ec85815_2805_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_116 P) ec85815_2805_1_67) (Nat.add ec85815_2805_1_347 ec85815_2805_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_609 P f C (ec85815_2805_1_116 P) ec85815_2805_1_67 ec85815_2805_1_347 ec85815_2805_1_265 (ec85815_2805_1_788 P f C)

theorem ec85815_2805_1_800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 6473924459405875609599)) ec85815_2805_1_483) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_483 Bool.false (nat_lit 6473924459405875609599) (ec85815_2805_1_793 P f C)

theorem ec85815_2805_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 6473924459405875609599)) ec85815_2805_1_517) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_517 Bool.false (nat_lit 6473924459405875609599) (ec85815_2805_1_792 P f C)

theorem ec85815_2805_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_38 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_178) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_178 (ec85815_2805_1_38 P) (ec85815_2805_1_556 P f C) (ec85815_2805_1_789 P f C)

theorem ec85815_2805_1_804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_38 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_178) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_178 (ec85815_2805_1_38 P) (ec85815_2805_1_556 P f C) (ec85815_2805_1_789 P f C)

theorem ec85815_2805_1_812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_168 P)) ec85815_2805_1_324 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_168 P)) (ec85815_2805_1_38 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_343 ec85815_2805_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (ec85815_2805_1_38 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_168 P)) ec85815_2805_1_343 ec85815_2805_1_324 (ec85815_2805_1_804 P f C)

theorem ec85815_2805_1_816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_29 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_174 (ec85815_2805_1_29 P) (ec85815_2805_1_552 P f C) (ec85815_2805_1_803 P f C)

theorem ec85815_2805_1_824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE ec85815_2805_1_151 (ec85815_2805_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_370 ec85815_2805_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_721 P f C (ec85815_2805_1_686 P f C)

theorem ec85815_2805_1_834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_164 (ec85815_2805_1_126 P) (ec85815_2805_1_549 P f C) (ec85815_2805_1_817 P f C)

theorem ec85815_2805_1_835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_370 ec85815_2805_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_824 P f C (ec85815_2805_1_589 P)

theorem ec85815_2805_1_839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_126 P))) (Nat.mul (nat_lit 65536) ec85815_2805_1_334) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (ec85815_2805_1_126 P) ec85815_2805_1_334 (nat_lit 65536) (ec85815_2805_1_834 P f C)

theorem ec85815_2805_1_841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 6473924459405875609599)) ec85815_2805_1_480) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_480 Bool.false (nat_lit 6473924459405875609599) (ec85815_2805_1_835 P f C)

theorem ec85815_2805_1_847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_113 P) ec85815_2805_1_67) ec85815_2805_1_421 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_113 P) ec85815_2805_1_67) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_338 ec85815_2805_1_421) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_607 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_113 P) ec85815_2805_1_67) ec85815_2805_1_338 ec85815_2805_1_421 (ec85815_2805_1_839 P f C)

theorem ec85815_2805_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_439 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_482 ec85815_2805_1_439) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_482 ec85815_2805_1_439 Bool.false Bool.false (ec85815_2805_1_841 P f C)

theorem ec85815_2805_1_861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_139 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_150 (ec85815_2805_1_139 P) (ec85815_2805_1_537 P f C) (ec85815_2805_1_853 P f C)

theorem ec85815_2805_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_123 P) ec85815_2805_1_346 → @Eq.{1} Real (ec85815_2805_1_139 P) (ec85815_2805_1_123 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_326 ec85815_2805_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_612 P f C (ec85815_2805_1_139 P) (ec85815_2805_1_123 P) ec85815_2805_1_326 ec85815_2805_1_346 (ec85815_2805_1_861 P f C)

theorem ec85815_2805_1_876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_168 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_135 (ec85815_2805_1_168 P) (ec85815_2805_1_523 P f C) (ec85815_2805_1_868 P f C)

theorem ec85815_2805_1_884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_168 P)) (Nat.mul (nat_lit 5) ec85815_2805_1_321) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_610 P f C (ec85815_2805_1_168 P) ec85815_2805_1_321 (nat_lit 5) (ec85815_2805_1_876 P f C)

theorem ec85815_2805_1_887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_175 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_127 (ec85815_2805_1_175 P) (ec85815_2805_1_512 P f C) (ec85815_2805_1_877 P f C)

theorem ec85815_2805_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_120 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_2 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_371 ec85815_2805_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_757 P f C (ec85815_2805_1_763 P f C)

theorem ec85815_2805_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_371 ec85815_2805_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_890 P f C (ec85815_2805_1_11 f ec85815_2805_1_34 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec85815_2805_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_2 f) ec85815_2805_1_368 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_175 P) (ec85815_2805_1_2 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_319 ec85815_2805_1_368) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C (ec85815_2805_1_175 P) (ec85815_2805_1_2 f) ec85815_2805_1_319 ec85815_2805_1_368 (ec85815_2805_1_887 P f C)

theorem ec85815_2805_1_893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_113 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_106 (ec85815_2805_1_113 P) (ec85815_2805_1_503 P f C) (ec85815_2805_1_888 P f C)

theorem ec85815_2805_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_2805_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_475 Bool.false (nat_lit 65535) (ec85815_2805_1_891 P f C)

theorem ec85815_2805_1_898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_67 ec85815_2805_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_113 P) ec85815_2805_1_67) (Nat.add ec85815_2805_1_310 ec85815_2805_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_609 P f C (ec85815_2805_1_113 P) ec85815_2805_1_67 ec85815_2805_1_310 ec85815_2805_1_265 (ec85815_2805_1_893 P f C)

theorem ec85815_2805_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_132 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_101 (ec85815_2805_1_132 P) (ec85815_2805_1_495 P f C) (ec85815_2805_1_894 P f C)

theorem ec85815_2805_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_485 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_477 ec85815_2805_1_485) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_477 ec85815_2805_1_485 Bool.false Bool.false (ec85815_2805_1_897 P f C)

theorem ec85815_2805_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_66 P C) ec85815_2805_1_363 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_132 P) (ec85815_2805_1_66 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_307 ec85815_2805_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C (ec85815_2805_1_132 P) (ec85815_2805_1_66 P C) ec85815_2805_1_307 ec85815_2805_1_363 (ec85815_2805_1_902 P f C)

theorem ec85815_2805_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_159 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_96 (ec85815_2805_1_159 P) (ec85815_2805_1_442 P f C) (ec85815_2805_1_907 P f C)

theorem ec85815_2805_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_29 P) ec85815_2805_1_336 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_159 P) (ec85815_2805_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_296 ec85815_2805_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C (ec85815_2805_1_159 P) (ec85815_2805_1_29 P) ec85815_2805_1_296 ec85815_2805_1_336 (ec85815_2805_1_912 P f C)

theorem ec85815_2805_1_927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_2805_1_179 (ec85815_2805_1_923 P f C)

theorem ec85815_2805_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_24 ec85815_2805_1_122 ec85815_2805_1_86 (ec85815_2805_1_926 P f C)

theorem ec85815_2805_1_960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec85815_2805_1_175 P) (ec85815_2805_1_2 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_319 ec85815_2805_1_368) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_892 P f C (ec85815_2805_1_730 P f C)

theorem ec85815_2805_1_961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_319 ec85815_2805_1_368) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_960 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_2805_1_170 P) f hf.1 (ec85815_2805_1_171 P))

theorem ec85815_2805_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 429496729599999)) ec85815_2805_1_459) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_459 Bool.false (nat_lit 429496729599999) (ec85815_2805_1_961 P f C hf)

theorem ec85815_2805_1_971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec85815_2805_1_132 P) (ec85815_2805_1_66 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_307 ec85815_2805_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_905 P f C (ec85815_2805_1_752 P f C)

theorem ec85815_2805_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_307 ec85815_2805_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_971 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_2805_1_118 P) (ec85815_2805_1_46 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.huge P C) (ec85815_2805_1_115 P).1)

theorem ec85815_2805_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_139 P) (ec85815_2805_1_123 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_326 ec85815_2805_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_865 P f C (ec85815_2805_1_787 P f C)

theorem ec85815_2805_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_326 ec85815_2805_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_975 P f C (ec85815_2805_1_125 P)

theorem ec85815_2805_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_2805_1_452) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_452 Bool.false (nat_lit 65535) (ec85815_2805_1_974 P f C)

theorem ec85815_2805_1_980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 429496729272319)) ec85815_2805_1_455) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_455 Bool.false (nat_lit 429496729272319) (ec85815_2805_1_976 P f C)

theorem ec85815_2805_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_456 ec85815_2805_1_463) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_456 ec85815_2805_1_463 Bool.false Bool.false (ec85815_2805_1_979 P f C)

theorem ec85815_2805_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_2805_1_168 P)) (ec85815_2805_1_38 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_343 ec85815_2805_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_812 P f C (ec85815_2805_1_884 P f C)

theorem ec85815_2805_1_986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_343 ec85815_2805_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_985 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_2805_1_168 P) (ec85815_2805_1_38 P) Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_2805_1_38 P) ec85815_2805_1_130 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_2805_1_104 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))))

theorem ec85815_2805_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 85899345919999)) ec85815_2805_1_449) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_449 Bool.false (nat_lit 85899345919999) (ec85815_2805_1_986 P f C)

theorem ec85815_2805_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_477 ec85815_2805_1_485) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_904 P f C (ec85815_2805_1_800 P f C)

theorem ec85815_2805_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_453 ec85815_2805_1_458) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_453 ec85815_2805_1_458 Bool.false Bool.false (ec85815_2805_1_988 P f C)

theorem ec85815_2805_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec85815_2805_1_159 P) (ec85815_2805_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_296 ec85815_2805_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_916 P f C (ec85815_2805_1_816 P f C)

theorem ec85815_2805_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_296 ec85815_2805_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1001 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_2805_1_156 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.2 (ec85815_2805_1_157 P).1)

theorem ec85815_2805_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 8589934591)) ec85815_2805_1_438) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_438 Bool.false (nat_lit 8589934591) (ec85815_2805_1_1002 P f C)

theorem ec85815_2805_1_1009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_116 P) ec85815_2805_1_67) (Nat.add ec85815_2805_1_347 ec85815_2805_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_797 P f C (ec85815_2805_1_947 P f C)

theorem ec85815_2805_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_113 P) ec85815_2805_1_67) (Nat.add ec85815_2805_1_310 ec85815_2805_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_898 P f C (ec85815_2805_1_947 P f C)

theorem ec85815_2805_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (ec85815_2805_1_142 P) (ec85815_2805_1_154 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_354 ec85815_2805_1_431) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_796 P f C (ec85815_2805_1_1009 P f C)

theorem ec85815_2805_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_354 ec85815_2805_1_431) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1042 P f C (ec85815_2805_1_172 P)

theorem ec85815_2805_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 429496729272319)) ec85815_2805_1_496) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_496 Bool.true (nat_lit 429496729272319) (ec85815_2805_1_1043 P f C)

theorem ec85815_2805_1_1046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_482 ec85815_2805_1_439) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_848 P f C (ec85815_2805_1_1004 P f C)

theorem ec85815_2805_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_456 ec85815_2805_1_463) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_981 P f C (ec85815_2805_1_966 P f C hf)

theorem ec85815_2805_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_538 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_521 ec85815_2805_1_538) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_521 ec85815_2805_1_538 Bool.false Bool.true (ec85815_2805_1_1047 P f C hf)

theorem ec85815_2805_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_113 P) ec85815_2805_1_67) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_338 ec85815_2805_1_421) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_847 P f C (ec85815_2805_1_1029 P f C)

theorem ec85815_2805_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_338 ec85815_2805_1_421) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1049 P f C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_2805_1_113 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_2805_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)

theorem ec85815_2805_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_2805_1_488) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_488 Bool.true (nat_lit 65535) (ec85815_2805_1_1050 P f C)

theorem ec85815_2805_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_497 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_490 ec85815_2805_1_497) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_490 ec85815_2805_1_497 Bool.true Bool.true (ec85815_2805_1_1051 P f C)

theorem ec85815_2805_1_1054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_453 ec85815_2805_1_458) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_990 P f C (ec85815_2805_1_980 P f C)

theorem ec85815_2805_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_515 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_520 ec85815_2805_1_515) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_520 ec85815_2805_1_515 Bool.false Bool.false (ec85815_2805_1_1054 P f C)

theorem ec85815_2805_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_490 ec85815_2805_1_497) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1053 P f C (ec85815_2805_1_1045 P f C)

theorem ec85815_2805_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_521 ec85815_2805_1_538) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_1048 P f C hf (ec85815_2805_1_1075 P f C)

theorem ec85815_2805_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_586 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_564 ec85815_2805_1_586) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_564 ec85815_2805_1_586 Bool.true Bool.true (ec85815_2805_1_1081 P f C hf)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduce)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

@[reducible] noncomputable def ec98142_1129_1_235 :
    Nat :=
  ec98142_1129_1_229 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_247 :
    Nat :=
  ec98142_1129_1_228 ec98142_1129_1_3

@[reducible] noncomputable def ec98142_1129_1_266 :
    Nat :=
  ec98142_1129_1_228 ec98142_1129_1_48

@[reducible] noncomputable def ec98142_1129_1_270 :
    Nat :=
  ec98142_1129_1_229 ec98142_1129_1_76

@[reducible] noncomputable def ec98142_1129_1_283 :
    Nat :=
  ec98142_1129_1_228 ec98142_1129_1_125

@[reducible] noncomputable def ec98142_1129_1_295 :
    Nat :=
  ec98142_1129_1_228 ec98142_1129_1_157

@[reducible] noncomputable def ec98142_1129_1_296 :
    Nat :=
  ec98142_1129_1_229 ec98142_1129_1_157

@[reducible] noncomputable def ec98142_1129_1_307 :
    Nat :=
  ec98142_1129_1_229 ec98142_1129_1_188

@[reducible] noncomputable def ec98142_1129_1_329 :
    Nat :=
  ec98142_1129_1_229 ec98142_1129_1_211

@[reducible] noncomputable def ec98142_1129_1_331 :
    Nat :=
  ec98142_1129_1_321 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_342 :
    Nat :=
  Nat.add (nat_lit 0) ec98142_1129_1_331

@[reducible] noncomputable def ec98142_1129_1_348 :
    Nat :=
  ec98142_1129_1_326 ec98142_1129_1_32

@[reducible] noncomputable def ec98142_1129_1_353 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5077488423934698460055339007)) ec98142_1129_1_342

@[reducible] noncomputable def ec98142_1129_1_355 :
    Nat :=
  ec98142_1129_1_321 ec98142_1129_1_68

@[reducible] noncomputable def ec98142_1129_1_362 :
    Nat :=
  Nat.add ec98142_1129_1_247 ec98142_1129_1_235

theorem ec98142_1129_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98142_1129_1_368 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec98142_1129_1_373 P).1

@[reducible] noncomputable def ec98142_1129_1_409 :
    Nat :=
  Nat.add ec98142_1129_1_266 ec98142_1129_1_270

@[reducible] noncomputable def ec98142_1129_1_448 :
    Nat :=
  Nat.add ec98142_1129_1_283 ec98142_1129_1_296

@[reducible] noncomputable def ec98142_1129_1_468 :
    Nat :=
  Nat.add ec98142_1129_1_295 ec98142_1129_1_307

@[reducible] noncomputable def ec98142_1129_1_493 :
    Nat :=
  Nat.add ec98142_1129_1_348 ec98142_1129_1_355

@[reducible] noncomputable def ec98142_1129_1_495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 275251199)) ec98142_1129_1_493

@[reducible] noncomputable def ec98142_1129_1_520 :
    Nat :=
  Nat.add ec98142_1129_1_362 ec98142_1129_1_468

@[reducible] noncomputable def ec98142_1129_1_522 :
    Nat :=
  Nat.add ec98142_1129_1_409 ec98142_1129_1_448

theorem ec98142_1129_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec98142_1129_1_346 P).1 (ec98142_1129_1_322 P).1 (ec98142_1129_1_480 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom reduce reduceHom_reduce)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}

theorem ec69537_1574_1_143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec69537_1574_1_73 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec69537_1574_1_73 P)).1 (ec69537_1574_1_0 P).2

@[reducible] noncomputable def ec69537_1574_1_175 :
    Nat :=
  Nat.add ec69537_1574_1_139 ec69537_1574_1_141

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


