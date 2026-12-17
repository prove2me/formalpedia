-- Prove2me | Definitions.hex_a0.hex_09.Def_OAIQ844VE506
-- name    : OAIQ844VE506
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:21:39.498207+00:00
-- url     : https://prove2.me/theorems/a009bf54-9f37-5f33-a027-a708e2384ad2
-- title:
--   Definitions bundle OAIQ844VE506 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 199 declarations of OpenAI's Lean: 84 definitions and 115 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_270`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_284`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_288`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_293`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_307`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_317`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_328`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_342`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_353`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_361`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_367`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_370`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_371`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_374`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_375`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_377`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_380`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_381`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_383`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_386`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_392`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_395` and 44 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE496`, `OAIQ844VE497`, `OAIQ844VE498`, `OAIQ844VE499` and `OAIQ844VE500` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE510`, `OAIQ844VE511`, `OAIQ844VE512`, `OAIQ844VE513`, `OAIQ844VE514` and `OAIQ844VE515`.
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
import Definitions.hex_12.hex_52.Def_OAIQ844VE496
import Definitions.hex_c5.hex_4c.Def_OAIQ844VE497
import Definitions.hex_c0.hex_82.Def_OAIQ844VE498
import Definitions.hex_92.hex_c6.Def_OAIQ844VE499
import Definitions.hex_91.hex_41.Def_OAIQ844VE500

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

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_265 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_270 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_4825_1_262

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_278 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_284 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4825_1_278

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_288 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_293 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_307 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4825_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_317 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_328 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_342 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_347 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_349 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_4825_1_342

omit hf hc in
theorem ec85815_4825_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_4825_1_221 P) f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4825_1_221 P) f (ec85815_4825_1_222 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_353 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_171

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_355 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_171

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_358 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_187

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_361 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_187

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_367 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_199

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_370 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_209

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_371 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_209

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_374 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_4825_1_371

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_375 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_377 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_380 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_381 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_4825_1_375

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_383 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_386 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_232

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_392 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_232

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_395 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_233

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_400 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_242

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_405 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4825_1_400

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_407 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_243

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_410 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_245

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_412 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_245

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_444 :
    Nat :=
  Nat.add ec85815_4825_1_293 ec85815_4825_1_270

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_451 :
    Nat :=
  Nat.add ec85815_4825_1_284 ec85815_4825_1_288

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_454 :
    Nat :=
  Nat.add ec85815_4825_1_317 ec85815_4825_1_270

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_469 :
    Nat :=
  Nat.add ec85815_4825_1_328 ec85815_4825_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_479 :
    Nat :=
  Nat.add ec85815_4825_1_313 ec85815_4825_1_361

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_482 :
    Nat :=
  ec85815_4825_1_3 ec85815_4825_1_479

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_490 :
    Nat :=
  Nat.add ec85815_4825_1_358 ec85815_4825_1_353

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_494 :
    Nat :=
  ec85815_4825_1_3 ec85815_4825_1_490

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_497 :
    Nat :=
  Nat.add ec85815_4825_1_370 ec85815_4825_1_367

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_498 :
    Nat :=
  Nat.add ec85815_4825_1_355 ec85815_4825_1_386

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_499 :
    Nat :=
  ec85815_4825_1_10 ec85815_4825_1_497

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_501 :
    Nat :=
  ec85815_4825_1_3 ec85815_4825_1_498

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_503 :
    Nat :=
  Nat.add ec85815_4825_1_410 ec85815_4825_1_347

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_507 :
    Nat :=
  ec85815_4825_1_7 ec85815_4825_1_503

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_509 :
    Nat :=
  Nat.add ec85815_4825_1_395 ec85815_4825_1_374

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_510 :
    Nat :=
  Nat.add ec85815_4825_1_383 ec85815_4825_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_515 :
    Nat :=
  ec85815_4825_1_21 ec85815_4825_1_509

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_521 :
    Nat :=
  Nat.add ec85815_4825_1_405 ec85815_4825_1_380

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_525 :
    Nat :=
  ec85815_4825_1_3 ec85815_4825_1_521

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_530 :
    Nat :=
  Nat.add ec85815_4825_1_349 ec85815_4825_1_444

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_534 :
    Nat :=
  Nat.add ec85815_4825_1_407 ec85815_4825_1_412

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_537 :
    Nat :=
  ec85815_4825_1_17 ec85815_4825_1_530

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_538 :
    Nat :=
  ec85815_4825_1_7 ec85815_4825_1_534

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_546 :
    Nat :=
  Nat.add ec85815_4825_1_381 ec85815_4825_1_454

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_582 :
    Nat :=
  Nat.add ec85815_4825_1_510 ec85815_4825_1_377

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_583 :
    Nat :=
  ec85815_4825_1_3 ec85815_4825_1_582

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_596 :
    Nat :=
  Nat.add ec85815_4825_1_499 ec85815_4825_1_469

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_611 :
    Nat :=
  Nat.add ec85815_4825_1_501 ec85815_4825_1_537

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_613 :
    Nat :=
  Nat.add ec85815_4825_1_515 ec85815_4825_1_525

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_624 :
    Nat :=
  Nat.add ec85815_4825_1_494 ec85815_4825_1_596

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_626 :
    Nat :=
  Nat.add ec85815_4825_1_583 ec85815_4825_1_546

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_629 :
    Nat :=
  Nat.add ec85815_4825_1_482 ec85815_4825_1_613

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_632 :
    Nat :=
  Nat.add ec85815_4825_1_538 ec85815_4825_1_611

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_641 :
    Nat :=
  Nat.add ec85815_4825_1_507 ec85815_4825_1_626

omit hf hc in
theorem ec85815_4825_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_29 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_232 (ec85815_4825_1_29 P) (ec85815_4825_1_644 P f) (ec85815_4825_1_730 P f)

omit hf hc in
theorem ec85815_4825_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_29 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_232 (ec85815_4825_1_29 P) (ec85815_4825_1_644 P f) (ec85815_4825_1_730 P f)

omit hf hc in
theorem ec85815_4825_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_407 ec85815_4825_1_412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_675 P f ec85815_4825_1_181 (ec85815_4825_1_67 P) ec85815_4825_1_407 ec85815_4825_1_412 (ec85815_4825_1_663 P f ec85815_4825_1_243 ec85815_4825_1_181 (ec85815_4825_1_653 P f) (ec85815_4825_1_720 P f)) (ec85815_4825_1_667 P f ec85815_4825_1_245 (ec85815_4825_1_67 P) (ec85815_4825_1_657 P f) (ec85815_4825_1_666 P f)) (ec85815_4825_1_688 P)

omit hf hc in
theorem ec85815_4825_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 12859130118143999)) ec85815_4825_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_534 Bool.false (nat_lit 12859130118143999) (ec85815_4825_1_734 P f)

omit hf hc in
theorem ec85815_4825_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_139 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_224 (ec85815_4825_1_139 f) (ec85815_4825_1_642 P f) (ec85815_4825_1_732 P f)

omit hf hc in
theorem ec85815_4825_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_139 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_224 (ec85815_4825_1_139 f) (ec85815_4825_1_642 P f) (ec85815_4825_1_732 P f)

omit hf hc in
theorem ec85815_4825_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_29 P)) ec85815_4825_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_139 f) (ec85815_4825_1_29 P))) (Nat.add ec85815_4825_1_383 ec85815_4825_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_672 P f (ec85815_4825_1_139 f) (ec85815_4825_1_29 P) ec85815_4825_1_383 ec85815_4825_1_392 (ec85815_4825_1_743 P f)

omit hf hc in
theorem ec85815_4825_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_611 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_538 ec85815_4825_1_611) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_538 ec85815_4825_1_611 Bool.false Bool.true (ec85815_4825_1_741 P f)

omit hf hc in
theorem ec85815_4825_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_197 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_214 (ec85815_4825_1_197 P f) (ec85815_4825_1_634 P f) (ec85815_4825_1_744 P f)

omit hf hc in
theorem ec85815_4825_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_197 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_214 (ec85815_4825_1_197 P f) (ec85815_4825_1_634 P f) (ec85815_4825_1_744 P f)

omit hf hc in
theorem ec85815_4825_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_197 P f))) (Nat.mul (nat_lit 65536) ec85815_4825_1_375) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f (ec85815_4825_1_197 P f) ec85815_4825_1_375 (nat_lit 65536) (ec85815_4825_1_753 P f)

omit hf hc in
theorem ec85815_4825_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_220 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_209 (ec85815_4825_1_220 P) (ec85815_4825_1_631 P f) (ec85815_4825_1_754 P f)

omit hf hc in
theorem ec85815_4825_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_220 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_209 (ec85815_4825_1_220 P) (ec85815_4825_1_631 P f) (ec85815_4825_1_754 P f)

omit hf hc in
theorem ec85815_4825_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_186 P f) ec85815_4825_1_73) ec85815_4825_1_454 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_197 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_186 P f) ec85815_4825_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_381 ec85815_4825_1_454) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_671 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_197 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_186 P f) ec85815_4825_1_73) ec85815_4825_1_381 ec85815_4825_1_454 (ec85815_4825_1_755 P f)

omit hf hc in
theorem ec85815_4825_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4825_1_220 P)) (Nat.mul (nat_lit 5) ec85815_4825_1_371) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_676 P f (ec85815_4825_1_220 P) ec85815_4825_1_371 (nat_lit 5) (ec85815_4825_1_758 P f)

omit hf hc in
theorem ec85815_4825_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_228 P) ec85815_4825_1_367 → @Eq.{1} Real (ec85815_4825_1_228 P) (ec85815_4825_1_220 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_370 ec85815_4825_1_367) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (ec85815_4825_1_220 P) (ec85815_4825_1_228 P) ec85815_4825_1_370 ec85815_4825_1_367 (ec85815_4825_1_756 P f)

omit hf hc in
theorem ec85815_4825_1_768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_199 (ec85815_4825_1_228 P) (ec85815_4825_1_622 P f) (ec85815_4825_1_757 P f)

omit hf hc in
theorem ec85815_4825_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_228 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_199 (ec85815_4825_1_228 P) (ec85815_4825_1_622 P f) (ec85815_4825_1_757 P f)

omit hf hc in
theorem ec85815_4825_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_14 f) ec85815_4825_1_402 → @LE.le.{0} Real Real.instLE (ec85815_4825_1_228 P) (ec85815_4825_1_14 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_364 ec85815_4825_1_402) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_675 P f (ec85815_4825_1_228 P) (ec85815_4825_1_14 f) ec85815_4825_1_364 ec85815_4825_1_402 (ec85815_4825_1_768 P f)

omit hf hc in
theorem ec85815_4825_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_191 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_187) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_187 (ec85815_4825_1_191 P) (ec85815_4825_1_617 P f) (ec85815_4825_1_767 P f)

omit hf hc in
theorem ec85815_4825_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_191 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_187) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_187 (ec85815_4825_1_191 P) (ec85815_4825_1_617 P f) (ec85815_4825_1_767 P f)

omit hf hc in
theorem ec85815_4825_1_780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_207 P) ec85815_4825_1_353 → @Eq.{1} Real (ec85815_4825_1_207 P) (ec85815_4825_1_191 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_358 ec85815_4825_1_353) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (ec85815_4825_1_191 P) (ec85815_4825_1_207 P) ec85815_4825_1_358 ec85815_4825_1_353 (ec85815_4825_1_775 P f)

omit hf hc in
theorem ec85815_4825_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_207 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_171 (ec85815_4825_1_207 P) (ec85815_4825_1_603 P f) (ec85815_4825_1_773 P f)

omit hf hc in
theorem ec85815_4825_1_782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_171 (ec85815_4825_1_207 P) (ec85815_4825_1_603 P f) (ec85815_4825_1_773 P f)

omit hf hc in
theorem ec85815_4825_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_29 P) ec85815_4825_1_386 → @LE.le.{0} Real Real.instLE (ec85815_4825_1_207 P) (ec85815_4825_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_355 ec85815_4825_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_675 P f (ec85815_4825_1_207 P) (ec85815_4825_1_29 P) ec85815_4825_1_355 ec85815_4825_1_386 (ec85815_4825_1_781 P f)

omit hf hc in
theorem ec85815_4825_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_48 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_163 (ec85815_4825_1_48 P) (ec85815_4825_1_595 P f) (ec85815_4825_1_783 P f)

omit hf hc in
theorem ec85815_4825_1_790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_139 f) (ec85815_4825_1_45 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_405 ec85815_4825_1_380) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (ec85815_4825_1_45 f) (ec85815_4825_1_139 f) ec85815_4825_1_405 ec85815_4825_1_380 (ec85815_4825_1_669 P f (ec85815_4825_1_14 f) ec85815_4825_1_400 (nat_lit 100) (ec85815_4825_1_663 P f ec85815_4825_1_242 (ec85815_4825_1_14 f) (ec85815_4825_1_651 P f) (ec85815_4825_1_727 P f))) (ec85815_4825_1_742 P f)

omit hf hc in
theorem ec85815_4825_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_405 ec85815_4825_1_380) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_790 P f (ec85815_4825_1_108 f)

omit hf hc in
theorem ec85815_4825_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_156 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_148 (ec85815_4825_1_156 P) (ec85815_4825_1_563 P f) (ec85815_4825_1_788 P f)

omit hf hc in
theorem ec85815_4825_1_800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_4825_1_521) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_521 Bool.false (nat_lit 65535) (ec85815_4825_1_791 P f)

omit hf hc in
theorem ec85815_4825_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_156 P))) (Nat.mul (nat_lit 65536) ec85815_4825_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f (ec85815_4825_1_156 P) ec85815_4825_1_342 (nat_lit 65536) (ec85815_4825_1_798 P f)

omit hf hc in
theorem ec85815_4825_1_806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_192 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_129 (ec85815_4825_1_192 P) (ec85815_4825_1_542 P f) (ec85815_4825_1_799 P f)

omit hf hc in
theorem ec85815_4825_1_808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_139 f) (ec85815_4825_1_29 P))) (Nat.add ec85815_4825_1_383 ec85815_4825_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_746 P f (ec85815_4825_1_731 P f)

omit hf hc in
theorem ec85815_4825_1_812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_141 P) ec85815_4825_1_73) ec85815_4825_1_444 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_156 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_141 P) ec85815_4825_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_349 ec85815_4825_1_444) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_671 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_156 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_141 P) ec85815_4825_1_73) ec85815_4825_1_349 ec85815_4825_1_444 (ec85815_4825_1_802 P f)

omit hf hc in
theorem ec85815_4825_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec85815_4825_1_307 → @Eq.{1} Real (ec85815_4825_1_192 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_328 ec85815_4825_1_307) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4825_1_668 P f) (ec85815_4825_1_192 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec85815_4825_1_328 ec85815_4825_1_307 (ec85815_4825_1_806 P f)

omit hf hc in
theorem ec85815_4825_1_814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_186 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_121 (ec85815_4825_1_186 P f) (ec85815_4825_1_488 P) (ec85815_4825_1_805 P f)

omit hf hc in
theorem ec85815_4825_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_4825_1_228 P) (ec85815_4825_1_14 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_364 ec85815_4825_1_402) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_770 P f (ec85815_4825_1_667 P f ec85815_4825_1_242 (ec85815_4825_1_14 f) (ec85815_4825_1_651 P f) (ec85815_4825_1_727 P f))

omit hf hc in
theorem ec85815_4825_1_818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_197 P f) ec85815_4825_1_377 → @Eq.{1} Real (ec85815_4825_1_197 P f) (ec85815_4825_1_174 P f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_510 ec85815_4825_1_377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (ec85815_4825_1_174 P f) (ec85815_4825_1_197 P f) ec85815_4825_1_510 ec85815_4825_1_377 (ec85815_4825_1_808 P f)

omit hf hc in
theorem ec85815_4825_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_364 ec85815_4825_1_402) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_817 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4825_1_221 P) f (ec85815_4825_1_337 P f hf) (ec85815_4825_1_222 P))

omit hf hc in
theorem ec85815_4825_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_4825_1_67 P) (ec85815_4825_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_410 ec85815_4825_1_347) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_675 P f (ec85815_4825_1_67 P) (ec85815_4825_1_48 P) ec85815_4825_1_410 ec85815_4825_1_347 (ec85815_4825_1_663 P f ec85815_4825_1_245 (ec85815_4825_1_67 P) (ec85815_4825_1_657 P f) (ec85815_4825_1_666 P f)) (ec85815_4825_1_789 P f)

omit hf hc in
theorem ec85815_4825_1_824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_73 ec85815_4825_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_186 P f) ec85815_4825_1_73) (Nat.add ec85815_4825_1_317 ec85815_4825_1_270) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_670 P f (ec85815_4825_1_186 P f) ec85815_4825_1_73 ec85815_4825_1_317 ec85815_4825_1_270 (ec85815_4825_1_814 P f)

omit hf hc in
theorem ec85815_4825_1_826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 6553599)) ec85815_4825_1_506) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_677 P f ec85815_4825_1_506 Bool.false (nat_lit 6553599) (ec85815_4825_1_819 P f hf)

omit hf hc in
theorem ec85815_4825_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4825_1_220 P)) (ec85815_4825_1_43 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_395 ec85815_4825_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (ec85815_4825_1_43 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4825_1_220 P)) ec85815_4825_1_395 ec85815_4825_1_374 (ec85815_4825_1_663 P f ec85815_4825_1_233 (ec85815_4825_1_43 P) (ec85815_4825_1_646 P f) (ec85815_4825_1_728 P f)) (ec85815_4825_1_765 P f)

omit hf hc in
theorem ec85815_4825_1_829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_395 ec85815_4825_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_828 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4825_1_220 P) (ec85815_4825_1_43 P) Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_4825_1_43 P) ec85815_4825_1_151 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_4825_1_131 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))))

omit hf hc in
theorem ec85815_4825_1_831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_410 ec85815_4825_1_347) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_820 P f (ec85815_4825_1_689 P)

omit hf hc in
theorem ec85815_4825_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_112 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4825_1_442 P) (ec85815_4825_1_821 P f)

omit hf hc in
theorem ec85815_4825_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_504 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_512 ec85815_4825_1_504) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_673 P f ec85815_4825_1_512 ec85815_4825_1_504 Bool.false Bool.true (ec85815_4825_1_826 P f hf)

omit hf hc in
theorem ec85815_4825_1_841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 1310719)) ec85815_4825_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_509 Bool.false (nat_lit 1310719) (ec85815_4825_1_829 P f)

omit hf hc in
theorem ec85815_4825_1_842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 12859130118143999)) ec85815_4825_1_503) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_503 Bool.false (nat_lit 12859130118143999) (ec85815_4825_1_831 P f)

omit hf hc in
theorem ec85815_4825_1_844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 100) ec85815_4825_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_676 P f (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4825_1_300 (nat_lit 100) (ec85815_4825_1_838 P f)

omit hf hc in
theorem ec85815_4825_1_845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec85815_4825_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4825_1_298 (nat_lit 10000) (ec85815_4825_1_837 P f)

omit hf hc in
theorem ec85815_4825_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_141 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_90) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_90 (ec85815_4825_1_141 P) ec85815_4825_1_362 (ec85815_4825_1_839 P f)

omit hf hc in
theorem ec85815_4825_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_525 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_515 ec85815_4825_1_525) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_515 ec85815_4825_1_525 Bool.false Bool.false (ec85815_4825_1_841 P f)

omit hf hc in
theorem ec85815_4825_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_83 ec85815_4825_1_31 ec85815_4825_1_303 (ec85815_4825_1_847 P f)

omit hf hc in
theorem ec85815_4825_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_191 P) ec85815_4825_1_361 → @Eq.{1} Real (ec85815_4825_1_191 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_313 ec85815_4825_1_361) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_4825_1_191 P) ec85815_4825_1_313 ec85815_4825_1_361 (ec85815_4825_1_845 P f)

omit hf hc in
theorem ec85815_4825_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_73 ec85815_4825_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_141 P) ec85815_4825_1_73) (Nat.add ec85815_4825_1_293 ec85815_4825_1_270) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_670 P f (ec85815_4825_1_141 P) ec85815_4825_1_73 ec85815_4825_1_293 ec85815_4825_1_270 (ec85815_4825_1_849 P f)

omit hf hc in
theorem ec85815_4825_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_626 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_507 ec85815_4825_1_626) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_507 ec85815_4825_1_626 Bool.false Bool.true (ec85815_4825_1_842 P f)

omit hf hc in
theorem ec85815_4825_1_870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_69 ec85815_4825_1_26 ec85815_4825_1_255 (ec85815_4825_1_857 P f)

omit hf hc in
theorem ec85815_4825_1_874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_4825_1_207 P) (ec85815_4825_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_355 ec85815_4825_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_786 P f (ec85815_4825_1_733 P f)

omit hf hc in
theorem ec85815_4825_1_877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_355 ec85815_4825_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_874 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4825_1_201 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_4825_1_25 P) (ec85815_4825_1_204 P))

omit hf hc in
theorem ec85815_4825_1_881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4825_1_26)) (Nat.mul (nat_lit 6) ec85815_4825_1_278) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f ec85815_4825_1_26 ec85815_4825_1_278 (nat_lit 6) (ec85815_4825_1_870 P f)

omit hf hc in
theorem ec85815_4825_1_886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_4825_1_498) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_498 Bool.false (nat_lit 65535) (ec85815_4825_1_877 P f)

omit hf hc in
theorem ec85815_4825_1_893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_31) ec85815_4825_1_288 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4825_1_57 ec85815_4825_1_31)) (Nat.add ec85815_4825_1_284 ec85815_4825_1_288) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_672 P f ec85815_4825_1_57 ec85815_4825_1_31 ec85815_4825_1_284 ec85815_4825_1_288 (ec85815_4825_1_881 P f)

omit hf hc in
theorem ec85815_4825_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_228 P) (ec85815_4825_1_220 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_370 ec85815_4825_1_367) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_766 P f (ec85815_4825_1_769 P f)

omit hf hc in
theorem ec85815_4825_1_898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_370 ec85815_4825_1_367) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_897 P f (ec85815_4825_1_219 P).2

omit hf hc in
theorem ec85815_4825_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_537 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_501 ec85815_4825_1_537) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_501 ec85815_4825_1_537 Bool.false Bool.true (ec85815_4825_1_886 P f)

omit hf hc in
theorem ec85815_4825_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 6553599)) ec85815_4825_1_497) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_497 Bool.false (nat_lit 6553599) (ec85815_4825_1_898 P f)

omit hf hc in
theorem ec85815_4825_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4825_1_53) (Nat.mul (nat_lit 1048576) ec85815_4825_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_676 P f ec85815_4825_1_53 ec85815_4825_1_262 (nat_lit 1048576) (ec85815_4825_1_899 P f)

omit hf hc in
theorem ec85815_4825_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_469 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_499 ec85815_4825_1_469) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_499 ec85815_4825_1_469 Bool.false Bool.false (ec85815_4825_1_909 P f)

omit hf hc in
theorem ec85815_4825_1_926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_197 P f) (ec85815_4825_1_174 P f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_510 ec85815_4825_1_377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_818 P f (ec85815_4825_1_752 P f)

omit hf hc in
theorem ec85815_4825_1_931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_510 ec85815_4825_1_377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_926 P f (ec85815_4825_1_189 P f (ec85815_4825_1_157 P f (ec85815_4825_1_103 f (ec85815_4825_1_350 P f (ec85815_4825_1_337 P f hf))) (ec85815_4825_1_326 P)))

omit hf hc in
theorem ec85815_4825_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_207 P) (ec85815_4825_1_191 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_358 ec85815_4825_1_353) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_780 P f (ec85815_4825_1_782 P f)

omit hf hc in
theorem ec85815_4825_1_934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_358 ec85815_4825_1_353) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_933 P f (ec85815_4825_1_202 P).2

omit hf hc in
theorem ec85815_4825_1_936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_4825_1_582) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_677 P f ec85815_4825_1_582 Bool.false (nat_lit 65535) (ec85815_4825_1_931 P f hf)

omit hf hc in
theorem ec85815_4825_1_937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_4825_1_490) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_490 Bool.false (nat_lit 65535) (ec85815_4825_1_934 P f)

omit hf hc in
theorem ec85815_4825_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_546 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_583 ec85815_4825_1_546) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_673 P f ec85815_4825_1_583 ec85815_4825_1_546 Bool.false Bool.true (ec85815_4825_1_936 P f hf)

omit hf hc in
theorem ec85815_4825_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_596 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_494 ec85815_4825_1_596) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_494 ec85815_4825_1_596 Bool.false Bool.false (ec85815_4825_1_937 P f)

omit hf hc in
theorem ec85815_4825_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_191 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_313 ec85815_4825_1_361) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_864 P f (ec85815_4825_1_774 P f)

omit hf hc in
theorem ec85815_4825_1_967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_313 ec85815_4825_1_361) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_966 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4825_1_191 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4825_1_127 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit hf hc in
theorem ec85815_4825_1_972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_4825_1_479) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_479 Bool.false (nat_lit 65535) (ec85815_4825_1_967 P f)

omit hf hc in
theorem ec85815_4825_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_613 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_482 ec85815_4825_1_613) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_482 ec85815_4825_1_613 Bool.false Bool.false (ec85815_4825_1_972 P f)

omit hf hc in
theorem ec85815_4825_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_515 ec85815_4825_1_525) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_856 P f (ec85815_4825_1_800 P f)

omit hf hc in
theorem ec85815_4825_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_192 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_328 ec85815_4825_1_307) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_813 P f (ec85815_4825_1_844 P f)

omit hf hc in
theorem ec85815_4825_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_328 ec85815_4825_1_307) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_988 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4825_1_192 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4825_1_134 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))

omit hf hc in
theorem ec85815_4825_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_186 P f) ec85815_4825_1_73) (Nat.add ec85815_4825_1_317 ec85815_4825_1_270) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_824 P f (ec85815_4825_1_910 P f)

omit hf hc in
theorem ec85815_4825_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4825_1_57 ec85815_4825_1_31)) (Nat.add ec85815_4825_1_284 ec85815_4825_1_288) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_893 P f (ec85815_4825_1_858 P f)

omit hf hc in
theorem ec85815_4825_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_141 P) ec85815_4825_1_73) (Nat.add ec85815_4825_1_293 ec85815_4825_1_270) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_865 P f (ec85815_4825_1_910 P f)

omit hf hc in
theorem ec85815_4825_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_197 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_186 P f) ec85815_4825_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_381 ec85815_4825_1_454) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_761 P f (ec85815_4825_1_1020 P f)

omit hf hc in
theorem ec85815_4825_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_381 ec85815_4825_1_454) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1074 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_4825_1_186 P f)).2.1 ((ec85815_4825_1_170 P f).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules f ec85815_4825_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_4825_1_326 P))))

omit hf hc in
theorem ec85815_4825_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4825_1_156 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_141 P) ec85815_4825_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_349 ec85815_4825_1_444) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_812 P f (ec85815_4825_1_1038 P f)

omit hf hc in
theorem ec85815_4825_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_349 ec85815_4825_1_444) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1085 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_4825_1_141 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_4825_1_6 P) ec85815_4825_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hf hc in
theorem ec85815_4825_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_499 ec85815_4825_1_469) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_916 P f (ec85815_4825_1_989 P f)

omit hf hc in
theorem ec85815_4825_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 654049179)) ec85815_4825_1_530) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_530 Bool.true (nat_lit 654049179) (ec85815_4825_1_1086 P f)

omit hf hc in
theorem ec85815_4825_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_482 ec85815_4825_1_613) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_974 P f (ec85815_4825_1_978 P f)

omit hf hc in
theorem ec85815_4825_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_583 ec85815_4825_1_546) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_947 P f hf (ec85815_4825_1_1075 P f)

omit hf hc in
theorem ec85815_4825_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_501 ec85815_4825_1_537) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_905 P f (ec85815_4825_1_1090 P f)

omit hf hc in
theorem ec85815_4825_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_494 ec85815_4825_1_596) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_948 P f (ec85815_4825_1_1087 P f)

omit hf hc in
theorem ec85815_4825_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_629 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_624 ec85815_4825_1_629) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_624 ec85815_4825_1_629 Bool.false Bool.false (ec85815_4825_1_1141 P f)

omit hf hc in
theorem ec85815_4825_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_512 ec85815_4825_1_504) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_840 P f hf (ec85815_4825_1_1113 P f)

omit hf hc in
theorem ec85815_4825_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_620 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_608 ec85815_4825_1_620) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_673 P f ec85815_4825_1_608 ec85815_4825_1_620 Bool.true Bool.true (ec85815_4825_1_1151 P f hf)

omit hf hc in
theorem ec85815_4825_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_538 ec85815_4825_1_611) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_748 P f (ec85815_4825_1_1135 P f)

omit hf hc in
theorem ec85815_4825_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_641 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_632 ec85815_4825_1_641) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_632 ec85815_4825_1_641 Bool.true Bool.true (ec85815_4825_1_1155 P f)

omit hf hc in
theorem ec85815_4825_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_507 ec85815_4825_1_626) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_867 P f (ec85815_4825_1_1122 P f hf)

omit hf hc in
theorem ec85815_4825_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_624 ec85815_4825_1_629) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1145 P f (ec85815_4825_1_1111 P f)

omit hf hc in
theorem ec85815_4825_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_632 ec85815_4825_1_641) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1160 P f (ec85815_4825_1_1164 P f hf)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_18

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_35 :
    Nat :=
  ec85815_5235_1_26 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_41 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5235_1_35

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_42 :
    Nat :=
  ec85815_5235_1_26 ec85815_5235_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_46 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_5235_1_41

omit hf hc in
theorem ec85815_5235_1_67 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_5235_1_58) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_5235_1_58 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
theorem ec85815_5235_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89

omit hf hc in
theorem ec85815_5235_1_100 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89

omit hf hc in
theorem ec85815_5235_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@LE.le.{0} Nat instLENat m (ec85815_5235_1_5 P i)) → @LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (ec85815_5235_1_468 P i)) (@Nat.cast.{0} Real Real.instNatCast m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (h : Not (@LE.le.{0} Nat instLENat m (ec85815_5235_1_5 P i))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe m (ec85815_5235_1_468 P i) h).1

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_3653_1_101 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27420_3653_1_98

omit hy in
@[reducible] noncomputable def ec27420_3653_1_168 :
    Nat :=
  Nat.add ec27420_3653_1_124 ec27420_3653_1_101

omit hy in
@[reducible] noncomputable def ec27420_3653_1_199 :
    Nat :=
  Nat.add ec27420_3653_1_137 ec27420_3653_1_168

omit hy in
@[reducible] noncomputable def ec27420_3653_1_201 :
    Nat :=
  ec27420_3653_1_3 ec27420_3653_1_199

omit hy in
@[reducible] noncomputable def ec27420_3653_1_207 :
    Nat :=
  Nat.add ec27420_3653_1_175 ec27420_3653_1_173

omit hy in
@[reducible] noncomputable def ec27420_3653_1_213 :
    Nat :=
  Nat.add ec27420_3653_1_169 ec27420_3653_1_207

omit hy in
@[reducible] noncomputable def ec27420_3653_1_214 :
    Nat :=
  Nat.add ec27420_3653_1_200 ec27420_3653_1_201

omit hy in
@[reducible] noncomputable def ec27420_3653_1_215 :
    Nat :=
  Nat.add ec27420_3653_1_185 ec27420_3653_1_203

omit hy in
@[reducible] noncomputable def ec27420_3653_1_221 :
    Nat :=
  Nat.add ec27420_3653_1_193 ec27420_3653_1_215

omit hy in
@[reducible] noncomputable def ec27420_3653_1_224 :
    Nat :=
  Nat.add ec27420_3653_1_211 ec27420_3653_1_213

omit hy in
@[reducible] noncomputable def ec27420_3653_1_229 :
    Nat :=
  Nat.add ec27420_3653_1_214 ec27420_3653_1_221

omit hy in
@[reducible] noncomputable def ec27420_3653_1_247 :
    Nat :=
  Nat.add ec27420_3653_1_224 ec27420_3653_1_229

omit hy in
theorem ec27420_3653_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_3653_1_10) (Nat.mul (nat_lit 256) ec27420_3653_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_242 P ec27420_3653_1_10 ec27420_3653_1_127 (nat_lit 256) (ec27420_3653_1_285 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


