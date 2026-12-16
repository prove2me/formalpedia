-- Prove2me | Definitions.hex_22.hex_ec.Def_OAIQ844VE418
-- name    : OAIQ844VE418
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:40:05.127228+00:00
-- url     : https://prove2.me/theorems/22ec4a10-0ac0-5069-8b2a-e4cbd54f7f05
-- title:
--   Definitions bundle OAIQ844VE418 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 252 declarations of OpenAI's Lean: 128 definitions and 124 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_269`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_270`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_289`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_299`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_303`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_304`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_309`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_317`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_333`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_357`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_361`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_376`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_378`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_380`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_381`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_384`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_386` and 88 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE410`, `OAIQ844VE411`, `OAIQ844VE412` and `OAIQ844VE413` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE422` and `OAIQ844VE426`.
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
import Definitions.hex_e2.hex_61.Def_OAIQ844VE410
import Definitions.hex_b8.hex_16.Def_OAIQ844VE411
import Definitions.hex_e7.hex_99.Def_OAIQ844VE412
import Definitions.hex_99.hex_2e.Def_OAIQ844VE413

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

@[reducible] noncomputable def ec85815_2805_1_196 :
    Nat :=
  ec85815_2805_1_194 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_201 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_2805_1_196

@[reducible] noncomputable def ec85815_2805_1_202 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_2805_1_197

@[reducible] noncomputable def ec85815_2805_1_205 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_2805_1_197

@[reducible] noncomputable def ec85815_2805_1_213 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_30

@[reducible] noncomputable def ec85815_2805_1_216 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1351025573232638)) ec85815_2805_1_205

@[reducible] noncomputable def ec85815_2805_1_217 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_62

@[reducible] noncomputable def ec85815_2805_1_220 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_2805_1_213

@[reducible] noncomputable def ec85815_2805_1_221 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_2805_1_214

@[reducible] noncomputable def ec85815_2805_1_224 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_77

@[reducible] noncomputable def ec85815_2805_1_227 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_85

@[reducible] noncomputable def ec85815_2805_1_228 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_85

@[reducible] noncomputable def ec85815_2805_1_233 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_94

@[reducible] noncomputable def ec85815_2805_1_235 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_98

@[reducible] noncomputable def ec85815_2805_1_240 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_100

@[reducible] noncomputable def ec85815_2805_1_245 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_112

@[reducible] noncomputable def ec85815_2805_1_264 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_145

@[reducible] noncomputable def ec85815_2805_1_266 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_24

@[reducible] noncomputable def ec85815_2805_1_269 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_149

@[reducible] noncomputable def ec85815_2805_1_270 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_2805_1_264

@[reducible] noncomputable def ec85815_2805_1_271 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_149

@[reducible] noncomputable def ec85815_2805_1_278 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_155

@[reducible] noncomputable def ec85815_2805_1_289 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_167

@[reducible] noncomputable def ec85815_2805_1_299 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_173

@[reducible] noncomputable def ec85815_2805_1_300 :
    Nat :=
  ec85815_2805_1_193 ec85815_2805_1_177

@[reducible] noncomputable def ec85815_2805_1_303 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_99

@[reducible] noncomputable def ec85815_2805_1_304 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_182

@[reducible] noncomputable def ec85815_2805_1_309 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_2805_1_304

@[reducible] noncomputable def ec85815_2805_1_311 :
    Nat :=
  ec85815_2805_1_194 ec85815_2805_1_187

@[reducible] noncomputable def ec85815_2805_1_317 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_2805_1_311

@[reducible] noncomputable def ec85815_2805_1_333 :
    Nat :=
  Nat.add ec85815_2805_1_201 ec85815_2805_1_220

@[reducible] noncomputable def ec85815_2805_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19679674367999)) ec85815_2805_1_333

@[reducible] noncomputable def ec85815_2805_1_357 :
    Nat :=
  Nat.add ec85815_2805_1_224 ec85815_2805_1_228

@[reducible] noncomputable def ec85815_2805_1_361 :
    Nat :=
  ec85815_2805_1_6 ec85815_2805_1_357

@[reducible] noncomputable def ec85815_2805_1_376 :
    Nat :=
  Nat.add ec85815_2805_1_227 ec85815_2805_1_245

@[reducible] noncomputable def ec85815_2805_1_378 :
    Nat :=
  Nat.add ec85815_2805_1_235 ec85815_2805_1_240

@[reducible] noncomputable def ec85815_2805_1_380 :
    Nat :=
  ec85815_2805_1_6 ec85815_2805_1_376

@[reducible] noncomputable def ec85815_2805_1_381 :
    Nat :=
  Nat.add ec85815_2805_1_221 ec85815_2805_1_270

@[reducible] noncomputable def ec85815_2805_1_384 :
    Nat :=
  Nat.add ec85815_2805_1_283 ec85815_2805_1_202

@[reducible] noncomputable def ec85815_2805_1_386 :
    Nat :=
  Nat.add ec85815_2805_1_217 ec85815_2805_1_271

@[reducible] noncomputable def ec85815_2805_1_389 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_237

@[reducible] noncomputable def ec85815_2805_1_390 :
    Nat :=
  ec85815_2805_1_12 ec85815_2805_1_386

@[reducible] noncomputable def ec85815_2805_1_391 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2315255807999)) ec85815_2805_1_381

@[reducible] noncomputable def ec85815_2805_1_395 :
    Nat :=
  Nat.add ec85815_2805_1_300 ec85815_2805_1_202

@[reducible] noncomputable def ec85815_2805_1_411 :
    Nat :=
  Nat.add ec85815_2805_1_269 ec85815_2805_1_278

@[reducible] noncomputable def ec85815_2805_1_412 :
    Nat :=
  ec85815_2805_1_12 ec85815_2805_1_411

@[reducible] noncomputable def ec85815_2805_1_422 :
    Nat :=
  Nat.add ec85815_2805_1_299 ec85815_2805_1_289

@[reducible] noncomputable def ec85815_2805_1_425 :
    Nat :=
  Nat.add ec85815_2805_1_303 ec85815_2805_1_298

@[reducible] noncomputable def ec85815_2805_1_426 :
    Nat :=
  ec85815_2805_1_19 ec85815_2805_1_425

@[reducible] noncomputable def ec85815_2805_1_430 :
    Nat :=
  ec85815_2805_1_4 ec85815_2805_1_428

@[reducible] noncomputable def ec85815_2805_1_448 :
    Nat :=
  Nat.add ec85815_2805_1_266 ec85815_2805_1_389

@[reducible] noncomputable def ec85815_2805_1_466 :
    Nat :=
  Nat.add ec85815_2805_1_422 ec85815_2805_1_216

@[reducible] noncomputable def ec85815_2805_1_468 :
    Nat :=
  Nat.add ec85815_2805_1_317 ec85815_2805_1_384

@[reducible] noncomputable def ec85815_2805_1_469 :
    Nat :=
  ec85815_2805_1_13 ec85815_2805_1_468

@[reducible] noncomputable def ec85815_2805_1_470 :
    Nat :=
  Nat.add ec85815_2805_1_309 ec85815_2805_1_395

@[reducible] noncomputable def ec85815_2805_1_472 :
    Nat :=
  ec85815_2805_1_12 ec85815_2805_1_470

@[reducible] noncomputable def ec85815_2805_1_494 :
    Nat :=
  Nat.add ec85815_2805_1_378 ec85815_2805_1_412

@[reducible] noncomputable def ec85815_2805_1_505 :
    Nat :=
  Nat.add ec85815_2805_1_361 ec85815_2805_1_472

@[reducible] noncomputable def ec85815_2805_1_507 :
    Nat :=
  Nat.add ec85815_2805_1_426 ec85815_2805_1_430

@[reducible] noncomputable def ec85815_2805_1_509 :
    Nat :=
  Nat.add ec85815_2805_1_390 ec85815_2805_1_469

@[reducible] noncomputable def ec85815_2805_1_514 :
    Nat :=
  Nat.add ec85815_2805_1_437 ec85815_2805_1_444

@[reducible] noncomputable def ec85815_2805_1_516 :
    Nat :=
  Nat.add ec85815_2805_1_341 ec85815_2805_1_494

@[reducible] noncomputable def ec85815_2805_1_527 :
    Nat :=
  Nat.add ec85815_2805_1_391 ec85815_2805_1_505

@[reducible] noncomputable def ec85815_2805_1_528 :
    Nat :=
  Nat.add ec85815_2805_1_450 ec85815_2805_1_491

@[reducible] noncomputable def ec85815_2805_1_529 :
    Nat :=
  Nat.add ec85815_2805_1_380 ec85815_2805_1_509

@[reducible] noncomputable def ec85815_2805_1_543 :
    Nat :=
  Nat.add ec85815_2805_1_466 ec85815_2805_1_516

@[reducible] noncomputable def ec85815_2805_1_561 :
    Nat :=
  Nat.add ec85815_2805_1_527 ec85815_2805_1_529

@[reducible] noncomputable def ec85815_2805_1_562 :
    Nat :=
  Nat.add ec85815_2805_1_534 ec85815_2805_1_526

@[reducible] noncomputable def ec85815_2805_1_593 :
    Nat :=
  Nat.add ec85815_2805_1_543 ec85815_2805_1_562

theorem ec85815_2805_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) ec85815_2805_1_67 ec85815_2805_1_202 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_124 f) ec85815_2805_1_67) (Nat.add ec85815_2805_1_283 ec85815_2805_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_576 P f (ec85815_2805_1_124 f) ec85815_2805_1_67 ec85815_2805_1_283 ec85815_2805_1_202 (ec85815_2805_1_629 P f)

theorem ec85815_2805_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_139 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_155 (ec85815_2805_1_139 P) (ec85815_2805_1_531 P f) (ec85815_2805_1_628 P f)

theorem ec85815_2805_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_148 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_149 (ec85815_2805_1_148 P) (ec85815_2805_1_522 P f) (ec85815_2805_1_637 P f)

theorem ec85815_2805_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_148 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_149 (ec85815_2805_1_148 P) (ec85815_2805_1_522 P f) (ec85815_2805_1_637 P f)

theorem ec85815_2805_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_139 P) ec85815_2805_1_278 → @Eq.{1} Real (ec85815_2805_1_148 P) (ec85815_2805_1_139 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_269 ec85815_2805_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_575 P f (ec85815_2805_1_148 P) (ec85815_2805_1_139 P) ec85815_2805_1_269 ec85815_2805_1_278 (ec85815_2805_1_643 P f)

theorem ec85815_2805_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_145 ec85815_2805_1_26 (ec85815_2805_1_519 P f) (ec85815_2805_1_642 P f)

theorem ec85815_2805_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) ec85815_2805_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_145 ec85815_2805_1_26 (ec85815_2805_1_519 P f) (ec85815_2805_1_642 P f)

theorem ec85815_2805_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_2805_1_26)) (Nat.mul (nat_lit 6) ec85815_2805_1_263) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_579 P f ec85815_2805_1_26 ec85815_2805_1_263 (nat_lit 6) (ec85815_2805_1_650 P f)

theorem ec85815_2805_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_2805_1_26) (Nat.mul (nat_lit 256) ec85815_2805_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_571 P f ec85815_2805_1_26 ec85815_2805_1_264 (nat_lit 256) (ec85815_2805_1_651 P f)

theorem ec85815_2805_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) ec85815_2805_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_134 ec85815_2805_1_25 (ec85815_2805_1_511 P f) (ec85815_2805_1_649 P f)

theorem ec85815_2805_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) ec85815_2805_1_25 ec85815_2805_1_258 → @Eq.{1} Real ec85815_2805_1_25 ec85815_2805_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_273 ec85815_2805_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_572 P f ec85815_2805_1_49 ec85815_2805_1_25 ec85815_2805_1_273 ec85815_2805_1_258 (ec85815_2805_1_653 P f)

theorem ec85815_2805_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) ec85815_2805_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_121 ec85815_2805_1_28 (ec85815_2805_1_504 P f) (ec85815_2805_1_655 P f)

theorem ec85815_2805_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_230 f) (ec85815_2805_1_207 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_299 ec85815_2805_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_575 P f (ec85815_2805_1_230 f) (ec85815_2805_1_207 f) ec85815_2805_1_299 ec85815_2805_1_289 (ec85815_2805_1_569 P f ec85815_2805_1_173 (ec85815_2805_1_230 f) (ec85815_2805_1_546 P f) (ec85815_2805_1_622 P f)) (ec85815_2805_1_568 P f ec85815_2805_1_167 (ec85815_2805_1_207 f) (ec85815_2805_1_541 P f) (ec85815_2805_1_623 P f))

theorem ec85815_2805_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_32 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_112 (ec85815_2805_1_32 P) (ec85815_2805_1_500 P f) (ec85815_2805_1_662 P f)

theorem ec85815_2805_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_25) ec85815_2805_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_2805_1_48 ec85815_2805_1_25)) (Nat.add ec85815_2805_1_259 ec85815_2805_1_260) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_2805_1_570 P f) ec85815_2805_1_48 ec85815_2805_1_25 ec85815_2805_1_259 ec85815_2805_1_260 (ec85815_2805_1_669 P f)

theorem ec85815_2805_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_253 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_100 (ec85815_2805_1_253 f) (ec85815_2805_1_471 P f) (ec85815_2805_1_672 P f)

theorem ec85815_2805_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_299 ec85815_2805_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_668 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec85815_2805_1_199 f) ec85815_2805_1_53).2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f) (Nat.add ec85815_2805_1_90 ec85815_2805_1_108) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_207 f) (nat_lit 0) (ec85815_2805_1_54 ec85815_2805_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_2805_1_313 f)) (ec85815_2805_1_316 f ec85815_2805_1_18 (ec85815_2805_1_207 f) (ec85815_2805_1_147 f) (ec85815_2805_1_315 f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_2805_1_313 f) ec85815_2805_1_90 ec85815_2805_1_108 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_2805_1_313 f) ec85815_2805_1_75 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_2805_1_313 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_124 f) (nat_lit 0) ec85815_2805_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_2805_1_313 f)) (ec85815_2805_1_312 f (nat_lit 1) (ec85815_2805_1_124 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_2805_1_486 f)) (ec85815_2805_1_163 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_2805_1_313 f) (ec85815_2805_1_137 f) (ec85815_2805_1_207 f) ec85815_2805_1_80 ec85815_2805_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_2805_1_313 f) (ec85815_2805_1_124 f) ec85815_2805_1_56 (nat_lit 10) (ec85815_2805_1_316 f (nat_lit 1) (ec85815_2805_1_124 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_2805_1_486 f))) (ec85815_2805_1_312 f ec85815_2805_1_18 (ec85815_2805_1_207 f) (ec85815_2805_1_147 f) (ec85815_2805_1_315 f)) (ec85815_2805_1_373 f)))))

theorem ec85815_2805_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_203 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_98 (ec85815_2805_1_203 f) (ec85815_2805_1_417 P f) (ec85815_2805_1_680 P f)

theorem ec85815_2805_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_216 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_422 ec85815_2805_1_216) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_422 ec85815_2805_1_216 Bool.false Bool.true (ec85815_2805_1_682 P f)

theorem ec85815_2805_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_94 ec85815_2805_1_27 (ec85815_2805_1_401 P f) (ec85815_2805_1_688 P f)

theorem ec85815_2805_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_253 f) ec85815_2805_1_240 → @LT.lt.{0} Real Real.instLT (ec85815_2805_1_203 f) (ec85815_2805_1_253 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_235 ec85815_2805_1_240) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_573 P f (ec85815_2805_1_203 f) (ec85815_2805_1_253 f) ec85815_2805_1_235 ec85815_2805_1_240 (ec85815_2805_1_690 P f)

theorem ec85815_2805_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_85 (ec85815_2805_1_64 P) (ec85815_2805_1_364 f) (ec85815_2805_1_695 P f)

theorem ec85815_2805_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_85 (ec85815_2805_1_64 P) (ec85815_2805_1_364 f) (ec85815_2805_1_695 P f)

theorem ec85815_2805_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_77 ec85815_2805_1_151 (ec85815_2805_1_286 f) (ec85815_2805_1_702 P f)

theorem ec85815_2805_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) ec85815_2805_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_77 ec85815_2805_1_151 (ec85815_2805_1_286 f) (ec85815_2805_1_702 P f)

theorem ec85815_2805_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_32 P) ec85815_2805_1_245 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_64 P) (ec85815_2805_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_227 ec85815_2805_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_574 P f (ec85815_2805_1_64 P) (ec85815_2805_1_32 P) ec85815_2805_1_227 ec85815_2805_1_245 (ec85815_2805_1_703 P f)

theorem ec85815_2805_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_2 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_62 (ec85815_2805_1_2 f) (ec85815_2805_1_247 f) (ec85815_2805_1_712 P f)

theorem ec85815_2805_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (ec85815_2805_1_2 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_62 (ec85815_2805_1_2 f) (ec85815_2805_1_247 f) (ec85815_2805_1_712 P f)

theorem ec85815_2805_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_64 P) ec85815_2805_1_228 → @LE.le.{0} Real Real.instLE ec85815_2805_1_151 (ec85815_2805_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_224 ec85815_2805_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_574 P f ec85815_2805_1_151 (ec85815_2805_1_64 P) ec85815_2805_1_224 ec85815_2805_1_228 (ec85815_2805_1_711 P f)

theorem ec85815_2805_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_30 ec85815_2805_1_122 (ec85815_2805_1_176 f) (ec85815_2805_1_715 P f)

theorem ec85815_2805_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) ec85815_2805_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_190 ec85815_2805_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_568 P f ec85815_2805_1_30 ec85815_2805_1_122 (ec85815_2805_1_176 f) (ec85815_2805_1_715 P f)

theorem ec85815_2805_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (ec85815_2805_1_148 P) ec85815_2805_1_271 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_2 f) (ec85815_2805_1_148 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_217 ec85815_2805_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_574 P f (ec85815_2805_1_2 f) (ec85815_2805_1_148 P) ec85815_2805_1_217 ec85815_2805_1_271 (ec85815_2805_1_716 P f)

theorem ec85815_2805_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_2805_1_148 P) (ec85815_2805_1_139 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_269 ec85815_2805_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_648 P f (ec85815_2805_1_636 P f)

theorem ec85815_2805_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_269 ec85815_2805_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_732 P f (ec85815_2805_1_143 P)

theorem ec85815_2805_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_117 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 ec85815_2805_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f ec85815_2805_1_3 (ec85815_2805_1_117 f) ec85815_2805_1_87 (ec85815_2805_1_724 P f)

theorem ec85815_2805_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_2805_1_122) (Nat.mul (nat_lit 100) ec85815_2805_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_571 P f ec85815_2805_1_122 ec85815_2805_1_213 (nat_lit 100) (ec85815_2805_1_726 P f)

theorem ec85815_2805_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_2805_1_122)) (Nat.mul (nat_lit 594) ec85815_2805_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_579 P f ec85815_2805_1_122 ec85815_2805_1_214 (nat_lit 594) (ec85815_2805_1_725 P f)

theorem ec85815_2805_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) ec85815_2805_1_28 ec85815_2805_1_252 → @Eq.{1} Real ec85815_2805_1_28 ec85815_2805_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_214 ec85815_2805_1_252) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_572 P f ec85815_2805_1_122 ec85815_2805_1_28 ec85815_2805_1_214 ec85815_2805_1_252 (ec85815_2805_1_725 P f)

theorem ec85815_2805_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 6553599)) ec85815_2805_1_411) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_411 Bool.false (nat_lit 6553599) (ec85815_2805_1_733 P f)

theorem ec85815_2805_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_190 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_569 P f (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20022506820730976)) (ec85815_2805_1_736 P f)

theorem ec85815_2805_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) ec85815_2805_1_47 ec85815_2805_1_270 → @LE.le.{0} Real Real.instLE ec85815_2805_1_136 ec85815_2805_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_221 ec85815_2805_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_574 P f ec85815_2805_1_136 ec85815_2805_1_47 ec85815_2805_1_221 ec85815_2805_1_270 (ec85815_2805_1_738 P f)

theorem ec85815_2805_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_2805_1_52)) (Nat.mul (nat_lit 69) ec85815_2805_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_579 P f ec85815_2805_1_52 ec85815_2805_1_196 (nat_lit 69) (ec85815_2805_1_741 P f)

theorem ec85815_2805_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_2805_1_52) (Nat.mul (nat_lit 1048576) ec85815_2805_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_571 P f ec85815_2805_1_52 ec85815_2805_1_197 (nat_lit 1048576) (ec85815_2805_1_742 P f)

theorem ec85815_2805_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add (nat_lit 0) ec85815_2805_1_197) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_573 P f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_52 (nat_lit 0) ec85815_2805_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_2805_1_570 P f)) (ec85815_2805_1_742 P f)

theorem ec85815_2805_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add (nat_lit 0) ec85815_2805_1_197) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_754 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec85815_2805_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) ec85815_2805_1_140 ec85815_2805_1_220 → @LT.lt.{0} Real Real.instLT ec85815_2805_1_69 ec85815_2805_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_201 ec85815_2805_1_220) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_573 P f ec85815_2805_1_69 ec85815_2805_1_140 ec85815_2805_1_201 ec85815_2805_1_220 (ec85815_2805_1_748 P f)

theorem ec85815_2805_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 1351025573232638)) ec85815_2805_1_205) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_205 Bool.true (nat_lit 1351025573232638) (ec85815_2805_1_755 P f)

theorem ec85815_2805_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_2805_1_25 ec85815_2805_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_273 ec85815_2805_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_659 P f (ec85815_2805_1_656 P f)

theorem ec85815_2805_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_273 ec85815_2805_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_765 P f ec85815_2805_1_68

theorem ec85815_2805_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 98784247807999)) ec85815_2805_1_406) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_406 Bool.false (nat_lit 98784247807999) (ec85815_2805_1_766 P f)

theorem ec85815_2805_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_2805_1_48 ec85815_2805_1_25)) (Nat.add ec85815_2805_1_259 ec85815_2805_1_260) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_674 P f (ec85815_2805_1_657 P f)

theorem ec85815_2805_1_777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_116 P) ec85815_2805_1_67) (Nat.add ec85815_2805_1_300 ec85815_2805_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_576 P f (ec85815_2805_1_116 P) ec85815_2805_1_67 ec85815_2805_1_300 ec85815_2805_1_202 (ec85815_2805_1_568 P f ec85815_2805_1_177 (ec85815_2805_1_116 P) (ec85815_2805_1_550 P f) (ec85815_2805_1_620 P f)) (ec85815_2805_1_749 P f)

theorem ec85815_2805_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) ec85815_2805_1_27 ec85815_2805_1_231 → @Eq.{1} Real ec85815_2805_1_27 ec85815_2805_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_403 ec85815_2805_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_572 P f ec85815_2805_1_84 ec85815_2805_1_27 ec85815_2805_1_403 ec85815_2805_1_231 (ec85815_2805_1_776 P f)

theorem ec85815_2805_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_2805_1_2 f) (ec85815_2805_1_148 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_217 ec85815_2805_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_727 P f (ec85815_2805_1_644 P f)

theorem ec85815_2805_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_217 ec85815_2805_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_785 P f (ec85815_2805_1_340 P f hf)

theorem ec85815_2805_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_124 f) ec85815_2805_1_67) (Nat.add ec85815_2805_1_283 ec85815_2805_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_635 P f (ec85815_2805_1_749 P f)

theorem ec85815_2805_1_795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 6553599)) ec85815_2805_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_578 P f ec85815_2805_1_386 Bool.false (nat_lit 6553599) (ec85815_2805_1_786 P f hf)

theorem ec85815_2805_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_2805_1_203 f) (ec85815_2805_1_253 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_235 ec85815_2805_1_240) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_698 P f (ec85815_2805_1_679 P f)

theorem ec85815_2805_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_469 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_390 ec85815_2805_1_469) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_577 P f ec85815_2805_1_390 ec85815_2805_1_469 Bool.false Bool.true (ec85815_2805_1_795 P f hf)

theorem ec85815_2805_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_2805_1_64 P) (ec85815_2805_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_227 ec85815_2805_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_714 P f (ec85815_2805_1_671 P f)

theorem ec85815_2805_1_806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_2805_1_142 P) (ec85815_2805_1_154 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_309 ec85815_2805_1_395) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_573 P f (ec85815_2805_1_142 P) (ec85815_2805_1_154 P) ec85815_2805_1_309 ec85815_2805_1_395 (ec85815_2805_1_579 P f (ec85815_2805_1_131 P) ec85815_2805_1_304 (nat_lit 65536) (ec85815_2805_1_569 P f ec85815_2805_1_182 (ec85815_2805_1_131 P) (ec85815_2805_1_555 P f) (ec85815_2805_1_618 P f))) (ec85815_2805_1_777 P f)

theorem ec85815_2805_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_309 ec85815_2805_1_395) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_806 P f (ec85815_2805_1_172 P)

theorem ec85815_2805_1_808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 6553599)) ec85815_2805_1_470) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_470 Bool.true (nat_lit 6553599) (ec85815_2805_1_807 P f)

theorem ec85815_2805_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE ec85815_2805_1_136 ec85815_2805_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_221 ec85815_2805_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_745 P f (ec85815_2805_1_654 P f)

theorem ec85815_2805_1_810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_221 ec85815_2805_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_809 P f ec85815_2805_1_93

theorem ec85815_2805_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_227 ec85815_2805_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_805 P f (ec85815_2805_1_590 P)

theorem ec85815_2805_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_2805_1_28 ec85815_2805_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_214 ec85815_2805_1_252) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_739 P f (ec85815_2805_1_664 P f)

theorem ec85815_2805_1_814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_214 ec85815_2805_1_252) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_813 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec85815_2805_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 2315255807999)) ec85815_2805_1_381) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_381 Bool.false (nat_lit 2315255807999) (ec85815_2805_1_810 P f)

theorem ec85815_2805_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 98784247807999)) ec85815_2805_1_376) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_376 Bool.false (nat_lit 98784247807999) (ec85815_2805_1_811 P f)

theorem ec85815_2805_1_821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 592705486847999)) ec85815_2805_1_366) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_366 Bool.false (nat_lit 592705486847999) (ec85815_2805_1_814 P f)

theorem ec85815_2805_1_822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_133 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_124 f) ec85815_2805_1_67) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_317 ec85815_2805_1_384) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_573 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_133 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_124 f) ec85815_2805_1_67) ec85815_2805_1_317 ec85815_2805_1_384 (ec85815_2805_1_579 P f (ec85815_2805_1_133 f) ec85815_2805_1_311 (nat_lit 65536) (ec85815_2805_1_569 P f ec85815_2805_1_187 (ec85815_2805_1_133 f) (ec85815_2805_1_558 P f) (ec85815_2805_1_566 P f))) (ec85815_2805_1_794 P f)

theorem ec85815_2805_1_823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_317 ec85815_2805_1_384) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_822 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_2805_1_124 f)).2.1 (ec85815_2805_1_163 f))

theorem ec85815_2805_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_505 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_391 ec85815_2805_1_505) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_391 ec85815_2805_1_505 Bool.false Bool.true (ec85815_2805_1_819 P f)

theorem ec85815_2805_1_826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_509 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_380 ec85815_2805_1_509) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_380 ec85815_2805_1_509 Bool.false Bool.true (ec85815_2805_1_820 P f)

theorem ec85815_2805_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_372 ec85815_2805_1_409) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_372 ec85815_2805_1_409 Bool.false Bool.false (ec85815_2805_1_821 P f)

theorem ec85815_2805_1_829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 9)) ec85815_2805_1_468) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_468 Bool.true (nat_lit 9) (ec85815_2805_1_823 P f)

theorem ec85815_2805_1_836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE ec85815_2805_1_151 (ec85815_2805_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_224 ec85815_2805_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_718 P f (ec85815_2805_1_704 P f)

theorem ec85815_2805_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_224 ec85815_2805_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_836 P f (ec85815_2805_1_589 P)

theorem ec85815_2805_1_846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 98784247807999)) ec85815_2805_1_357) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_357 Bool.false (nat_lit 98784247807999) (ec85815_2805_1_840 P f)

theorem ec85815_2805_1_850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_472 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_361 ec85815_2805_1_472) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_361 ec85815_2805_1_472 Bool.false Bool.true (ec85815_2805_1_846 P f)

theorem ec85815_2805_1_854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_422 ec85815_2805_1_216) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_693 P f (ec85815_2805_1_758 P f)

theorem ec85815_2805_1_855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_466 ec85815_2805_1_516) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_466 ec85815_2805_1_516 Bool.true Bool.true (ec85815_2805_1_854 P f)

theorem ec85815_2805_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_139 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_150 (ec85815_2805_1_139 P) (ec85815_2805_1_537 P f C) (ec85815_2805_1_853 P f C)

theorem ec85815_2805_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_148 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_146 (ec85815_2805_1_148 P) (ec85815_2805_1_533 P f C) (ec85815_2805_1_862 P f C)

theorem ec85815_2805_1_870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT ec85815_2805_1_69 ec85815_2805_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_201 ec85815_2805_1_220) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_756 P f (ec85815_2805_1_737 P f)

theorem ec85815_2805_1_871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_201 ec85815_2805_1_220) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_870 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec85815_2805_1_874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 19679674367999)) ec85815_2805_1_333) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_333 Bool.true (nat_lit 19679674367999) (ec85815_2805_1_871 P f)

theorem ec85815_2805_1_875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_139 P) ec85815_2805_1_325 → @Eq.{1} Real (ec85815_2805_1_148 P) (ec85815_2805_1_139 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_322 ec85815_2805_1_325) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_612 P f C (ec85815_2805_1_148 P) (ec85815_2805_1_139 P) ec85815_2805_1_322 ec85815_2805_1_325 (ec85815_2805_1_867 P f C)

theorem ec85815_2805_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_2805_1_27 ec85815_2805_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_403 ec85815_2805_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_778 P f (ec85815_2805_1_697 P f)

theorem ec85815_2805_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_403 ec85815_2805_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_879 P f ec85815_2805_1_91

theorem ec85815_2805_1_882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_494 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_341 ec85815_2805_1_494) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_341 ec85815_2805_1_494 Bool.true Bool.true (ec85815_2805_1_874 P f)

theorem ec85815_2805_1_883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.mul (Nat.succ (nat_lit 98784247807999)) ec85815_2805_1_447) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_578 P f ec85815_2805_1_447 Bool.false (nat_lit 98784247807999) (ec85815_2805_1_880 P f)

theorem ec85815_2805_1_889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_450 ec85815_2805_1_491) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_450 ec85815_2805_1_491 Bool.false Bool.false (ec85815_2805_1_883 P f)

theorem ec85815_2805_1_895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_113 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_106 (ec85815_2805_1_113 P) (ec85815_2805_1_503 P f C) (ec85815_2805_1_888 P f C)

theorem ec85815_2805_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_132 P) ec85815_2805_1_305 → @Eq.{1} Real (ec85815_2805_1_132 P) (ec85815_2805_1_113 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_314 ec85815_2805_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (ec85815_2805_1_113 P) (ec85815_2805_1_132 P) ec85815_2805_1_314 ec85815_2805_1_305 (ec85815_2805_1_895 P f C)

theorem ec85815_2805_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_101 (ec85815_2805_1_132 P) (ec85815_2805_1_495 P f C) (ec85815_2805_1_894 P f C)

theorem ec85815_2805_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_99 (ec85815_2805_1_153 P) (ec85815_2805_1_478 P f C) (ec85815_2805_1_901 P f C)

theorem ec85815_2805_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_159 P) ec85815_2805_1_298 → @Eq.{1} Real (ec85815_2805_1_159 P) (ec85815_2805_1_153 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_303 ec85815_2805_1_298) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (ec85815_2805_1_153 P) (ec85815_2805_1_159 P) ec85815_2805_1_303 ec85815_2805_1_298 (ec85815_2805_1_906 P f C)

theorem ec85815_2805_1_911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_159 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_96 (ec85815_2805_1_159 P) (ec85815_2805_1_442 P f C) (ec85815_2805_1_907 P f C)

theorem ec85815_2805_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_372 ec85815_2805_1_409) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_828 P f (ec85815_2805_1_770 P f)

theorem ec85815_2805_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_390 ec85815_2805_1_469) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_799 P f hf (ec85815_2805_1_829 P f)

theorem ec85815_2805_1_970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_361 ec85815_2805_1_472) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_850 P f (ec85815_2805_1_808 P f)

theorem ec85815_2805_1_995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_148 P) (ec85815_2805_1_139 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_322 ec85815_2805_1_325) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_875 P f C (ec85815_2805_1_860 P f C)

theorem ec85815_2805_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_322 ec85815_2805_1_325) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_995 P f C (ec85815_2805_1_143 P)

theorem ec85815_2805_1_999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 429496729272319)) ec85815_2805_1_440) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_440 Bool.false (nat_lit 429496729272319) (ec85815_2805_1_996 P f C)

theorem ec85815_2805_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_437 ec85815_2805_1_444) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_437 ec85815_2805_1_444 Bool.false Bool.false (ec85815_2805_1_1010 P f C)

theorem ec85815_2805_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_132 P) (ec85815_2805_1_113 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_314 ec85815_2805_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_899 P f C (ec85815_2805_1_900 P f C)

theorem ec85815_2805_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_314 ec85815_2805_1_305) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1016 P f C (ec85815_2805_1_115 P).2

theorem ec85815_2805_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_2805_1_428) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_428 Bool.false (nat_lit 65535) (ec85815_2805_1_1017 P f C)

theorem ec85815_2805_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_380 ec85815_2805_1_509) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_826 P f (ec85815_2805_1_959 P f hf)

theorem ec85815_2805_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_159 P) (ec85815_2805_1_153 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_303 ec85815_2805_1_298) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_909 P f C (ec85815_2805_1_911 P f C)

theorem ec85815_2805_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_303 ec85815_2805_1_298) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1021 P f C (ec85815_2805_1_157 P).2

theorem ec85815_2805_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 8589934591)) ec85815_2805_1_425) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_425 Bool.false (nat_lit 8589934591) (ec85815_2805_1_1022 P f C)

theorem ec85815_2805_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_426 ec85815_2805_1_430) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_426 ec85815_2805_1_430 Bool.false Bool.false (ec85815_2805_1_1024 P f C)

theorem ec85815_2805_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_450 ec85815_2805_1_491) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_889 P f (ec85815_2805_1_945 P f)

theorem ec85815_2805_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_391 ec85815_2805_1_505) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_825 P f (ec85815_2805_1_970 P f)

theorem ec85815_2805_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) ec85815_2805_1_529 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_527 ec85815_2805_1_529) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f ec85815_2805_1_527 ec85815_2805_1_529 Bool.true Bool.true (ec85815_2805_1_1027 P f)

theorem ec85815_2805_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_437 ec85815_2805_1_444) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1012 P f C (ec85815_2805_1_999 P f C)

theorem ec85815_2805_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_426 ec85815_2805_1_430) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1025 P f C (ec85815_2805_1_1018 P f C)

theorem ec85815_2805_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_514 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_507 ec85815_2805_1_514) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_507 ec85815_2805_1_514 Bool.false Bool.false (ec85815_2805_1_1069 P f C)

theorem ec85815_2805_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_527 ec85815_2805_1_529) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_1028 P f (ec85815_2805_1_1020 P f hf)

theorem ec85815_2805_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_577 P f

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec98142_758_1_111 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_26

@[reducible] noncomputable def ec98142_758_1_118 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_41

@[reducible] noncomputable def ec98142_758_1_124 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_46

@[reducible] noncomputable def ec98142_758_1_126 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_47

@[reducible] noncomputable def ec98142_758_1_130 :
    Nat :=
  Nat.mul (nat_lit 256) ec98142_758_1_126

@[reducible] noncomputable def ec98142_758_1_131 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_48

@[reducible] noncomputable def ec98142_758_1_133 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_51

@[reducible] noncomputable def ec98142_758_1_135 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_57

@[reducible] noncomputable def ec98142_758_1_140 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_64

@[reducible] noncomputable def ec98142_758_1_142 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_65

@[reducible] noncomputable def ec98142_758_1_144 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_69

@[reducible] noncomputable def ec98142_758_1_146 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_72

@[reducible] noncomputable def ec98142_758_1_148 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_73

@[reducible] noncomputable def ec98142_758_1_151 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_80

@[reducible] noncomputable def ec98142_758_1_152 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_83

@[reducible] noncomputable def ec98142_758_1_154 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_87

@[reducible] noncomputable def ec98142_758_1_156 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_88

@[reducible] noncomputable def ec98142_758_1_158 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_92

@[reducible] noncomputable def ec98142_758_1_164 :
    Nat :=
  Nat.add ec98142_758_1_100 ec98142_758_1_118

@[reducible] noncomputable def ec98142_758_1_165 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 60397976063)) ec98142_758_1_164

@[reducible] noncomputable def ec98142_758_1_169 :
    Nat :=
  Nat.add ec98142_758_1_113 ec98142_758_1_130

@[reducible] noncomputable def ec98142_758_1_171 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 235929593)) ec98142_758_1_169

@[reducible] noncomputable def ec98142_758_1_172 :
    Nat :=
  Nat.add ec98142_758_1_128 ec98142_758_1_124

@[reducible] noncomputable def ec98142_758_1_173 :
    Nat :=
  ec98142_758_1_8 ec98142_758_1_172

@[reducible] noncomputable def ec98142_758_1_175 :
    Nat :=
  Nat.add ec98142_758_1_137 ec98142_758_1_131

@[reducible] noncomputable def ec98142_758_1_176 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 33554431)) ec98142_758_1_175

@[reducible] noncomputable def ec98142_758_1_177 :
    Nat :=
  Nat.add ec98142_758_1_112 ec98142_758_1_156

@[reducible] noncomputable def ec98142_758_1_182 :
    Nat :=
  ec98142_758_1_8 ec98142_758_1_177

@[reducible] noncomputable def ec98142_758_1_183 :
    Nat :=
  Nat.add ec98142_758_1_136 ec98142_758_1_144

@[reducible] noncomputable def ec98142_758_1_187 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_183

@[reducible] noncomputable def ec98142_758_1_189 :
    Nat :=
  Nat.add ec98142_758_1_150 ec98142_758_1_140

@[reducible] noncomputable def ec98142_758_1_191 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_189

@[reducible] noncomputable def ec98142_758_1_192 :
    Nat :=
  Nat.add ec98142_758_1_159 ec98142_758_1_133

@[reducible] noncomputable def ec98142_758_1_193 :
    Nat :=
  Nat.add ec98142_758_1_146 ec98142_758_1_148

@[reducible] noncomputable def ec98142_758_1_194 :
    Nat :=
  Nat.add ec98142_758_1_152 ec98142_758_1_142

@[reducible] noncomputable def ec98142_758_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10066329599)) ec98142_758_1_192

@[reducible] noncomputable def ec98142_758_1_196 :
    Nat :=
  Nat.add ec98142_758_1_145 ec98142_758_1_158

@[reducible] noncomputable def ec98142_758_1_197 :
    Nat :=
  Nat.add ec98142_758_1_153 ec98142_758_1_154

@[reducible] noncomputable def ec98142_758_1_198 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_196

@[reducible] noncomputable def ec98142_758_1_200 :
    Nat :=
  Nat.add ec98142_758_1_170 ec98142_758_1_111

@[reducible] noncomputable def ec98142_758_1_201 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_197

@[reducible] noncomputable def ec98142_758_1_203 :
    Nat :=
  ec98142_758_1_8 ec98142_758_1_200

@[reducible] noncomputable def ec98142_758_1_204 :
    Nat :=
  Nat.add ec98142_758_1_157 ec98142_758_1_158

@[reducible] noncomputable def ec98142_758_1_205 :
    Nat :=
  ec98142_758_1_8 ec98142_758_1_204

@[reducible] noncomputable def ec98142_758_1_207 :
    Nat :=
  Nat.add ec98142_758_1_184 ec98142_758_1_135

@[reducible] noncomputable def ec98142_758_1_208 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_207

@[reducible] noncomputable def ec98142_758_1_211 :
    Nat :=
  Nat.add ec98142_758_1_143 ec98142_758_1_193

@[reducible] noncomputable def ec98142_758_1_212 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_211

@[reducible] noncomputable def ec98142_758_1_213 :
    Nat :=
  Nat.add ec98142_758_1_147 ec98142_758_1_194

@[reducible] noncomputable def ec98142_758_1_214 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_213

@[reducible] noncomputable def ec98142_758_1_216 :
    Nat :=
  Nat.add ec98142_758_1_203 ec98142_758_1_165

@[reducible] noncomputable def ec98142_758_1_217 :
    Nat :=
  Nat.add ec98142_758_1_188 ec98142_758_1_182

@[reducible] noncomputable def ec98142_758_1_220 :
    Nat :=
  Nat.add ec98142_758_1_171 ec98142_758_1_205

@[reducible] noncomputable def ec98142_758_1_221 :
    Nat :=
  Nat.add ec98142_758_1_195 ec98142_758_1_187

@[reducible] noncomputable def ec98142_758_1_225 :
    Nat :=
  Nat.add ec98142_758_1_173 ec98142_758_1_220

@[reducible] noncomputable def ec98142_758_1_226 :
    Nat :=
  Nat.add ec98142_758_1_201 ec98142_758_1_217

@[reducible] noncomputable def ec98142_758_1_227 :
    Nat :=
  Nat.add ec98142_758_1_214 ec98142_758_1_212

@[reducible] noncomputable def ec98142_758_1_230 :
    Nat :=
  Nat.add ec98142_758_1_208 ec98142_758_1_227

@[reducible] noncomputable def ec98142_758_1_231 :
    Nat :=
  Nat.add ec98142_758_1_216 ec98142_758_1_225

theorem ec98142_758_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add ec98142_758_1_216 ec98142_758_1_225) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_267 P r ec98142_758_1_216 ec98142_758_1_225 Bool.false Bool.false (ec98142_758_1_267 P r ec98142_758_1_203 ec98142_758_1_165 Bool.false Bool.false (ec98142_758_1_274 P r ec98142_758_1_200 Bool.false (nat_lit 10066329343) (ec98142_758_1_272 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98142_758_1_31 ec98142_758_1_14) ec98142_758_1_17 ec98142_758_1_170 ec98142_758_1_111 (ec98142_758_1_265 P r ec98142_758_1_31 ec98142_758_1_14 ec98142_758_1_119 ec98142_758_1_123 (ec98142_758_1_273 P r ec98142_758_1_19 ec98142_758_1_117 (nat_lit 6) (ec98142_758_1_260 P r ec98142_758_1_41 ec98142_758_1_19 (ec98142_758_1_149 P) (ec98142_758_1_291 P r))) (ec98142_758_1_260 P r ec98142_758_1_46 ec98142_758_1_14 (ec98142_758_1_166 P) (ec98142_758_1_289 P r))) (ec98142_758_1_263 P r ec98142_758_1_26 ec98142_758_1_17 ec98142_758_1_86 (ec98142_758_1_294 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))) (ec98142_758_1_274 P r ec98142_758_1_164 Bool.false (nat_lit 60397976063) (ec98142_758_1_272 P r ec98142_758_1_56 ec98142_758_1_19 ec98142_758_1_100 ec98142_758_1_118 (ec98142_758_1_296 P r) (ec98142_758_1_263 P r ec98142_758_1_41 ec98142_758_1_19 (ec98142_758_1_149 P) (ec98142_758_1_291 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))) (ec98142_758_1_267 P r ec98142_758_1_173 ec98142_758_1_220 Bool.false Bool.false (ec98142_758_1_274 P r ec98142_758_1_172 Bool.false (nat_lit 10066329343) (ec98142_758_1_272 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec98142_758_1_18) ec98142_758_1_14 ec98142_758_1_128 ec98142_758_1_124 (ec98142_758_1_273 P r ec98142_758_1_18 ec98142_758_1_127 (nat_lit 6) (ec98142_758_1_260 P r ec98142_758_1_47 ec98142_758_1_18 (ec98142_758_1_174 P) (ec98142_758_1_288 P r))) (ec98142_758_1_263 P r ec98142_758_1_46 ec98142_758_1_14 (ec98142_758_1_166 P) (ec98142_758_1_289 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))) (ec98142_758_1_267 P r ec98142_758_1_171 ec98142_758_1_205 Bool.false Bool.false (ec98142_758_1_274 P r ec98142_758_1_169 Bool.false (nat_lit 235929593) (ec98142_758_1_268 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec98142_758_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec98142_758_1_18) ec98142_758_1_113 ec98142_758_1_130 (ec98142_758_1_273 P r ec98142_758_1_56 ec98142_758_1_100 (nat_lit 594) (ec98142_758_1_296 P r)) (ec98142_758_1_266 P r ec98142_758_1_18 ec98142_758_1_126 (nat_lit 256) (ec98142_758_1_263 P r ec98142_758_1_47 ec98142_758_1_18 (ec98142_758_1_174 P) (ec98142_758_1_288 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)) (ec98142_758_1_274 P r ec98142_758_1_204 Bool.false (nat_lit 10066329343) (ec98142_758_1_268 P r ec98142_758_1_68 (ec98142_758_1_36 P) ec98142_758_1_157 ec98142_758_1_158 (ec98142_758_1_260 P r ec98142_758_1_88 ec98142_758_1_68 (ec98142_758_1_257 P r) (ec98142_758_1_275 P r)) (ec98142_758_1_276 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec98142_758_1_66 (ec98142_758_1_23 P) (ec98142_758_1_70 P) ec98142_758_1_235)))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


