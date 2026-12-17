-- Prove2me | Definitions.hex_b6.hex_13.Def_OAIQ844VE531
-- name    : OAIQ844VE531
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:18:44.575642+00:00
-- url     : https://prove2.me/theorems/b6138e9f-9282-5c84-9cf6-6866413d6504
-- title:
--   Definitions bundle OAIQ844VE531 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 196 declarations of OpenAI's Lean: 67 definitions and 129 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_333`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_335`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_339`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_344`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_351`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_361`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_370`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_373`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_375`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_380`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_403`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_404`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_409`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_410`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_412`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_420`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_421`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_431`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_437`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_450`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_451`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_456`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_461`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_468`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_471`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_474`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_475`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_479`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_481`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_487`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_488`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_494`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_523`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_526` and 27 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE520` and `OAIQ844VE521` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE543`, `OAIQ844VE544`, `OAIQ844VE545`, `OAIQ844VE546`, `OAIQ844VE547` and `OAIQ844VE553`.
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
import Definitions.hex_6f.hex_7b.Def_OAIQ844VE520
import Definitions.hex_8e.hex_4d.Def_OAIQ844VE521

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_6426_1_333 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_335 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_339 :
    Nat :=
  ec85815_6426_1_335 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_341 :
    Nat :=
  ec85815_6426_1_333 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_344 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_6426_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_346 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_347 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_6426_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_351 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_6426_1_339

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_355 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_50

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_358 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1705650599776)) ec85815_6426_1_344

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_361 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_370 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_373 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_6426_1_370

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_375 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_380 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_183

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_403 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_404 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_409 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_410 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_412 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_6426_1_410

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_420 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_262

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_421 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_262

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_431 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_437 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_450 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_290

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_451 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_6426_1_437

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_456 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_290

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_460 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_301

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_461 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_301

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_468 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_471 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_474 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_313

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_475 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_313

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_479 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_316

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_481 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_316

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_487 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_488 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_494 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_6426_1_488

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_523 :
    Nat :=
  Nat.add ec85815_6426_1_355 ec85815_6426_1_361

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_526 :
    Nat :=
  Nat.add ec85815_6426_1_351 ec85815_6426_1_373

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_532 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24816833132)) ec85815_6426_1_526

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_572 :
    Nat :=
  Nat.add ec85815_6426_1_380 ec85815_6426_1_409

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_577 :
    Nat :=
  Nat.add ec85815_6426_1_456 ec85815_6426_1_347

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_581 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 125829075199)) ec85815_6426_1_572

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_585 :
    Nat :=
  Nat.add ec85815_6426_1_471 ec85815_6426_1_346

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_593 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_585

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_597 :
    Nat :=
  Nat.add ec85815_6426_1_412 ec85815_6426_1_403

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_602 :
    Nat :=
  Nat.add ec85815_6426_1_404 ec85815_6426_1_421

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_604 :
    Nat :=
  ec85815_6426_1_7 ec85815_6426_1_597

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_606 :
    Nat :=
  ec85815_6426_1_7 ec85815_6426_1_602

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_609 :
    Nat :=
  Nat.add ec85815_6426_1_479 ec85815_6426_1_375

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_611 :
    Nat :=
  ec85815_6426_1_7 ec85815_6426_1_609

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_620 :
    Nat :=
  Nat.add ec85815_6426_1_420 ec85815_6426_1_475

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_625 :
    Nat :=
  ec85815_6426_1_7 ec85815_6426_1_620

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_632 :
    Nat :=
  Nat.add ec85815_6426_1_460 ec85815_6426_1_468

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_642 :
    Nat :=
  Nat.add ec85815_6426_1_481 ec85815_6426_1_487

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_646 :
    Nat :=
  Nat.add ec85815_6426_1_461 ec85815_6426_1_523

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_648 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_646

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_695 :
    Nat :=
  Nat.add ec85815_6426_1_450 ec85815_6426_1_632

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_698 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_695

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_708 :
    Nat :=
  Nat.add ec85815_6426_1_474 ec85815_6426_1_642

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_710 :
    Nat :=
  ec85815_6426_1_7 ec85815_6426_1_708

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_721 :
    Nat :=
  Nat.add ec85815_6426_1_611 ec85815_6426_1_593

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_738 :
    Nat :=
  Nat.add ec85815_6426_1_606 ec85815_6426_1_648

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_757 :
    Nat :=
  Nat.add ec85815_6426_1_698 ec85815_6426_1_625

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_766 :
    Nat :=
  Nat.add ec85815_6426_1_581 ec85815_6426_1_738

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_786 :
    Nat :=
  Nat.add ec85815_6426_1_710 ec85815_6426_1_757

omit hf hc in
theorem ec85815_6426_1_816 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_255 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314 (Nat.add ec85815_6426_1_176 ec85815_6426_1_211) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_255 (nat_lit 0) (ec85815_6426_1_84 ec85815_6426_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_6426_1_330) (ec85815_6426_1_336 ec85815_6426_1_6 ec85815_6426_1_255 ec85815_6426_1_162 ec85815_6426_1_334) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_6426_1_330 ec85815_6426_1_176 ec85815_6426_1_211 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_6426_1_330 ec85815_6426_1_146 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_6426_1_330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_94 (nat_lit 0) ec85815_6426_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_6426_1_330) (ec85815_6426_1_331 (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_6426_1_578) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_6426_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_6426_1_94) ec85815_6426_1_255 ec85815_6426_1_144 ec85815_6426_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_6426_1_330 ec85815_6426_1_94 ec85815_6426_1_105 (nat_lit 1000000) (ec85815_6426_1_336 (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_6426_1_578)) (ec85815_6426_1_331 ec85815_6426_1_6 ec85815_6426_1_255 ec85815_6426_1_162 ec85815_6426_1_334) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_6426_1_255 ec85815_6426_1_94 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_6426_1_238)))

omit hf hc in
theorem ec85815_6426_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_328 (ec85815_6426_1_813 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)

omit hf hc in
theorem ec85815_6426_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)

omit hf hc in
theorem ec85815_6426_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)

omit hf hc in
theorem ec85815_6426_1_821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)

omit hf hc in
theorem ec85815_6426_1_822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_6426_1_818 P)

omit hf hc in
theorem ec85815_6426_1_832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_55 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_255 (ec85815_6426_1_55 P) ec85815_6426_1_816 (ec85815_6426_1_265 P)

omit hf hc in
theorem ec85815_6426_1_835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_14 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_6426_1_55 P) (ec85815_6426_1_14 P) (ec85815_6426_1_32 P) (ec85815_6426_1_832 P)

omit hf hc in
theorem ec85815_6426_1_836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_14 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_55 P) (ec85815_6426_1_14 P) (ec85815_6426_1_832 P) (ec85815_6426_1_32 P)

omit hf hc in
theorem ec85815_6426_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) ec85815_6426_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_197 P).1 (ec85815_6426_1_832 P)

omit hf hc in
theorem ec85815_6426_1_838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_188 P).1 (ec85815_6426_1_836 P)

omit hf hc in
theorem ec85815_6426_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_222 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_838 P) (ec85815_6426_1_35 P)

omit hf hc in
theorem ec85815_6426_1_841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_222 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_6426_1_222 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_35 P) (ec85815_6426_1_838 P)

omit hf hc in
theorem ec85815_6426_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_240 P) (ec85815_6426_1_297 P) ((ec85815_6426_1_237 P).2.1 ((ec85815_6426_1_187 P).1 (ec85815_6426_1_836 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec85815_6426_1_297 P) (ec85815_6426_1_240 P) (ec85815_6426_1_498 P))

omit hf hc in
theorem ec85815_6426_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_318 (ec85815_6426_1_808 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_318 (ec85815_6426_1_499 P) (ec85815_6426_1_808 P) (ec85815_6426_1_817 P)

omit hf hc in
theorem ec85815_6426_1_881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_316 (ec85815_6426_1_805 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_316 (ec85815_6426_1_245 P) (ec85815_6426_1_805 P) (ec85815_6426_1_876 P)

omit hf hc in
theorem ec85815_6426_1_882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_313 (ec85815_6426_1_797 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_313 (ec85815_6426_1_560 P) (ec85815_6426_1_797 P) (ec85815_6426_1_881 P)

omit hf hc in
theorem ec85815_6426_1_887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_306 (ec85815_6426_1_792 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_306 (ec85815_6426_1_309 P) (ec85815_6426_1_792 P) (ec85815_6426_1_882 P)

omit hf hc in
theorem ec85815_6426_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_309 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_306 (ec85815_6426_1_309 P) (ec85815_6426_1_792 P) (ec85815_6426_1_882 P)

omit hf hc in
theorem ec85815_6426_1_889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_306 (ec85815_6426_1_309 P) (ec85815_6426_1_792 P) (ec85815_6426_1_882 P)

omit hf hc in
theorem ec85815_6426_1_898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_303 P)) ec85815_6426_1_346 → @Eq.{1} Real (ec85815_6426_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_303 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_471 ec85815_6426_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_303 P)) ec85815_6426_1_471 ec85815_6426_1_346 (ec85815_6426_1_888 P)

omit hf hc in
theorem ec85815_6426_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_301 (ec85815_6426_1_784 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_301 (ec85815_6426_1_343 P) (ec85815_6426_1_784 P) (ec85815_6426_1_887 P)

omit hf hc in
theorem ec85815_6426_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_301) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_301 (ec85815_6426_1_343 P) (ec85815_6426_1_784 P) (ec85815_6426_1_887 P)

omit hf hc in
theorem ec85815_6426_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_343 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_301) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_301 (ec85815_6426_1_343 P) (ec85815_6426_1_784 P) (ec85815_6426_1_887 P)

omit hf hc in
theorem ec85815_6426_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_309 P) ec85815_6426_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_343 P) (ec85815_6426_1_309 P)) (Nat.add ec85815_6426_1_460 ec85815_6426_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_822 P (ec85815_6426_1_343 P) (ec85815_6426_1_309 P) ec85815_6426_1_460 ec85815_6426_1_468 (ec85815_6426_1_901 P)

omit hf hc in
theorem ec85815_6426_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_248 P) ec85815_6426_1_49) ec85815_6426_1_523 → @Eq.{1} Real (ec85815_6426_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_248 P) ec85815_6426_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_461 ec85815_6426_1_523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_248 P) ec85815_6426_1_49) ec85815_6426_1_461 ec85815_6426_1_523 (ec85815_6426_1_902 P)

omit hf hc in
theorem ec85815_6426_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_495 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_290) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_290 (ec85815_6426_1_495 P) (ec85815_6426_1_776 P) (ec85815_6426_1_900 P)

omit hf hc in
theorem ec85815_6426_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_290 (ec85815_6426_1_776 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_290 (ec85815_6426_1_495 P) (ec85815_6426_1_776 P) (ec85815_6426_1_900 P)

omit hf hc in
theorem ec85815_6426_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_495 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_290) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_290 (ec85815_6426_1_495 P) (ec85815_6426_1_776 P) (ec85815_6426_1_900 P)

omit hf hc in
theorem ec85815_6426_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_136 ec85815_6426_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_495 P) ec85815_6426_1_136) (Nat.add ec85815_6426_1_456 ec85815_6426_1_347) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_822 P (ec85815_6426_1_495 P) ec85815_6426_1_136 ec85815_6426_1_456 ec85815_6426_1_347 (ec85815_6426_1_910 P)

omit hf hc in
theorem ec85815_6426_1_913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_343 P) (ec85815_6426_1_309 P)) ec85815_6426_1_632 → @Eq.{1} Real (ec85815_6426_1_495 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_343 P) (ec85815_6426_1_309 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_450 ec85815_6426_1_632) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_495 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_343 P) (ec85815_6426_1_309 P)) ec85815_6426_1_450 ec85815_6426_1_632 (ec85815_6426_1_908 P)

omit hf hc in
theorem ec85815_6426_1_914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_280) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_280 ec85815_6426_1_43 (ec85815_6426_1_774 P) (ec85815_6426_1_909 P)

omit hf hc in
theorem ec85815_6426_1_915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_280 (ec85815_6426_1_774 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_280 ec85815_6426_1_43 (ec85815_6426_1_774 P) (ec85815_6426_1_909 P)

omit hf hc in
theorem ec85815_6426_1_920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_6426_1_43)) (Nat.mul (nat_lit 6) ec85815_6426_1_437) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_829 P ec85815_6426_1_43 ec85815_6426_1_437 (nat_lit 6) (ec85815_6426_1_914 P)

omit hf hc in
theorem ec85815_6426_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_275 ec85815_6426_1_37 (ec85815_6426_1_769 P) (ec85815_6426_1_915 P)

omit hf hc in
theorem ec85815_6426_1_924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_275 (ec85815_6426_1_769 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_275 ec85815_6426_1_37 (ec85815_6426_1_769 P) (ec85815_6426_1_915 P)

omit hf hc in
theorem ec85815_6426_1_926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_37 ec85815_6426_1_431 → @Eq.{1} Real ec85815_6426_1_37 ec85815_6426_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_451 ec85815_6426_1_431) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_825 P ec85815_6426_1_86 ec85815_6426_1_37 ec85815_6426_1_451 ec85815_6426_1_431 (ec85815_6426_1_920 P)

omit hf hc in
theorem ec85815_6426_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_269 (ec85815_6426_1_764 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_269 ec85815_6426_1_41 (ec85815_6426_1_764 P) (ec85815_6426_1_924 P)

omit hf hc in
theorem ec85815_6426_1_935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_262 (ec85815_6426_1_756 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_262 (ec85815_6426_1_48 P) (ec85815_6426_1_756 P) (ec85815_6426_1_930 P)

omit hf hc in
theorem ec85815_6426_1_936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_48 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_262 (ec85815_6426_1_48 P) (ec85815_6426_1_756 P) (ec85815_6426_1_930 P)

omit hf hc in
theorem ec85815_6426_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_257 (ec85815_6426_1_745 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_257 ec85815_6426_1_261 (ec85815_6426_1_745 P) (ec85815_6426_1_935 P)

omit hf hc in
theorem ec85815_6426_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_343 P) (ec85815_6426_1_309 P)) (Nat.add ec85815_6426_1_460 ec85815_6426_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_906 P (ec85815_6426_1_889 P)

omit hf hc in
theorem ec85815_6426_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_68 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_239 (ec85815_6426_1_68 P) (ec85815_6426_1_737 P) (ec85815_6426_1_941 P)

omit hf hc in
theorem ec85815_6426_1_950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_68 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_239 (ec85815_6426_1_68 P) (ec85815_6426_1_737 P) (ec85815_6426_1_941 P)

omit hf hc in
theorem ec85815_6426_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_239 (ec85815_6426_1_737 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_239 (ec85815_6426_1_68 P) (ec85815_6426_1_737 P) (ec85815_6426_1_941 P)

omit hf hc in
theorem ec85815_6426_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_6426_1_68 P))) (Nat.mul (nat_lit 300) ec85815_6426_1_410) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_829 P (ec85815_6426_1_68 P) ec85815_6426_1_410 (nat_lit 300) (ec85815_6426_1_950 P)

omit hf hc in
theorem ec85815_6426_1_954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_235 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_225) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_225 (ec85815_6426_1_235 P) (ec85815_6426_1_720 P) (ec85815_6426_1_951 P)

omit hf hc in
theorem ec85815_6426_1_955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_235 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_225) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_225 (ec85815_6426_1_235 P) (ec85815_6426_1_720 P) (ec85815_6426_1_951 P)

omit hf hc in
theorem ec85815_6426_1_956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_225 (ec85815_6426_1_720 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_225 (ec85815_6426_1_235 P) (ec85815_6426_1_720 P) (ec85815_6426_1_951 P)

omit hf hc in
theorem ec85815_6426_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_235 P) ec85815_6426_1_403 → @Eq.{1} Real (ec85815_6426_1_235 P) (ec85815_6426_1_130 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_412 ec85815_6426_1_403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_825 P (ec85815_6426_1_130 P) (ec85815_6426_1_235 P) ec85815_6426_1_412 ec85815_6426_1_403 (ec85815_6426_1_953 P)

omit hf hc in
theorem ec85815_6426_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_48 P) ec85815_6426_1_421 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_235 P) (ec85815_6426_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_404 ec85815_6426_1_421) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_826 P (ec85815_6426_1_235 P) (ec85815_6426_1_48 P) ec85815_6426_1_404 ec85815_6426_1_421 (ec85815_6426_1_954 P)

omit hf hc in
theorem ec85815_6426_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_217 (ec85815_6426_1_694 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_217 (ec85815_6426_1_229 P) (ec85815_6426_1_694 P) (ec85815_6426_1_956 P)

omit hf hc in
theorem ec85815_6426_1_970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_198 (ec85815_6426_1_678 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_198 ec85815_6426_1_39 (ec85815_6426_1_678 P) (ec85815_6426_1_963 P)

omit hf hc in
theorem ec85815_6426_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_192 (ec85815_6426_1_644 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_192 (ec85815_6426_1_254 P) (ec85815_6426_1_644 P) (ec85815_6426_1_970 P)

omit hf hc in
theorem ec85815_6426_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_121 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_183 (ec85815_6426_1_121 P) (ec85815_6426_1_624 P) (ec85815_6426_1_975 P)

omit hf hc in
theorem ec85815_6426_1_986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_183 (ec85815_6426_1_624 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_183 (ec85815_6426_1_121 P) (ec85815_6426_1_624 P) (ec85815_6426_1_975 P)

omit hf hc in
theorem ec85815_6426_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_68 P) ec85815_6426_1_409 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_121 P) (ec85815_6426_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_380 ec85815_6426_1_409) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_826 P (ec85815_6426_1_121 P) (ec85815_6426_1_68 P) ec85815_6426_1_380 ec85815_6426_1_409 (ec85815_6426_1_985 P)

omit hf hc in
theorem ec85815_6426_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_163 (ec85815_6426_1_568 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_163 (ec85815_6426_1_246 P) (ec85815_6426_1_568 P) (ec85815_6426_1_986 P)

omit hf hc in
theorem ec85815_6426_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_246 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_163 (ec85815_6426_1_246 P) (ec85815_6426_1_568 P) (ec85815_6426_1_986 P)

omit hf hc in
theorem ec85815_6426_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_153 (ec85815_6426_1_502 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_153 ec85815_6426_1_227 (ec85815_6426_1_502 P) (ec85815_6426_1_992 P)

omit hf hc in
theorem ec85815_6426_1_999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_153 ec85815_6426_1_227 (ec85815_6426_1_502 P) (ec85815_6426_1_992 P)

omit hf hc in
theorem ec85815_6426_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_6426_1_227) (Nat.mul (nat_lit 100) ec85815_6426_1_370) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_830 P ec85815_6426_1_227 ec85815_6426_1_370 (nat_lit 100) (ec85815_6426_1_999 P)

omit hf hc in
theorem ec85815_6426_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_113 ec85815_6426_1_49 (ec85815_6426_1_459 P) (ec85815_6426_1_997 P)

omit hf hc in
theorem ec85815_6426_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_113 (ec85815_6426_1_459 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_113 ec85815_6426_1_49 (ec85815_6426_1_459 P) (ec85815_6426_1_997 P)

omit hf hc in
theorem ec85815_6426_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_50 (ec85815_6426_1_357 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_50 (ec85815_6426_1_248 P) (ec85815_6426_1_357 P) (ec85815_6426_1_1005 P)

omit hf hc in
theorem ec85815_6426_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_248 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_50 (ec85815_6426_1_248 P) (ec85815_6426_1_357 P) (ec85815_6426_1_1005 P)

omit hf hc in
theorem ec85815_6426_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_303 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_28 (ec85815_6426_1_303 P) ec85815_6426_1_173 (ec85815_6426_1_1013 P)

omit hf hc in
theorem ec85815_6426_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) ec85815_6426_1_28 ec85815_6426_1_173 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_821 P ec85815_6426_1_28 (ec85815_6426_1_303 P) ec85815_6426_1_173 (ec85815_6426_1_1013 P)

omit hf hc in
theorem ec85815_6426_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_49 ec85815_6426_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_248 P) ec85815_6426_1_49) (Nat.add ec85815_6426_1_355 ec85815_6426_1_361) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_822 P (ec85815_6426_1_248 P) ec85815_6426_1_49 ec85815_6426_1_355 ec85815_6426_1_361 (ec85815_6426_1_1014 P)

omit hf hc in
theorem ec85815_6426_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25267124785108)) (ec85815_6426_1_1021 P)

omit hf hc in
theorem ec85815_6426_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25267124785108)) (ec85815_6426_1_1021 P)

omit hf hc in
theorem ec85815_6426_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_495 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_343 P) (ec85815_6426_1_309 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_450 ec85815_6426_1_632) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_913 P (ec85815_6426_1_947 P)

omit hf hc in
theorem ec85815_6426_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_245 P) (ec85815_6426_1_246 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_479 ec85815_6426_1_375) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_245 P) (ec85815_6426_1_246 P) ec85815_6426_1_479 ec85815_6426_1_375 (ec85815_6426_1_819 P ec85815_6426_1_316 (ec85815_6426_1_245 P) (ec85815_6426_1_805 P) (ec85815_6426_1_876 P)) (ec85815_6426_1_993 P)

omit hf hc in
theorem ec85815_6426_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_479 ec85815_6426_1_375) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1033 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_6426_1_228 P) (ec85815_6426_1_232 P) (ec85815_6426_1_137 P))

omit hf hc in
theorem ec85815_6426_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_6426_1_94)) (Nat.mul (nat_lit 69) ec85815_6426_1_339) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_829 P ec85815_6426_1_94 ec85815_6426_1_339 (nat_lit 69) (ec85815_6426_1_1028 P)

omit hf hc in
theorem ec85815_6426_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_6426_1_94) (Nat.mul (nat_lit 1048576) ec85815_6426_1_341) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_830 P ec85815_6426_1_94 ec85815_6426_1_341 (nat_lit 1048576) (ec85815_6426_1_1027 P)

omit hf hc in
theorem ec85815_6426_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 419430399)) ec85815_6426_1_609) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_609 Bool.false (nat_lit 419430399) (ec85815_6426_1_1034 P)

omit hf hc in
theorem ec85815_6426_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add (nat_lit 0) ec85815_6426_1_341) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_823 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_94 (nat_lit 0) ec85815_6426_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_818 P)) (ec85815_6426_1_1027 P)

omit hf hc in
theorem ec85815_6426_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add (nat_lit 0) ec85815_6426_1_341) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1040 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_6426_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_244 ec85815_6426_1_373 → @LT.lt.{0} Real Real.instLT ec85815_6426_1_134 ec85815_6426_1_244 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_351 ec85815_6426_1_373) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_823 P ec85815_6426_1_134 ec85815_6426_1_244 ec85815_6426_1_351 ec85815_6426_1_373 (ec85815_6426_1_1035 P)

omit hf hc in
theorem ec85815_6426_1_1046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_611 ec85815_6426_1_593) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_611 ec85815_6426_1_593 Bool.false Bool.false (ec85815_6426_1_1038 P)

omit hf hc in
theorem ec85815_6426_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 1705650599776)) ec85815_6426_1_344) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_344 Bool.true (nat_lit 1705650599776) (ec85815_6426_1_1041 P)

omit hf hc in
theorem ec85815_6426_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_532 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_358 ec85815_6426_1_532) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_358 ec85815_6426_1_532 Bool.true Bool.true (ec85815_6426_1_1048 P)

omit hf hc in
theorem ec85815_6426_1_1054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_450 ec85815_6426_1_632) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1029 P ((ec85815_6426_1_472 P).2.2.2.2.2.2.2.2.2.2.1 ((ec85815_6426_1_472 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_436 P) (Nat.add ec85815_6426_1_189 ec85815_6426_1_214) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_329 P) (nat_lit 0) ec85815_6426_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_6426_1_463 P)) (ec85815_6426_1_470 P (nat_lit 1) (ec85815_6426_1_329 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec85815_6426_1_693 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_463 P) ec85815_6426_1_189 ec85815_6426_1_214 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_6426_1_463 P) ec85815_6426_1_165 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_6426_1_463 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_231 P) (nat_lit 0) ec85815_6426_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_463 P)) (ec85815_6426_1_464 P ec85815_6426_1_17 (ec85815_6426_1_231 P) (ec85815_6426_1_352 P) (ec85815_6426_1_462 P)) (ec85815_6426_1_837 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_6426_1_463 P) (ec85815_6426_1_252 P) (ec85815_6426_1_329 P) ec85815_6426_1_166 ec85815_6426_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_6426_1_463 P) (ec85815_6426_1_231 P) ec85815_6426_1_150 (nat_lit 8) (ec85815_6426_1_470 P ec85815_6426_1_17 (ec85815_6426_1_231 P) (ec85815_6426_1_352 P) (ec85815_6426_1_462 P))) (ec85815_6426_1_464 P (nat_lit 1) (ec85815_6426_1_329 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec85815_6426_1_693 P)) (ec85815_6426_1_547 P)))) (ec85815_6426_1_304 P (ec85815_6426_1_848 P))))

omit hf hc in
theorem ec85815_6426_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_695) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_695 Bool.false (nat_lit 6399) (ec85815_6426_1_1054 P)

omit hf hc in
theorem ec85815_6426_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_698 ec85815_6426_1_625) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_698 ec85815_6426_1_625 Bool.false Bool.false (ec85815_6426_1_1059 P)

omit hf hc in
theorem ec85815_6426_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_6426_1_235 P) (ec85815_6426_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_404 ec85815_6426_1_421) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_959 P (ec85815_6426_1_936 P)

omit hf hc in
theorem ec85815_6426_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_404 ec85815_6426_1_421) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1063 P (ec85815_6426_1_841 P)

omit hf hc in
theorem ec85815_6426_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_303 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_471 ec85815_6426_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_898 P (ec85815_6426_1_1019 P)

omit hf hc in
theorem ec85815_6426_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_471 ec85815_6426_1_346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1069 P (ec85815_6426_1_299 P).1

omit hf hc in
theorem ec85815_6426_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 419430399)) ec85815_6426_1_602) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_602 Bool.false (nat_lit 419430399) (ec85815_6426_1_1068 P)

omit hf hc in
theorem ec85815_6426_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_585) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_585 Bool.false (nat_lit 6399) (ec85815_6426_1_1070 P)

omit hf hc in
theorem ec85815_6426_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_648 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_606 ec85815_6426_1_648) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_606 ec85815_6426_1_648 Bool.false Bool.false (ec85815_6426_1_1075 P)

omit hf hc in
theorem ec85815_6426_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_235 P) (ec85815_6426_1_130 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_412 ec85815_6426_1_403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_958 P (ec85815_6426_1_955 P)

omit hf hc in
theorem ec85815_6426_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_412 ec85815_6426_1_403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1081 P (ec85815_6426_1_191 P)

omit hf hc in
theorem ec85815_6426_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 419430399)) ec85815_6426_1_597) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_597 Bool.false (nat_lit 419430399) (ec85815_6426_1_1082 P)

omit hf hc in
theorem ec85815_6426_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_721 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_604 ec85815_6426_1_721) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_604 ec85815_6426_1_721 Bool.false Bool.false (ec85815_6426_1_1085 P)

omit hf hc in
theorem ec85815_6426_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_495 P) ec85815_6426_1_136) (Nat.add ec85815_6426_1_456 ec85815_6426_1_347) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_912 P (ec85815_6426_1_1036 P)

omit hf hc in
theorem ec85815_6426_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_6426_1_121 P) (ec85815_6426_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_380 ec85815_6426_1_409) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_990 P (ec85815_6426_1_949 P)

omit hf hc in
theorem ec85815_6426_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_380 ec85815_6426_1_409) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1107 P (ec85815_6426_1_835 P)

omit hf hc in
theorem ec85815_6426_1_1117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 125829075199)) ec85815_6426_1_572) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_572 Bool.false (nat_lit 125829075199) (ec85815_6426_1_1110 P)

omit hf hc in
theorem ec85815_6426_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_581 ec85815_6426_1_738) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_581 ec85815_6426_1_738 Bool.false Bool.false (ec85815_6426_1_1117 P)

omit hf hc in
theorem ec85815_6426_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_6426_1_499 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_495 P) ec85815_6426_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_494 ec85815_6426_1_577) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_823 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_6426_1_499 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_495 P) ec85815_6426_1_136) ec85815_6426_1_494 ec85815_6426_1_577 (ec85815_6426_1_829 P (ec85815_6426_1_499 P) ec85815_6426_1_488 (nat_lit 65536) (ec85815_6426_1_819 P ec85815_6426_1_318 (ec85815_6426_1_499 P) (ec85815_6426_1_808 P) (ec85815_6426_1_817 P))) (ec85815_6426_1_1098 P)

omit hf hc in
theorem ec85815_6426_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_248 P) ec85815_6426_1_49) (Nat.add ec85815_6426_1_355 ec85815_6426_1_361) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1022 P (ec85815_6426_1_1004 P)

omit hf hc in
theorem ec85815_6426_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_6426_1_134 ec85815_6426_1_244 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_351 ec85815_6426_1_373) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1042 P (ec85815_6426_1_1002 P)

omit hf hc in
theorem ec85815_6426_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_351 ec85815_6426_1_373) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1186 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_6426_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 24816833132)) ec85815_6426_1_526) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_526 Bool.true (nat_lit 24816833132) (ec85815_6426_1_1187 P)

omit hf hc in
theorem ec85815_6426_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_248 P) ec85815_6426_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_461 ec85815_6426_1_523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_907 P (ec85815_6426_1_1173 P)

omit hf hc in
theorem ec85815_6426_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_461 ec85815_6426_1_523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1216 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_6426_1_329 P) (ec85815_6426_1_231 P) Bool.false (nat_lit 8) (nat_lit 1) (ec85815_6426_1_325 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_6426_1_837 P))

omit hf hc in
theorem ec85815_6426_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_646) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_646 Bool.false (nat_lit 6399) (ec85815_6426_1_1219 P)

omit hf hc in
theorem ec85815_6426_1_1240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_611 ec85815_6426_1_593) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1046 P (ec85815_6426_1_1076 P)

omit hf hc in
theorem ec85815_6426_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_358 ec85815_6426_1_532) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1050 P (ec85815_6426_1_1195 P)

omit hf hc in
theorem ec85815_6426_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_606 ec85815_6426_1_648) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1080 P (ec85815_6426_1_1225 P)

omit hf hc in
theorem ec85815_6426_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_604 ec85815_6426_1_721) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1097 P (ec85815_6426_1_1240 P)

omit hf hc in
theorem ec85815_6426_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_581 ec85815_6426_1_738) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1120 P (ec85815_6426_1_1306 P)

omit hf hc in
theorem ec85815_6426_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_786 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_766 ec85815_6426_1_786) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_766 ec85815_6426_1_786 Bool.false Bool.false (ec85815_6426_1_1370 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

lemma shift_zero (i : Label P) : shift 0 i = 0 := by simp [shift]

theorem ec82752_1634_1_49 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {β : Type} {a₁ a₂ : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} (f : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → β), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

theorem ec82752_1634_1_187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {f₁ f₂ : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} {a₁ a₂ : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing}, @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) f₁ f₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) a₁ a₂ → @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (f₁ a₁) (f₂ a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @congr.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

theorem ec82752_1634_1_1911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ {α : Type} {t e : α}, @Eq.{1} α (@ite.{1} α (@Eq.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_1634_1_1881 P i) t e) e :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @if_neg.{1} (@Eq.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_1634_1_1881 P i) hi

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


