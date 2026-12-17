-- Prove2me | Definitions.hex_0f.hex_0c.Def_OAIQ844VE544
-- name    : OAIQ844VE544
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:09:19.976748+00:00
-- url     : https://prove2.me/theorems/0f0c7abd-6ef2-5bfb-a3dd-ae29a51aa5e7
-- title:
--   Definitions bundle OAIQ844VE544 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 191 declarations of OpenAI's Lean: 78 definitions and 113 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_376`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_403`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_463`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_712`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_915`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_966`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_350`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_360`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_369`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_372`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_374`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_382`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_386`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_388`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_390`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_391`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_393`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_394`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_397`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_398`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_399`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_400`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_413`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_414`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_415`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_426`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_427`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_428`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_432`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_440`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_452`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_537`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_540`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_544`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_548`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_549`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_550`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_561` and 38 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE530`, `OAIQ844VE531`, `OAIQ844VE532` and `OAIQ844VE534` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE556`, `OAIQ844VE557`, `OAIQ844VE558` and `OAIQ844VE561`.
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
import Definitions.hex_e7.hex_9a.Def_OAIQ844VE528
import Definitions.hex_b6.hex_8f.Def_OAIQ844VE530
import Definitions.hex_b6.hex_13.Def_OAIQ844VE531
import Definitions.hex_2a.hex_78.Def_OAIQ844VE532
import Definitions.hex_87.hex_57.Def_OAIQ844VE534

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
@[reducible] noncomputable def ec85815_6426_1_350 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_354 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_50

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_360 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_369 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_372 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_374 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_6426_1_369

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_382 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_183

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_386 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_192

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_388 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_192

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_390 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_6426_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_391 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_6426_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_393 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_198

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_394 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_198

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_397 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_6426_1_393

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_398 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_6426_1_394

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_399 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_217

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_400 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_217

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_413 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_414 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_415 :
    Nat :=
  Nat.mul (nat_lit 7) ec85815_6426_1_409

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_426 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_427 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_428 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_33

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_432 :
    Nat :=
  ec85815_6426_1_335 ec85815_6426_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_440 :
    Nat :=
  ec85815_6426_1_333 ec85815_6426_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_452 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_6426_1_440

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_536 :
    Nat :=
  Nat.add ec85815_6426_1_388 ec85815_6426_1_350

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_537 :
    Nat :=
  Nat.add ec85815_6426_1_354 ec85815_6426_1_390

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_540 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_536

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_544 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_537

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_548 :
    Nat :=
  Nat.add ec85815_6426_1_369 ec85815_6426_1_394

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_549 :
    Nat :=
  Nat.add ec85815_6426_1_360 ec85815_6426_1_398

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_550 :
    Nat :=
  Nat.add ec85815_6426_1_372 ec85815_6426_1_391

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_561 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_549

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_562 :
    Nat :=
  ec85815_6426_1_7 ec85815_6426_1_550

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_563 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 747424607999)) ec85815_6426_1_548

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_566 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_363

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_570 :
    Nat :=
  Nat.add ec85815_6426_1_399 ec85815_6426_1_386

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_575 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_570

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_576 :
    Nat :=
  Nat.add ec85815_6426_1_414 ec85815_6426_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_584 :
    Nat :=
  ec85815_6426_1_19 ec85815_6426_1_576

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_592 :
    Nat :=
  Nat.add ec85815_6426_1_400 ec85815_6426_1_415

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_598 :
    Nat :=
  Nat.add ec85815_6426_1_374 ec85815_6426_1_452

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_599 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_592

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_603 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2919627449)) ec85815_6426_1_598

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_605 :
    Nat :=
  Nat.add ec85815_6426_1_397 ec85815_6426_1_432

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_608 :
    Nat :=
  Nat.add ec85815_6426_1_426 ec85815_6426_1_413

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_612 :
    Nat :=
  ec85815_6426_1_19 ec85815_6426_1_608

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_618 :
    Nat :=
  Nat.add ec85815_6426_1_451 ec85815_6426_1_431

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_621 :
    Nat :=
  ec85815_6426_1_19 ec85815_6426_1_618

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_626 :
    Nat :=
  Nat.add ec85815_6426_1_358 ec85815_6426_1_532

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_653 :
    Nat :=
  Nat.add ec85815_6426_1_566 ec85815_6426_1_428

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_669 :
    Nat :=
  Nat.add ec85815_6426_1_605 ec85815_6426_1_427

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_674 :
    Nat :=
  ec85815_6426_1_19 ec85815_6426_1_669

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_677 :
    Nat :=
  Nat.add ec85815_6426_1_494 ec85815_6426_1_577

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_679 :
    Nat :=
  ec85815_6426_1_30 ec85815_6426_1_677

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_684 :
    Nat :=
  Nat.add ec85815_6426_1_544 ec85815_6426_1_540

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_700 :
    Nat :=
  Nat.add ec85815_6426_1_575 ec85815_6426_1_563

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_713 :
    Nat :=
  Nat.add ec85815_6426_1_603 ec85815_6426_1_584

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_744 :
    Nat :=
  Nat.add ec85815_6426_1_562 ec85815_6426_1_684

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_747 :
    Nat :=
  Nat.add ec85815_6426_1_612 ec85815_6426_1_674

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_748 :
    Nat :=
  Nat.add ec85815_6426_1_561 ec85815_6426_1_700

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_753 :
    Nat :=
  Nat.add ec85815_6426_1_679 ec85815_6426_1_626

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_759 :
    Nat :=
  Nat.add ec85815_6426_1_604 ec85815_6426_1_721

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_762 :
    Nat :=
  Nat.add ec85815_6426_1_621 ec85815_6426_1_713

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_773 :
    Nat :=
  Nat.add ec85815_6426_1_599 ec85815_6426_1_747

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_789 :
    Nat :=
  Nat.add ec85815_6426_1_744 ec85815_6426_1_748

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_795 :
    Nat :=
  Nat.add ec85815_6426_1_753 ec85815_6426_1_759

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_801 :
    Nat :=
  Nat.add ec85815_6426_1_773 ec85815_6426_1_762

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_810 :
    Nat :=
  Nat.add ec85815_6426_1_766 ec85815_6426_1_786

omit hf hc in
theorem ec85815_6426_1_833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_6426_1_255) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_55 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_6426_1_255 (ec85815_6426_1_55 P) (ec85815_6426_1_265 P) ec85815_6426_1_816

omit hf hc in
theorem ec85815_6426_1_834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_121 P) ec85815_6426_1_382 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec85815_6426_1_121 P)) (Nat.mul n ec85815_6426_1_382) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_830 P (ec85815_6426_1_121 P) ec85815_6426_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_846 :
    Nat :=
  Nat.add ec85815_6426_1_795 ec85815_6426_1_789

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_872 :
    Nat :=
  Nat.add ec85815_6426_1_801 ec85815_6426_1_810

omit hf hc in
theorem ec85815_6426_1_886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_245 P) (ec85815_6426_1_499 P)) ec85815_6426_1_642 → @Eq.{1} Real (ec85815_6426_1_560 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_245 P) (ec85815_6426_1_499 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_474 ec85815_6426_1_642) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_560 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_245 P) (ec85815_6426_1_499 P)) ec85815_6426_1_474 ec85815_6426_1_642 (ec85815_6426_1_819 P ec85815_6426_1_313 (ec85815_6426_1_560 P) (ec85815_6426_1_797 P) (ec85815_6426_1_881 P))

omit hf hc in
theorem ec85815_6426_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LT.lt.{0} Real Real.instLT ec85815_6426_1_82 (ec85815_6426_1_555 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LT.lt.{0} Real Real.instLT ec85815_6426_1_82 (ec85815_6426_1_555 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) ec85815_6426_1_31 (ec85815_6426_1_311 P) (Nat.add ec85815_6426_1_99 ec85815_6426_1_129) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_322 P) ec85815_6426_1_99 ec85815_6426_1_129 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_6426_1_322 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_297 P) (nat_lit 0) ec85815_6426_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec85815_6426_1_31 (ec85815_6426_1_311 P) (nat_lit 1) (ec85815_6426_1_297 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec85815_6426_1_323 P)) (ec85815_6426_1_848 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_6426_1_322 P) (ec85815_6426_1_297 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_64 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec85815_6426_1_31 (ec85815_6426_1_311 P) (nat_lit 1) (ec85815_6426_1_297 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec85815_6426_1_323 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_6426_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_297 P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_297 P)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_302 P) (ec85815_6426_1_304 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_302 P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_302 P)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_302 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_231 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_396 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_6426_1_302 P) (ec85815_6426_1_231 P)).1 (ec85815_6426_1_837 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_628 P) (Nat.add ec85815_6426_1_148 ec85815_6426_1_214) (ec85815_6426_1_396 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_142 (nat_lit 0) (ec85815_6426_1_635 P ec85815_6426_1_17 (ec85815_6426_1_396 P) (ec85815_6426_1_500 P) (ec85815_6426_1_638 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_636 P)) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_636 P) ec85815_6426_1_148 ec85815_6426_1_214 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_6426_1_636 P) (ec85815_6426_1_489 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_120 (nat_lit 0) (ec85815_6426_1_637 P (nat_lit 1) (ec85815_6426_1_489 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec85815_6426_1_772 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_6426_1_636 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_489 P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_489 P)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_555 P) (ec85815_6426_1_531 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec85815_6426_1_82 (ec85815_6426_1_555 P) h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_6426_1_636 P) (ec85815_6426_1_405 P) (ec85815_6426_1_489 P) ec85815_6426_1_166 ec85815_6426_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_6426_1_636 P) (ec85815_6426_1_396 P) ec85815_6426_1_150 (nat_lit 8) (ec85815_6426_1_637 P ec85815_6426_1_17 (ec85815_6426_1_396 P) (ec85815_6426_1_500 P) (ec85815_6426_1_638 P))) (ec85815_6426_1_635 P (nat_lit 1) (ec85815_6426_1_489 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec85815_6426_1_772 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec85815_6426_1_302 P) (ec85815_6426_1_329 P) (ec85815_6426_1_252 P) (ec85815_6426_1_489 P) (ec85815_6426_1_405 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec85815_6426_1_317 P (ec85815_6426_1_329 P)) (ec85815_6426_1_489 P) (ec85815_6426_1_514 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_6426_1_302 P) (ec85815_6426_1_329 P) (ec85815_6426_1_348 P) (ec85815_6426_1_378 P) (ec85815_6426_1_514 P) (ec85815_6426_1_305 P) (ec85815_6426_1_337 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec85815_6426_1_329 P) (ec85815_6426_1_348 P) ec85815_6426_1_94 (ec85815_6426_1_348 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec85815_6426_1_348 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_6426_1_329 P) (ec85815_6426_1_302 P) (ec85815_6426_1_378 P) (ec85815_6426_1_348 P) (ec85815_6426_1_514 P) (ec85815_6426_1_337 P) (ec85815_6426_1_305 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec85815_6426_1_329 P) ec85815_6426_1_94 (ec85815_6426_1_348 P) (ec85815_6426_1_348 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec85815_6426_1_348 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec85815_6426_1_302 P) (nat_lit 8) (ec85815_6426_1_231 P) (ec85815_6426_1_396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec85815_6426_1_396 P))) (ec85815_6426_1_547 P))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_6426_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_245 P) (ec85815_6426_1_499 P)) (Nat.add ec85815_6426_1_481 ec85815_6426_1_487) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_822 P (ec85815_6426_1_245 P) (ec85815_6426_1_499 P) ec85815_6426_1_481 ec85815_6426_1_487 (ec85815_6426_1_820 P ec85815_6426_1_316 (ec85815_6426_1_245 P) (ec85815_6426_1_805 P) (ec85815_6426_1_876 P)) (ec85815_6426_1_820 P ec85815_6426_1_318 (ec85815_6426_1_499 P) (ec85815_6426_1_808 P) (ec85815_6426_1_817 P))

omit hf hc in
theorem ec85815_6426_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_295 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_395 (ec85815_6426_1_295 P) (ec85815_6426_1_850 P C f ν) (ec85815_6426_1_884 P C f ν)

omit hf hc in
theorem ec85815_6426_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_280) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_280 ec85815_6426_1_43 (ec85815_6426_1_774 P) (ec85815_6426_1_909 P)

omit hf hc in
theorem ec85815_6426_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_6426_1_43) (Nat.mul (nat_lit 256) ec85815_6426_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_830 P ec85815_6426_1_43 ec85815_6426_1_440 (nat_lit 256) (ec85815_6426_1_916 P)

omit hf hc in
theorem ec85815_6426_1_923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_275 ec85815_6426_1_37 (ec85815_6426_1_769 P) (ec85815_6426_1_915 P)

omit hf hc in
theorem ec85815_6426_1_928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_269) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_269 ec85815_6426_1_41 (ec85815_6426_1_764 P) (ec85815_6426_1_924 P)

omit hf hc in
theorem ec85815_6426_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_269) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_269 ec85815_6426_1_41 (ec85815_6426_1_764 P) (ec85815_6426_1_924 P)

omit hf hc in
theorem ec85815_6426_1_934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_261 ec85815_6426_1_413 → @Eq.{1} Real ec85815_6426_1_261 ec85815_6426_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_426 ec85815_6426_1_413) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_825 P ec85815_6426_1_41 ec85815_6426_1_261 ec85815_6426_1_426 ec85815_6426_1_413 (ec85815_6426_1_928 P)

omit hf hc in
theorem ec85815_6426_1_937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_262 (ec85815_6426_1_48 P) (ec85815_6426_1_756 P) (ec85815_6426_1_930 P)

omit hf hc in
theorem ec85815_6426_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_560 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_245 P) (ec85815_6426_1_499 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_474 ec85815_6426_1_642) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_886 P (ec85815_6426_1_897 P)

omit hf hc in
theorem ec85815_6426_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_560 P) ec85815_6426_1_475 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_48 P) (ec85815_6426_1_560 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_420 ec85815_6426_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_826 P (ec85815_6426_1_48 P) (ec85815_6426_1_560 P) ec85815_6426_1_420 ec85815_6426_1_475 (ec85815_6426_1_937 P)

omit hf hc in
theorem ec85815_6426_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_261) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_257 ec85815_6426_1_261 (ec85815_6426_1_745 P) (ec85815_6426_1_935 P)

omit hf hc in
theorem ec85815_6426_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_257 ec85815_6426_1_261 (ec85815_6426_1_745 P) (ec85815_6426_1_935 P)

omit hf hc in
theorem ec85815_6426_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_121 P) ec85815_6426_1_382 → @LE.le.{0} Real Real.instLE ec85815_6426_1_261 (ec85815_6426_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_414 ec85815_6426_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_826 P ec85815_6426_1_261 (ec85815_6426_1_121 P) ec85815_6426_1_414 ec85815_6426_1_382 (ec85815_6426_1_940 P)

omit hf hc in
theorem ec85815_6426_1_952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_6426_1_68 P)) (Nat.mul (nat_lit 7) ec85815_6426_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_830 P (ec85815_6426_1_68 P) ec85815_6426_1_409 (nat_lit 7) (ec85815_6426_1_949 P)

omit hf hc in
theorem ec85815_6426_1_964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_229 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_217) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_217 (ec85815_6426_1_229 P) (ec85815_6426_1_694 P) (ec85815_6426_1_956 P)

omit hf hc in
theorem ec85815_6426_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_229 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_217) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_217 (ec85815_6426_1_229 P) (ec85815_6426_1_694 P) (ec85815_6426_1_956 P)

omit hf hc in
theorem ec85815_6426_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_229 P))) ec85815_6426_1_399 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_6426_1_818 P) (ec85815_6426_1_229 P) ec85815_6426_1_399 (ec85815_6426_1_965 P)

omit hf hc in
theorem ec85815_6426_1_967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_6426_1_68 P)) ec85815_6426_1_415 → @Eq.{1} Real (ec85815_6426_1_229 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_6426_1_68 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_400 ec85815_6426_1_415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_229 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_6426_1_68 P)) ec85815_6426_1_400 ec85815_6426_1_415 (ec85815_6426_1_964 P)

omit hf hc in
theorem ec85815_6426_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_198 ec85815_6426_1_39 (ec85815_6426_1_678 P) (ec85815_6426_1_963 P)

omit hf hc in
theorem ec85815_6426_1_969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) ec85815_6426_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_198 ec85815_6426_1_39 (ec85815_6426_1_678 P) (ec85815_6426_1_963 P)

omit hf hc in
theorem ec85815_6426_1_972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_254 P) ec85815_6426_1_386 → @Eq.{1} Real (ec85815_6426_1_254 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_229 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_399 ec85815_6426_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_825 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_229 P)) (ec85815_6426_1_254 P) ec85815_6426_1_399 ec85815_6426_1_386 (ec85815_6426_1_966 P)

omit hf hc in
theorem ec85815_6426_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_6426_1_39)) (Nat.mul (nat_lit 6) ec85815_6426_1_393) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_829 P ec85815_6426_1_39 ec85815_6426_1_393 (nat_lit 6) (ec85815_6426_1_968 P)

omit hf hc in
theorem ec85815_6426_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_6426_1_39) (Nat.mul (nat_lit 3) ec85815_6426_1_394) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_830 P ec85815_6426_1_39 ec85815_6426_1_394 (nat_lit 3) (ec85815_6426_1_969 P)

omit hf hc in
theorem ec85815_6426_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_254 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_192 (ec85815_6426_1_254 P) (ec85815_6426_1_644 P) (ec85815_6426_1_970 P)

omit hf hc in
theorem ec85815_6426_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_254 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_192 (ec85815_6426_1_254 P) (ec85815_6426_1_644 P) (ec85815_6426_1_970 P)

omit hf hc in
theorem ec85815_6426_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_6426_1_48 P) (ec85815_6426_1_560 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_420 ec85815_6426_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_939 P (ec85815_6426_1_820 P ec85815_6426_1_313 (ec85815_6426_1_560 P) (ec85815_6426_1_797 P) (ec85815_6426_1_881 P))

omit hf hc in
theorem ec85815_6426_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_37) ec85815_6426_1_432 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_6426_1_78 ec85815_6426_1_37)) (Nat.add ec85815_6426_1_397 ec85815_6426_1_432) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_6426_1_818 P) ec85815_6426_1_78 ec85815_6426_1_37 ec85815_6426_1_397 ec85815_6426_1_432 (ec85815_6426_1_973 P)

omit hf hc in
theorem ec85815_6426_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (ec85815_6426_1_303 P) ec85815_6426_1_350 → @Eq.{1} Real (ec85815_6426_1_303 P) (ec85815_6426_1_254 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_388 ec85815_6426_1_350) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_825 P (ec85815_6426_1_254 P) (ec85815_6426_1_303 P) ec85815_6426_1_388 ec85815_6426_1_350 (ec85815_6426_1_977 P)

omit hf hc in
theorem ec85815_6426_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_121 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_183 (ec85815_6426_1_121 P) (ec85815_6426_1_624 P) (ec85815_6426_1_975 P)

omit hf hc in
theorem ec85815_6426_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_6426_1_121 P)) (Nat.mul (nat_lit 2) ec85815_6426_1_382) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_834 P (nat_lit 2) (ec85815_6426_1_984 P)

omit hf hc in
theorem ec85815_6426_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_6426_1_121 P)) (Nat.mul (nat_lit 3) ec85815_6426_1_382) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_834 P (nat_lit 3) (ec85815_6426_1_984 P)

omit hf hc in
theorem ec85815_6426_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_246 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_163 (ec85815_6426_1_246 P) (ec85815_6426_1_568 P) (ec85815_6426_1_986 P)

omit hf hc in
theorem ec85815_6426_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_108 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_363) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_363 (ec85815_6426_1_108 P) (ec85815_6426_1_812 P C f ν) (ec85815_6426_1_980 P C f ν)

omit hf hc in
theorem ec85815_6426_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_153 ec85815_6426_1_227 (ec85815_6426_1_502 P) (ec85815_6426_1_992 P)

omit hf hc in
theorem ec85815_6426_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_6426_1_121 P)) ec85815_6426_1_391 → @Eq.{1} Real (ec85815_6426_1_246 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_6426_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_372 ec85815_6426_1_391) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_246 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_6426_1_121 P)) ec85815_6426_1_372 ec85815_6426_1_391 (ec85815_6426_1_991 P)

omit hf hc in
theorem ec85815_6426_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_6426_1_227)) (Nat.mul (nat_lit 594) ec85815_6426_1_369) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_829 P ec85815_6426_1_227 ec85815_6426_1_369 (nat_lit 594) (ec85815_6426_1_998 P)

omit hf hc in
theorem ec85815_6426_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_113 ec85815_6426_1_49 (ec85815_6426_1_459 P) (ec85815_6426_1_997 P)

omit hf hc in
theorem ec85815_6426_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_39 ec85815_6426_1_394 → @Eq.{1} Real ec85815_6426_1_39 ec85815_6426_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_369 ec85815_6426_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_825 P ec85815_6426_1_227 ec85815_6426_1_39 ec85815_6426_1_369 ec85815_6426_1_394 (ec85815_6426_1_998 P)

omit hf hc in
theorem ec85815_6426_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_42) ec85815_6426_1_428 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_108 P) ec85815_6426_1_42)) (Nat.add ec85815_6426_1_566 ec85815_6426_1_428) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_863 P C f ν (ec85815_6426_1_108 P) ec85815_6426_1_42 ec85815_6426_1_566 ec85815_6426_1_428 (ec85815_6426_1_996 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_6426_1_37 ec85815_6426_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_451 ec85815_6426_1_431) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_926 P (ec85815_6426_1_922 P)

omit hf hc in
theorem ec85815_6426_1_1009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_451 ec85815_6426_1_431) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1008 P ec85815_6426_1_135

omit hf hc in
theorem ec85815_6426_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_248 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_328 ec85815_6426_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_819 P ec85815_6426_1_50 (ec85815_6426_1_248 P) (ec85815_6426_1_357 P) (ec85815_6426_1_1005 P)

omit hf hc in
theorem ec85815_6426_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_6426_1_39) ec85815_6426_1_398 → @Eq.{1} Real ec85815_6426_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_6426_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_360 ec85815_6426_1_398) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P ec85815_6426_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_6426_1_39) ec85815_6426_1_360 ec85815_6426_1_398 (ec85815_6426_1_1003 P)

omit hf hc in
theorem ec85815_6426_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_91 ec85815_6426_1_452 → @LE.le.{0} Real Real.instLE ec85815_6426_1_242 ec85815_6426_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_374 ec85815_6426_1_452) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_826 P ec85815_6426_1_242 ec85815_6426_1_91 ec85815_6426_1_374 ec85815_6426_1_452 (ec85815_6426_1_1001 P)

omit hf hc in
theorem ec85815_6426_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 124570771199)) ec85815_6426_1_618) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_618 Bool.false (nat_lit 124570771199) (ec85815_6426_1_1009 P)

omit hf hc in
theorem ec85815_6426_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P)) (ec85815_6426_1_303 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_328 ec85815_6426_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_820 P ec85815_6426_1_28 (ec85815_6426_1_303 P) ec85815_6426_1_173 (ec85815_6426_1_1013 P)

omit hf hc in
theorem ec85815_6426_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_6426_1_121 P)) ec85815_6426_1_390 → @Eq.{1} Real (ec85815_6426_1_248 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_6426_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_354 ec85815_6426_1_390) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_824 P (ec85815_6426_1_248 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_6426_1_121 P)) ec85815_6426_1_354 ec85815_6426_1_390 (ec85815_6426_1_1015 P)

omit hf hc in
theorem ec85815_6426_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_713 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_621 ec85815_6426_1_713) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_621 ec85815_6426_1_713 Bool.false Bool.false (ec85815_6426_1_1018 P)

omit hf hc in
theorem ec85815_6426_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_6426_1_261 ec85815_6426_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_426 ec85815_6426_1_413) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_934 P (ec85815_6426_1_942 P)

omit hf hc in
theorem ec85815_6426_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_426 ec85815_6426_1_413) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1047 P ec85815_6426_1_356

omit hf hc in
theorem ec85815_6426_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 124570771199)) ec85815_6426_1_608) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_608 Bool.false (nat_lit 124570771199) (ec85815_6426_1_1049 P)

omit hf hc in
theorem ec85815_6426_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_674 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_612 ec85815_6426_1_674) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_612 ec85815_6426_1_674 Bool.false Bool.false (ec85815_6426_1_1051 P)

omit hf hc in
theorem ec85815_6426_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_6426_1_78 ec85815_6426_1_37)) (Nat.add ec85815_6426_1_397 ec85815_6426_1_432) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_982 P (ec85815_6426_1_923 P)

omit hf hc in
theorem ec85815_6426_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_818 P) ec85815_6426_1_41 ec85815_6426_1_427 → @Eq.{1} Real ec85815_6426_1_41 ec85815_6426_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_605 ec85815_6426_1_427) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_825 P ec85815_6426_1_171 ec85815_6426_1_41 ec85815_6426_1_605 ec85815_6426_1_427 (ec85815_6426_1_1067 P)

omit hf hc in
theorem ec85815_6426_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_229 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_6426_1_68 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_400 ec85815_6426_1_415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_967 P (ec85815_6426_1_952 P)

omit hf hc in
theorem ec85815_6426_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_400 ec85815_6426_1_415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1086 P (ec85815_6426_1_187 P).2.1

omit hf hc in
theorem ec85815_6426_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec85815_6426_1_242 ec85815_6426_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_374 ec85815_6426_1_452) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1017 P (ec85815_6426_1_921 P)

omit hf hc in
theorem ec85815_6426_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_374 ec85815_6426_1_452) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1091 P ec85815_6426_1_181

omit hf hc in
theorem ec85815_6426_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_592) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_592 Bool.false (nat_lit 6399) (ec85815_6426_1_1090 P)

omit hf hc in
theorem ec85815_6426_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec85815_6426_1_261 (ec85815_6426_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_414 ec85815_6426_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_948 P (ec85815_6426_1_984 P)

omit hf hc in
theorem ec85815_6426_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 2919627449)) ec85815_6426_1_598) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_598 Bool.false (nat_lit 2919627449) (ec85815_6426_1_1092 P)

omit hf hc in
theorem ec85815_6426_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_414 ec85815_6426_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1095 P (ec85815_6426_1_833 P)

omit hf hc in
theorem ec85815_6426_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_584 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_603 ec85815_6426_1_584) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_603 ec85815_6426_1_584 Bool.false Bool.false (ec85815_6426_1_1096 P)

omit hf hc in
theorem ec85815_6426_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_747 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_599 ec85815_6426_1_747) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_599 ec85815_6426_1_747 Bool.false Bool.false (ec85815_6426_1_1094 P)

omit hf hc in
theorem ec85815_6426_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 124570771199)) ec85815_6426_1_576) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_576 Bool.false (nat_lit 124570771199) (ec85815_6426_1_1105 P)

omit hf hc in
theorem ec85815_6426_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_254 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_229 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_399 ec85815_6426_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_972 P (ec85815_6426_1_976 P)

omit hf hc in
theorem ec85815_6426_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_399 ec85815_6426_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1118 P (ec85815_6426_1_237 P).1

omit hf hc in
theorem ec85815_6426_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_570) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_570 Bool.false (nat_lit 6399) (ec85815_6426_1_1119 P)

omit hf hc in
theorem ec85815_6426_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_575 ec85815_6426_1_563) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_575 ec85815_6426_1_563 Bool.false Bool.false (ec85815_6426_1_1121 P)

omit hf hc in
theorem ec85815_6426_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_6426_1_39 ec85815_6426_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_369 ec85815_6426_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1006 P (ec85815_6426_1_969 P)

omit hf hc in
theorem ec85815_6426_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_369 ec85815_6426_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1130 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_6426_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 747424607999)) ec85815_6426_1_548) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_548 Bool.false (nat_lit 747424607999) (ec85815_6426_1_1131 P)

omit hf hc in
theorem ec85815_6426_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_6426_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_6426_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_360 ec85815_6426_1_398) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1016 P (ec85815_6426_1_974 P)

omit hf hc in
theorem ec85815_6426_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_360 ec85815_6426_1_398) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1142 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_6426_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_246 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_6426_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_372 ec85815_6426_1_391) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1000 P (ec85815_6426_1_989 P)

omit hf hc in
theorem ec85815_6426_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_372 ec85815_6426_1_391) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1147 P (ec85815_6426_1_196 P).2.1

omit hf hc in
theorem ec85815_6426_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_549) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_549 Bool.false (nat_lit 6399) (ec85815_6426_1_1143 P)

omit hf hc in
theorem ec85815_6426_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 419430399)) ec85815_6426_1_550) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_550 Bool.false (nat_lit 419430399) (ec85815_6426_1_1148 P)

omit hf hc in
theorem ec85815_6426_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_6426_1_41 ec85815_6426_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_605 ec85815_6426_1_427) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1073 P (ec85815_6426_1_929 P)

omit hf hc in
theorem ec85815_6426_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_605 ec85815_6426_1_427) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1158 P ec85815_6426_1_177

omit hf hc in
theorem ec85815_6426_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_303 P) (ec85815_6426_1_254 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_388 ec85815_6426_1_350) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_983 P (ec85815_6426_1_1020 P)

omit hf hc in
theorem ec85815_6426_1_1161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_388 ec85815_6426_1_350) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1160 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_6426_1_297 P) (ec85815_6426_1_240 P) (ec85815_6426_1_498 P))

omit hf hc in
theorem ec85815_6426_1_1162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_700 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_561 ec85815_6426_1_700) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_561 ec85815_6426_1_700 Bool.false Bool.false (ec85815_6426_1_1152 P)

omit hf hc in
theorem ec85815_6426_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_684 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_562 ec85815_6426_1_684) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_562 ec85815_6426_1_684 Bool.false Bool.false (ec85815_6426_1_1153 P)

omit hf hc in
theorem ec85815_6426_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 124570771199)) ec85815_6426_1_669) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_669 Bool.false (nat_lit 124570771199) (ec85815_6426_1_1159 P)

omit hf hc in
theorem ec85815_6426_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_248 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_6426_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_354 ec85815_6426_1_390) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1023 P (ec85815_6426_1_988 P)

omit hf hc in
theorem ec85815_6426_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_354 ec85815_6426_1_390) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1166 P (ec85815_6426_1_197 P).2.1

omit hf hc in
theorem ec85815_6426_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_536 Bool.false (nat_lit 6399) (ec85815_6426_1_1161 P)

omit hf hc in
theorem ec85815_6426_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec85815_6426_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_828 P ec85815_6426_1_537 Bool.false (nat_lit 6399) (ec85815_6426_1_1167 P)

omit hf hc in
theorem ec85815_6426_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_540 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_544 ec85815_6426_1_540) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_544 ec85815_6426_1_540 Bool.false Bool.false (ec85815_6426_1_1172 P)

omit hf hc in
theorem ec85815_6426_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_33 ec85815_6426_1_42 ec85815_6426_1_164 (ec85815_6426_1_1242 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_603 ec85815_6426_1_584) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1106 P (ec85815_6426_1_1109 P)

omit hf hc in
theorem ec85815_6426_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_612 ec85815_6426_1_674) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1058 P (ec85815_6426_1_1165 P)

omit hf hc in
theorem ec85815_6426_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_575 ec85815_6426_1_563) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1127 P (ec85815_6426_1_1137 P)

omit hf hc in
theorem ec85815_6426_1_1300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_108 P) ec85815_6426_1_42)) (Nat.add ec85815_6426_1_566 ec85815_6426_1_428) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1007 P C f ν (ec85815_6426_1_1248 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_544 ec85815_6426_1_540) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1174 P (ec85815_6426_1_1168 P)

omit hf hc in
theorem ec85815_6426_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_621 ec85815_6426_1_713) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1026 P (ec85815_6426_1_1280 P)

omit hf hc in
theorem ec85815_6426_1_1332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_599 ec85815_6426_1_747) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1108 P (ec85815_6426_1_1282 P)

omit hf hc in
theorem ec85815_6426_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_762 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_773 ec85815_6426_1_762) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_773 ec85815_6426_1_762 Bool.false Bool.false (ec85815_6426_1_1332 P)

omit hf hc in
theorem ec85815_6426_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_561 ec85815_6426_1_700) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1162 P (ec85815_6426_1_1295 P)

omit hf hc in
theorem ec85815_6426_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_562 ec85815_6426_1_684) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1163 P (ec85815_6426_1_1311 P)

omit hf hc in
theorem ec85815_6426_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_748 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_744 ec85815_6426_1_748) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_744 ec85815_6426_1_748 Bool.false Bool.false (ec85815_6426_1_1375 P)

omit hf hc in
theorem ec85815_6426_1_1390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_773 ec85815_6426_1_762) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1333 P (ec85815_6426_1_1321 P)

omit hf hc in
theorem ec85815_6426_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) ec85815_6426_1_810 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_801 ec85815_6426_1_810) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_827 P ec85815_6426_1_801 ec85815_6426_1_810 Bool.false Bool.false (ec85815_6426_1_1390 P)

omit hf hc in
theorem ec85815_6426_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_818 P) (Nat.add ec85815_6426_1_744 ec85815_6426_1_748) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_1376 P (ec85815_6426_1_1360 P)

omit hf hc in
theorem ec85815_6426_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec85815_6426_1_555 P) (ec85815_6426_1_11 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_6426_1_555 P) (ec85815_6426_1_11 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 25267124785108) ec85815_6426_1_328 (ec85815_6426_1_813 P) (Nat.add ec85815_6426_1_846 ec85815_6426_1_872) (ec85815_6426_1_827 P ec85815_6426_1_846 ec85815_6426_1_872 Bool.true Bool.false (ec85815_6426_1_827 P ec85815_6426_1_795 ec85815_6426_1_789 Bool.true Bool.false (ec85815_6426_1_827 P ec85815_6426_1_753 ec85815_6426_1_759 Bool.true Bool.false (ec85815_6426_1_827 P ec85815_6426_1_679 ec85815_6426_1_626 Bool.true Bool.true (ec85815_6426_1_828 P ec85815_6426_1_677 Bool.true (nat_lit 6399) (ec85815_6426_1_1128 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_6426_1_495 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt (ec85815_6426_1_495 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec85815_6426_1_495 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_6426_1_554 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec85815_6426_1_541 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_232 P) (ec85815_6426_1_228 P) ((ec85815_6426_1_196 P).1 (ec85815_6426_1_832 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec85815_6426_1_228 P) (ec85815_6426_1_232 P) (ec85815_6426_1_137 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_554 P) (ec85815_6426_1_1413 P h))))))) (ec85815_6426_1_1286 P)) (ec85815_6426_1_1314 P)) (ec85815_6426_1_1398 P)) (ec85815_6426_1_1392 P (ec85815_6426_1_1374 P (ec85815_6426_1_827 P ec85815_6426_1_710 ec85815_6426_1_757 Bool.false Bool.false (ec85815_6426_1_828 P ec85815_6426_1_708 Bool.false (nat_lit 419430399) (ec85815_6426_1_938 P ((ec85815_6426_1_541 P).2.2.2.2.2.2.2.2.2.1 (ec85815_6426_1_1413 P h)))) (ec85815_6426_1_1062 P (ec85815_6426_1_828 P ec85815_6426_1_620 Bool.false (nat_lit 419430399) (ec85815_6426_1_981 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_554 P) (ec85815_6426_1_840 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P) (Nat.add ec85815_6426_1_271 ec85815_6426_1_359) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_554 P) (ec85815_6426_1_158 ec85815_6426_1_123) (ec85815_6426_1_159 ec85815_6426_1_75) (ec85815_6426_1_716 P ec85815_6426_1_123 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_706 P) (ec85815_6426_1_718 P)) (ec85815_6426_1_715 P ec85815_6426_1_75 (ec85815_6426_1_554 P) (ec85815_6426_1_589 P) (ec85815_6426_1_796 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec85815_6426_1_719 P ec85815_6426_1_271 ec85815_6426_1_359 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_6426_1_717 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_73 P) ec85815_6426_1_200 ec85815_6426_1_168 (ec85815_6426_1_715 P ec85815_6426_1_123 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_706 P) (ec85815_6426_1_718 P)) (ec85815_6426_1_716 P (nat_lit 1) (ec85815_6426_1_73 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec85815_6426_1_852 P)) (ec85815_6426_1_36 P)) (ec85815_6426_1_719 P ec85815_6426_1_270 ec85815_6426_1_256 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_6426_1_717 P) (ec85815_6426_1_559 P) (ec85815_6426_1_554 P) ec85815_6426_1_182 ec85815_6426_1_194 (ec85815_6426_1_715 P ec85815_6426_1_13 (ec85815_6426_1_559 P) (ec85815_6426_1_160 P) (ec85815_6426_1_842 P)) (ec85815_6426_1_716 P ec85815_6426_1_75 (ec85815_6426_1_554 P) (ec85815_6426_1_589 P) (ec85815_6426_1_796 P)) (ec85815_6426_1_533 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_6426_1_717 P) (ec85815_6426_1_73 P) (ec85815_6426_1_559 P) ec85815_6426_1_169 ec85815_6426_1_185 (ec85815_6426_1_715 P (nat_lit 1) (ec85815_6426_1_73 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec85815_6426_1_852 P)) (ec85815_6426_1_716 P ec85815_6426_1_13 (ec85815_6426_1_559 P) (ec85815_6426_1_160 P) (ec85815_6426_1_842 P)) (ec85815_6426_1_1412 P h))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_6426_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_6426_1_555 P) (ec85815_6426_1_11 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_6426_1_555 P) (ec85815_6426_1_11 P)) (ec85815_6426_1_1414 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec82752_1634_1_376 :
    Nat :=
  ec82752_1634_1_369 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_403 :
    Nat :=
  ec82752_1634_1_372 ec82752_1634_1_1

@[reducible] noncomputable def ec82752_1634_1_463 :
    Nat :=
  ec82752_1634_1_369 ec82752_1634_1_139

@[reducible] noncomputable def ec82752_1634_1_712 :
    Nat :=
  Nat.add ec82752_1634_1_376 ec82752_1634_1_463

@[reducible] noncomputable def ec82752_1634_1_915 :
    Nat :=
  Nat.add ec82752_1634_1_403 ec82752_1634_1_712

@[reducible] noncomputable def ec82752_1634_1_966 :
    Nat :=
  ec82752_1634_1_47 ec82752_1634_1_915

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

namespace Range

variable {P}
  {u : ℝ}

theorem ec91734_2311_1_952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_468 (ec91734_2311_1_947 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


