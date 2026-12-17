-- Prove2me | Definitions.hex_4e.hex_9a.Def_OAIQ844VE545
-- name    : OAIQ844VE545
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:34:53.476261+00:00
-- url     : https://prove2.me/theorems/4e9a4fe0-5d54-5d33-b35e-49c51a1ca03c
-- title:
--   Definitions bundle OAIQ844VE545 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 170 declarations of OpenAI's Lean: 76 definitions and 94 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_668`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_703`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_890`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_74`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_84`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_92`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_422`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_424`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_425`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_430`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_433`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_435`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_439`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_441`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_442`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_449`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_454`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_457`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_467`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_469`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_473`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_476`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_480`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_485`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_490`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_492`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_522`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_525`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_534`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_539`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_545`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_546`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_551`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_565`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_567`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_569`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_574`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_595`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_596` and 36 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE530`, `OAIQ844VE531` and `OAIQ844VE532` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE557`, `OAIQ844VE558` and `OAIQ844VE561`.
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

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_6426_1_422 :
    Nat :=
  ec85815_6426_1_416 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_424 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_6426_1_419

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_425 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_6426_1_422

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_430 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_33

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_433 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_435 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 417113834682)) ec85815_6426_1_424

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_439 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_441 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_6426_1_433

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_442 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_449 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_454 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_6426_1_442

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_457 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_467 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_469 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_473 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_193

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_476 :
    Nat :=
  Nat.mul (nat_lit 9) ec85815_6426_1_467

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_480 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_485 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_6426_1_480

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_490 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_219

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_492 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_226

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_522 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_525 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_534 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_312

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_539 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_315

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_545 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_324

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_546 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_324

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_551 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_6426_1_546

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_565 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_353

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_567 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_363

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_569 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_371

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_574 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_376

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_595 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_407

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_596 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_407

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_600 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_408

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_614 :
    Nat :=
  Nat.add ec85815_6426_1_425 ec85815_6426_1_441

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_616 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6068683006)) ec85815_6426_1_614

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_617 :
    Nat :=
  Nat.add ec85815_6426_1_457 ec85815_6426_1_430

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_622 :
    Nat :=
  ec85815_6426_1_34 ec85815_6426_1_617

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_623 :
    Nat :=
  Nat.add ec85815_6426_1_454 ec85815_6426_1_449

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_640 :
    Nat :=
  Nat.add ec85815_6426_1_485 ec85815_6426_1_473

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_643 :
    Nat :=
  ec85815_6426_1_34 ec85815_6426_1_640

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_649 :
    Nat :=
  Nat.add ec85815_6426_1_469 ec85815_6426_1_525

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_651 :
    Nat :=
  ec85815_6426_1_27 ec85815_6426_1_649

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_654 :
    Nat :=
  Nat.add ec85815_6426_1_539 ec85815_6426_1_476

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_656 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_654

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_661 :
    Nat :=
  Nat.add ec85815_6426_1_492 ec85815_6426_1_545

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_664 :
    Nat :=
  ec85815_6426_1_26 ec85815_6426_1_661

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_671 :
    Nat :=
  Nat.add ec85815_6426_1_439 ec85815_6426_1_600

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_676 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec85815_6426_1_671

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_682 :
    Nat :=
  Nat.add ec85815_6426_1_522 ec85815_6426_1_565

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_683 :
    Nat :=
  Nat.add ec85815_6426_1_551 ec85815_6426_1_534

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_686 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_682

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_687 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_683

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_699 :
    Nat :=
  Nat.add ec85815_6426_1_569 ec85815_6426_1_567

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_701 :
    Nat :=
  ec85815_6426_1_34 ec85815_6426_1_699

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_709 :
    Nat :=
  Nat.add ec85815_6426_1_596 ec85815_6426_1_574

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_711 :
    Nat :=
  ec85815_6426_1_21 ec85815_6426_1_709

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_722 :
    Nat :=
  Nat.add ec85815_6426_1_664 ec85815_6426_1_435

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_725 :
    Nat :=
  Nat.add ec85815_6426_1_623 ec85815_6426_1_595

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_726 :
    Nat :=
  ec85815_6426_1_21 ec85815_6426_1_725

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_740 :
    Nat :=
  Nat.add ec85815_6426_1_616 ec85815_6426_1_643

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_750 :
    Nat :=
  Nat.add ec85815_6426_1_676 ec85815_6426_1_622

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_758 :
    Nat :=
  Nat.add ec85815_6426_1_686 ec85815_6426_1_651

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_767 :
    Nat :=
  Nat.add ec85815_6426_1_656 ec85815_6426_1_711

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_771 :
    Nat :=
  Nat.add ec85815_6426_1_701 ec85815_6426_1_687

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_780 :
    Nat :=
  Nat.add ec85815_6426_1_722 ec85815_6426_1_740

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_787 :
    Nat :=
  Nat.add ec85815_6426_1_726 ec85815_6426_1_750

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_800 :
    Nat :=
  Nat.add ec85815_6426_1_758 ec85815_6426_1_771

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_811 :
    Nat :=
  Nat.add ec85815_6426_1_767 ec85815_6426_1_787

omit hf hc in
theorem ec85815_6426_1_874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_4 f)) ec85815_6426_1_546 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec85815_6426_1_4 f))) (Nat.mul n ec85815_6426_1_546) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_867 P C f ν (ec85815_6426_1_4 f) ec85815_6426_1_546

omit hf hc in
theorem ec85815_6426_1_883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_407) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_407 ec85815_6426_1_41 (ec85815_6426_1_851 P C f ν) (ec85815_6426_1_880 P C f ν)

omit hf hc in
theorem ec85815_6426_1_885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_407) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_407 ec85815_6426_1_41 (ec85815_6426_1_851 P C f ν) (ec85815_6426_1_880 P C f ν)

omit hf hc in
theorem ec85815_6426_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) ec85815_6426_1_261 ec85815_6426_1_574 → @Eq.{1} Real ec85815_6426_1_261 ec85815_6426_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_596 ec85815_6426_1_574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν ec85815_6426_1_41 ec85815_6426_1_261 ec85815_6426_1_596 ec85815_6426_1_574 (ec85815_6426_1_883 P C f ν)

omit hf hc in
theorem ec85815_6426_1_962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_376 ec85815_6426_1_261 (ec85815_6426_1_831 P C f ν) (ec85815_6426_1_945 P C f ν)

omit hf hc in
theorem ec85815_6426_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_371) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_371 (ec85815_6426_1_48 P) (ec85815_6426_1_815 P C f ν) (ec85815_6426_1_961 P C f ν)

omit hf hc in
theorem ec85815_6426_1_987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_108 P) ec85815_6426_1_567 → @Eq.{1} Real (ec85815_6426_1_108 P) (ec85815_6426_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_569 ec85815_6426_1_567) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (ec85815_6426_1_48 P) (ec85815_6426_1_108 P) ec85815_6426_1_569 ec85815_6426_1_567 (ec85815_6426_1_978 P C f ν)

omit hf hc in
theorem ec85815_6426_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_108 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_363) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_363 (ec85815_6426_1_108 P) (ec85815_6426_1_812 P C f ν) (ec85815_6426_1_980 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_85 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_353) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_353 (ec85815_6426_1_85 ν) (ec85815_6426_1_809 P C f ν) (ec85815_6426_1_995 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real ec85815_6426_1_261 ec85815_6426_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_596 ec85815_6426_1_574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_899 P C f ν (ec85815_6426_1_962 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_596 ec85815_6426_1_574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1024 P C f ν ec85815_6426_1_356

omit hf hc in
theorem ec85815_6426_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 30474239999)) ec85815_6426_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_709 Bool.false (nat_lit 30474239999) (ec85815_6426_1_1025 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_4 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_324) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_324 (ec85815_6426_1_4 f) (ec85815_6426_1_802 P C f ν) (ec85815_6426_1_1045 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_4 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_324) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_324 (ec85815_6426_1_4 f) (ec85815_6426_1_802 P C f ν) (ec85815_6426_1_1045 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_6426_1_4 f))) (Nat.mul (nat_lit 5) ec85815_6426_1_546) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_874 P C f ν (nat_lit 5) (ec85815_6426_1_1057 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_224 f) ec85815_6426_1_534 → @Eq.{1} Real (ec85815_6426_1_224 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_6426_1_4 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_551 ec85815_6426_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_6426_1_4 f)) (ec85815_6426_1_224 f) ec85815_6426_1_551 ec85815_6426_1_534 (ec85815_6426_1_1061 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_276 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_315) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_315 (ec85815_6426_1_276 P) (ec85815_6426_1_794 P C f ν) (ec85815_6426_1_1066 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_6426_1_476 → @Eq.{1} Real (ec85815_6426_1_276 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_539 ec85815_6426_1_476) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_870 P C f ν (ec85815_6426_1_276 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_6426_1_539 ec85815_6426_1_476 (ec85815_6426_1_1077 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_224 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_312) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_312 (ec85815_6426_1_224 f) (ec85815_6426_1_790 P C f ν) (ec85815_6426_1_1078 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_52 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_300 (ec85815_6426_1_52 P) (ec85815_6426_1_781 P C ν) (ec85815_6426_1_1103 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_147 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_291 (ec85815_6426_1_147 ν) (ec85815_6426_1_778 P C ν) (ec85815_6426_1_1116 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_85 ν)) ec85815_6426_1_565 → @Eq.{1} Real (ec85815_6426_1_147 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_85 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_522 ec85815_6426_1_565) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_870 P C f ν (ec85815_6426_1_147 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_85 ν)) ec85815_6426_1_522 ec85815_6426_1_565 (ec85815_6426_1_1125 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_108 P) (ec85815_6426_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_569 ec85815_6426_1_567) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_987 P C f ν (ec85815_6426_1_994 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_569 ec85815_6426_1_567) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1138 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit hf hc in
theorem ec85815_6426_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 101580799)) ec85815_6426_1_699) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_699 Bool.false (nat_lit 101580799) (ec85815_6426_1_1139 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_687 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_701 ec85815_6426_1_687) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_701 ec85815_6426_1_687 Bool.false Bool.false (ec85815_6426_1_1151 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_294 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_226 (ec85815_6426_1_294 P) (ec85815_6426_1_650 P) (ec85815_6426_1_1184 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_4 f) ec85815_6426_1_545 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_294 P) (ec85815_6426_1_4 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_492 ec85815_6426_1_545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_866 P C f ν (ec85815_6426_1_294 P) (ec85815_6426_1_4 f) ec85815_6426_1_492 ec85815_6426_1_545 (ec85815_6426_1_1192 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_68 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_201) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_201 (ec85815_6426_1_68 P) (ec85815_6426_1_607 P) (ec85815_6426_1_1197 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_6426_1_68 P))) (Nat.mul (nat_lit 300) ec85815_6426_1_480) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_867 P C f ν (ec85815_6426_1_68 P) ec85815_6426_1_480 (nat_lit 300) (ec85815_6426_1_1201 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_235 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_193) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_193 (ec85815_6426_1_235 P) (ec85815_6426_1_524 P) (ec85815_6426_1_1203 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_184) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_184 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_6426_1_484 (ec85815_6426_1_1208 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_184) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_184 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_6426_1_484 (ec85815_6426_1_1208 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_6426_1_469 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_869 P C f ν (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_6426_1_469 (ec85815_6426_1_1212 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_167 ec85815_6426_1_43 ec85815_6426_1_423 (ec85815_6426_1_1213 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 9) ec85815_6426_1_467) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_867 P C f ν (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_6426_1_467 (nat_lit 9) (ec85815_6426_1_1211 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_156 ec85815_6426_1_37 ec85815_6426_1_381 (ec85815_6426_1_1223 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_43)) ec85815_6426_1_457 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_869 P C f ν ec85815_6426_1_43 ec85815_6426_1_457 (ec85815_6426_1_1221 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_52 P) ec85815_6426_1_525 → @Eq.{1} Real (ec85815_6426_1_52 P) (ec85815_6426_1_9 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_469 ec85815_6426_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (ec85815_6426_1_9 P) (ec85815_6426_1_52 P) ec85815_6426_1_469 ec85815_6426_1_525 (ec85815_6426_1_1220 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_124 ec85815_6426_1_39 ec85815_6426_1_332 (ec85815_6426_1_1229 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_124 ec85815_6426_1_39 ec85815_6426_1_332 (ec85815_6426_1_1229 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) ec85815_6426_1_42 ec85815_6426_1_430 → @Eq.{1} Real ec85815_6426_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_457 ec85815_6426_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_43) ec85815_6426_1_42 ec85815_6426_1_457 ec85815_6426_1_430 (ec85815_6426_1_1230 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_39)) ec85815_6426_1_439 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_869 P C f ν ec85815_6426_1_39 ec85815_6426_1_439 (ec85815_6426_1_1235 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_6426_1_39)) (Nat.mul (nat_lit 6) ec85815_6426_1_442) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_867 P C f ν ec85815_6426_1_39 ec85815_6426_1_442 (nat_lit 6) (ec85815_6426_1_1236 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_33 ec85815_6426_1_42 ec85815_6426_1_164 (ec85815_6426_1_1242 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_37) ec85815_6426_1_449 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_6426_1_78 ec85815_6426_1_37)) (Nat.add ec85815_6426_1_454 ec85815_6426_1_449) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_863 P C f ν ec85815_6426_1_78 ec85815_6426_1_37 ec85815_6426_1_454 ec85815_6426_1_449 (ec85815_6426_1_1245 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) ec85815_6426_1_45 ec85815_6426_1_600 → @Eq.{1} Real ec85815_6426_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_439 ec85815_6426_1_600) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_39) ec85815_6426_1_45 ec85815_6426_1_439 ec85815_6426_1_600 (ec85815_6426_1_1244 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_147 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_85 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_522 ec85815_6426_1_565) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1129 P C f ν (ec85815_6426_1_1010 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_522 ec85815_6426_1_565) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1260 P C f ν (ec85815_6426_1_90 ν).1

omit hf hc in
theorem ec85815_6426_1_1264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_682) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_682 Bool.false (nat_lit 49) (ec85815_6426_1_1261 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add (nat_lit 0) ec85815_6426_1_419) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_865 P C f ν OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_94 (nat_lit 0) ec85815_6426_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_856 P C f ν)) (ec85815_6426_1_1257 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add (nat_lit 0) ec85815_6426_1_419) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1265 P C f ν OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_6426_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real ec85815_6426_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_439 ec85815_6426_1_600) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1253 P C f ν (ec85815_6426_1_859 P C f ν ec85815_6426_1_408 ec85815_6426_1_45 (ec85815_6426_1_853 P C f ν) (ec85815_6426_1_857 P C f ν))

omit hf hc in
theorem ec85815_6426_1_1268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_439 ec85815_6426_1_600) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1267 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2))

omit hf hc in
theorem ec85815_6426_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_224 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_6426_1_4 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_551 ec85815_6426_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1071 P C f ν (ec85815_6426_1_1088 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_551 ec85815_6426_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1270 P C f ν (ec85815_6426_1_175 f).2.1

omit hf hc in
theorem ec85815_6426_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 417113834682)) ec85815_6426_1_424) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_424 Bool.true (nat_lit 417113834682) (ec85815_6426_1_1266 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_651 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_686 ec85815_6426_1_651) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_686 ec85815_6426_1_651 Bool.false Bool.false (ec85815_6426_1_1264 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 99)) ec85815_6426_1_671) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_671 Bool.false (nat_lit 99) (ec85815_6426_1_1268 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_683 Bool.false (nat_lit 49) (ec85815_6426_1_1271 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_622 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_676 ec85815_6426_1_622) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_676 ec85815_6426_1_622 Bool.false Bool.false (ec85815_6426_1_1274 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_6426_1_294 P) (ec85815_6426_1_4 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_492 ec85815_6426_1_545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1199 P C f ν (ec85815_6426_1_1055 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_492 ec85815_6426_1_545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_1291 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_6426_1_285 P) f (ec85815_6426_1_401 P f hf) (ec85815_6426_1_289 P))

omit hf hc in
theorem ec85815_6426_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 449)) ec85815_6426_1_661) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_661 Bool.false (nat_lit 449) (ec85815_6426_1_1292 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_435 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_664 ec85815_6426_1_435) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_664 ec85815_6426_1_435 Bool.false Bool.true (ec85815_6426_1_1297 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_276 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_539 ec85815_6426_1_476) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1084 P C f ν (ec85815_6426_1_1222 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_539 ec85815_6426_1_476) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1305 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_6426_1_276 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 9) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_6426_1_230 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec85815_6426_1_213 Bool.false (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 9)))))

omit hf hc in
theorem ec85815_6426_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_654) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_654 Bool.false (nat_lit 49) (ec85815_6426_1_1307 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_711 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_656 ec85815_6426_1_711) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_656 ec85815_6426_1_711 Bool.false Bool.false (ec85815_6426_1_1309 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_52 P) (ec85815_6426_1_9 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_469 ec85815_6426_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1233 P C f ν (ec85815_6426_1_1114 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_469 ec85815_6426_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1316 P C f ν (ec85815_6426_1_2 P)

omit hf hc in
theorem ec85815_6426_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 399)) ec85815_6426_1_649) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_649 Bool.false (nat_lit 399) (ec85815_6426_1_1317 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_701 ec85815_6426_1_687) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1164 P C f ν (ec85815_6426_1_1275 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_6426_1_78 ec85815_6426_1_37)) (Nat.add ec85815_6426_1_454 ec85815_6426_1_449) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1252 P C f ν (ec85815_6426_1_1228 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_656 ec85815_6426_1_711) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1312 P C f ν (ec85815_6426_1_1037 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real ec85815_6426_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_457 ec85815_6426_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1238 P C f ν (ec85815_6426_1_1247 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_457 ec85815_6426_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1345 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 5))

omit hf hc in
theorem ec85815_6426_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) ec85815_6426_1_41 ec85815_6426_1_595 → @Eq.{1} Real ec85815_6426_1_41 ec85815_6426_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_623 ec85815_6426_1_595) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν ec85815_6426_1_171 ec85815_6426_1_41 ec85815_6426_1_623 ec85815_6426_1_595 (ec85815_6426_1_1342 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_787 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_767 ec85815_6426_1_787) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_767 ec85815_6426_1_787 Bool.false Bool.false (ec85815_6426_1_1343 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 101580799)) ec85815_6426_1_617) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_617 Bool.false (nat_lit 101580799) (ec85815_6426_1_1346 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real ec85815_6426_1_41 ec85815_6426_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_623 ec85815_6426_1_595) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1351 P C f ν (ec85815_6426_1_885 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_623 ec85815_6426_1_595) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1362 P C f ν ec85815_6426_1_177

omit hf hc in
theorem ec85815_6426_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 30474239999)) ec85815_6426_1_725) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_725 Bool.false (nat_lit 30474239999) (ec85815_6426_1_1363 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_750 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_726 ec85815_6426_1_750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_726 ec85815_6426_1_750 Bool.false Bool.false (ec85815_6426_1_1368 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_664 ec85815_6426_1_435) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_1299 P C f ν hf (ec85815_6426_1_1272 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_740 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_722 ec85815_6426_1_740) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_722 ec85815_6426_1_740 Bool.true Bool.true (ec85815_6426_1_1382 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_686 ec85815_6426_1_651) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1273 P C f ν (ec85815_6426_1_1320 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_771 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_758 ec85815_6426_1_771) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_758 ec85815_6426_1_771 Bool.false Bool.false (ec85815_6426_1_1387 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_676 ec85815_6426_1_622) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1276 P C f ν (ec85815_6426_1_1353 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_758 ec85815_6426_1_771) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1388 P C f ν (ec85815_6426_1_1334 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_800 ec85815_6426_1_811) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_800 ec85815_6426_1_811 Bool.false Bool.false (ec85815_6426_1_1400 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_726 ec85815_6426_1_750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1373 P C f ν (ec85815_6426_1_1389 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_767 ec85815_6426_1_787) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1352 P C f ν (ec85815_6426_1_1402 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_800 ec85815_6426_1_811) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1401 P C f ν (ec85815_6426_1_1407 P C f ν)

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

@[reducible] noncomputable def ec82752_1634_1_668 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_158

@[reducible] noncomputable def ec82752_1634_1_703 :
    Nat :=
  Nat.mul (nat_lit 1) ec82752_1634_1_668

@[reducible] noncomputable def ec82752_1634_1_890 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_487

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

@[reducible] noncomputable def ec91734_2311_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_68

@[reducible] noncomputable def ec91734_2311_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_68

@[reducible] noncomputable def ec91734_2311_1_92 :
    Nat :=
  ec91734_2311_1_84 (nat_lit 1)

@[reducible] noncomputable def ec91734_2311_1_149 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_2311_1_92

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


