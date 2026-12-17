-- Prove2me | Definitions.hex_b6.hex_8f.Def_OAIQ844VE530
-- name    : OAIQ844VE530
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:17:44.295792+00:00
-- url     : https://prove2.me/theorems/b68fa8ef-78f1-57eb-9318-3620dcbce4ec
-- title:
--   Definitions bundle OAIQ844VE530 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 134 declarations of OpenAI's Lean: 38 definitions and 96 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_369`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_402`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_437`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_509`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_551`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_707`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_416`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_417`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_419`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_429`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_497`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_506`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_511`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_512`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_513`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_515`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_516`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_521`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_535`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_552`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_557`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_558`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_564`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_583`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_587`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_591`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_659`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_663`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_670`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_673`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_692`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_703`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_704`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_733`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_734`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_742`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_743`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE520` and `OAIQ844VE521` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE541`, `OAIQ844VE543`, `OAIQ844VE544`, `OAIQ844VE545`, `OAIQ844VE546`, `OAIQ844VE549`, `OAIQ844VE552` and `OAIQ844VE553`.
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
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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
@[reducible] noncomputable def ec85815_6426_1_416 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_417 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_419 :
    Nat :=
  ec85815_6426_1_417 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_429 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_6426_1_419

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_497 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_243

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_506 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_511 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_512 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_277

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_513 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_277

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_515 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_284

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_516 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_284

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_521 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_530 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_308

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_535 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_312

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_552 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_342

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_557 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_345

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_558 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_345

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_564 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_353

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_583 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_389

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_587 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_591 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_395

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_659 :
    Nat :=
  Nat.add ec85815_6426_1_515 ec85815_6426_1_521

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_663 :
    Nat :=
  Nat.add ec85815_6426_1_535 ec85815_6426_1_511

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_670 :
    Nat :=
  Nat.add ec85815_6426_1_558 ec85815_6426_1_506

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_673 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_670

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_692 :
    Nat :=
  Nat.add ec85815_6426_1_552 ec85815_6426_1_557

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_703 :
    Nat :=
  Nat.add ec85815_6426_1_583 ec85815_6426_1_564

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_704 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_703

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_733 :
    Nat :=
  Nat.add ec85815_6426_1_663 ec85815_6426_1_530

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_734 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_733

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_742 :
    Nat :=
  Nat.add ec85815_6426_1_516 ec85815_6426_1_692

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_743 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_742

omit hf hc in
theorem ec85815_6426_1_855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)

omit hf hc in
theorem ec85815_6426_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)

omit hf hc in
theorem ec85815_6426_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)

omit hf hc in
theorem ec85815_6426_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)

omit hf hc in
theorem ec85815_6426_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_6426_1_856 P C f ν)

omit hf hc in
theorem ec85815_6426_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_408 (ec85815_6426_1_853 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_408 ec85815_6426_1_45 (ec85815_6426_1_853 P C f ν) (ec85815_6426_1_857 P C f ν)

omit hf hc in
theorem ec85815_6426_1_884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_407 (ec85815_6426_1_851 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_407 ec85815_6426_1_41 (ec85815_6426_1_851 P C f ν) (ec85815_6426_1_880 P C f ν)

omit hf hc in
theorem ec85815_6426_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_395 (ec85815_6426_1_850 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_395 (ec85815_6426_1_295 P) (ec85815_6426_1_850 P C f ν) (ec85815_6426_1_884 P C f ν)

omit hf hc in
theorem ec85815_6426_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_392 (ec85815_6426_1_847 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_392 (ec85815_6426_1_340 f) (ec85815_6426_1_847 P C f ν) (ec85815_6426_1_904 P C f ν)

omit hf hc in
theorem ec85815_6426_1_919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_340 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_392 (ec85815_6426_1_340 f) (ec85815_6426_1_847 P C f ν) (ec85815_6426_1_904 P C f ν)

omit hf hc in
theorem ec85815_6426_1_927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_282 P C ν) ec85815_6426_1_512 → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_340 f) (ec85815_6426_1_282 P C ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_587 ec85815_6426_1_512) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_865 P C f ν (ec85815_6426_1_340 f) (ec85815_6426_1_282 P C ν) ec85815_6426_1_587 ec85815_6426_1_512 (ec85815_6426_1_919 P C f ν)

omit hf hc in
theorem ec85815_6426_1_932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_384 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_389) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_389 (ec85815_6426_1_384 P C f) (ec85815_6426_1_844 P C f ν) (ec85815_6426_1_917 P C f ν)

omit hf hc in
theorem ec85815_6426_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_389 (ec85815_6426_1_844 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_389 (ec85815_6426_1_384 P C f) (ec85815_6426_1_844 P C f ν) (ec85815_6426_1_917 P C f ν)

omit hf hc in
theorem ec85815_6426_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_85 ν) ec85815_6426_1_564 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_384 P C f) (ec85815_6426_1_85 ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_583 ec85815_6426_1_564) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_866 P C f ν (ec85815_6426_1_384 P C f) (ec85815_6426_1_85 ν) ec85815_6426_1_583 ec85815_6426_1_564 (ec85815_6426_1_932 P C f ν)

omit hf hc in
theorem ec85815_6426_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_379 (ec85815_6426_1_843 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_379 (ec85815_6426_1_121 P) (ec85815_6426_1_843 P C f ν) (ec85815_6426_1_933 P C f ν)

omit hf hc in
theorem ec85815_6426_1_961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_376 (ec85815_6426_1_831 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_376 ec85815_6426_1_261 (ec85815_6426_1_831 P C f ν) (ec85815_6426_1_945 P C f ν)

omit hf hc in
theorem ec85815_6426_1_980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_371 (ec85815_6426_1_815 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_371 (ec85815_6426_1_48 P) (ec85815_6426_1_815 P C f ν) (ec85815_6426_1_961 P C f ν)

omit hf hc in
theorem ec85815_6426_1_995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_363 (ec85815_6426_1_812 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_363 (ec85815_6426_1_108 P) (ec85815_6426_1_812 P C f ν) (ec85815_6426_1_980 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_353 (ec85815_6426_1_809 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_353 (ec85815_6426_1_85 ν) (ec85815_6426_1_809 P C f ν) (ec85815_6426_1_995 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_85 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_353) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_353 (ec85815_6426_1_85 ν) (ec85815_6426_1_809 P C f ν) (ec85815_6426_1_995 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_161 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_345) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_345 (ec85815_6426_1_161 P C) (ec85815_6426_1_807 P C f ν) (ec85815_6426_1_1011 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_161 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_345) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_345 (ec85815_6426_1_161 P C) (ec85815_6426_1_807 P C f ν) (ec85815_6426_1_1011 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_345 (ec85815_6426_1_807 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_345 (ec85815_6426_1_161 P C) (ec85815_6426_1_807 P C f ν) (ec85815_6426_1_1011 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_327 P C) ec85815_6426_1_506 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_161 P C) (ec85815_6426_1_327 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_558 ec85815_6426_1_506) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_866 P C f ν (ec85815_6426_1_161 P C) (ec85815_6426_1_327 P C) ec85815_6426_1_558 ec85815_6426_1_506 (ec85815_6426_1_1030 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_47 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_342 (ec85815_6426_1_47 P) (ec85815_6426_1_804 P C f ν) (ec85815_6426_1_1032 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_342 (ec85815_6426_1_804 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_342 (ec85815_6426_1_47 P) (ec85815_6426_1_804 P C f ν) (ec85815_6426_1_1032 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_161 P C) ec85815_6426_1_557 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_47 P) (ec85815_6426_1_161 P C)) (Nat.add ec85815_6426_1_552 ec85815_6426_1_557) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_864 P C f ν (ec85815_6426_1_47 P) (ec85815_6426_1_161 P C) ec85815_6426_1_552 ec85815_6426_1_557 (ec85815_6426_1_1043 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_324 (ec85815_6426_1_802 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_324 (ec85815_6426_1_4 f) (ec85815_6426_1_802 P C f ν) (ec85815_6426_1_1045 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_320 (ec85815_6426_1_798 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_320 (ec85815_6426_1_223 f) (ec85815_6426_1_798 P C f ν) (ec85815_6426_1_1056 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_315 (ec85815_6426_1_794 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_315 (ec85815_6426_1_276 P) (ec85815_6426_1_794 P C f ν) (ec85815_6426_1_1066 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_224 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_312) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_312 (ec85815_6426_1_224 f) (ec85815_6426_1_790 P C f ν) (ec85815_6426_1_1078 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_312 (ec85815_6426_1_790 P C f ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_312 (ec85815_6426_1_224 f) (ec85815_6426_1_790 P C f ν) (ec85815_6426_1_1078 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_131 P C)) ec85815_6426_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_224 f) (ec85815_6426_1_131 P C))) (Nat.add ec85815_6426_1_535 ec85815_6426_1_511) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_863 P C f ν (ec85815_6426_1_224 f) (ec85815_6426_1_131 P C) ec85815_6426_1_535 ec85815_6426_1_511 (ec85815_6426_1_1087 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_308 (ec85815_6426_1_785 P C ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_308 (ec85815_6426_1_283 P C f) (ec85815_6426_1_785 P C ν) (ec85815_6426_1_1089 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_283 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_308) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_308 (ec85815_6426_1_283 P C f) (ec85815_6426_1_785 P C ν) (ec85815_6426_1_1089 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_6426_1_384 P C f) (ec85815_6426_1_85 ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_583 ec85815_6426_1_564) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_943 P C f ν (ec85815_6426_1_1012 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_300 (ec85815_6426_1_781 P C ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_300 (ec85815_6426_1_52 P) (ec85815_6426_1_781 P C ν) (ec85815_6426_1_1103 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_291 (ec85815_6426_1_778 P C ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_291 (ec85815_6426_1_147 ν) (ec85815_6426_1_778 P C ν) (ec85815_6426_1_1116 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_147 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_291 (ec85815_6426_1_147 ν) (ec85815_6426_1_778 P C ν) (ec85815_6426_1_1116 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_583 ec85815_6426_1_564) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_6426_1_1113 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_6426_1_377 P C f) (ec85815_6426_1_46 ν) (@And.left (@LE.le.{0} Real Real.instLE (ec85815_6426_1_155 (ec85815_6426_1_273 P C f) ec85815_6426_1_215) (ec85815_6426_1_46 ν)) (@LE.le.{0} Real Real.instLE (ec85815_6426_1_46 ν) (ec85815_6426_1_273 P C f)) (@And.right (@LE.le.{0} Real Real.instLE (ec85815_6426_1_44 m) (ec85815_6426_1_155 (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))) (ec85815_6426_1_205 f))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_155 (ec85815_6426_1_273 P C f) ec85815_6426_1_215) (ec85815_6426_1_46 ν)) (@LE.le.{0} Real Real.instLE (ec85815_6426_1_46 ν) (ec85815_6426_1_273 P C f))) (@And.right (@LE.le.{0} Real Real.instLE (ec85815_6426_1_155 (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec85815_6426_1_63)))) (ec85815_6426_1_205 f)) (ec85815_6426_1_44 m)) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_44 m) (ec85815_6426_1_155 (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))) (ec85815_6426_1_205 f))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_155 (ec85815_6426_1_273 P C f) ec85815_6426_1_215) (ec85815_6426_1_46 ν)) (@LE.le.{0} Real Real.instLE (ec85815_6426_1_46 ν) (ec85815_6426_1_273 P C f)))) hc))) (ec85815_6426_1_122 (ec85815_6426_1_507 P C f) ec85815_6426_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_377 P C f) (nat_lit 0) ec85815_6426_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_6426_1_518 P C f)) (ec85815_6426_1_519 P C f ec85815_6426_1_15 (ec85815_6426_1_377 P C f) (ec85815_6426_1_298 P C f) (ec85815_6426_1_517 P C f)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_518 P C f) ec85815_6426_1_140 ec85815_6426_1_216 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_6426_1_518 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_273 P C f) (nat_lit 0) ec85815_6426_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_518 P C f)) (ec85815_6426_1_520 P C f (nat_lit 1) (ec85815_6426_1_273 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_6426_1_727 P C f)) (ec85815_6426_1_685 P C f hf)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_6426_1_518 P C f) (ec85815_6426_1_273 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_6426_1_377 P C f)) ec85815_6426_1_106 ec85815_6426_1_172 (ec85815_6426_1_519 P C f (nat_lit 1) (ec85815_6426_1_273 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_6426_1_727 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_6426_1_518 P C f) (ec85815_6426_1_377 P C f) ec85815_6426_1_143 (nat_lit 2) (ec85815_6426_1_520 P C f ec85815_6426_1_15 (ec85815_6426_1_377 P C f) (ec85815_6426_1_298 P C f) (ec85815_6426_1_517 P C f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_6426_1_377 P C f) (ec85815_6426_1_273 P C f) Bool.false (nat_lit 1) (nat_lit 1) (ec85815_6426_1_444 P C f))))))

omit hf hc in
theorem ec85815_6426_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_212 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_284 (ec85815_6426_1_212 P C) (ec85815_6426_1_775 P C ν) (ec85815_6426_1_1123 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_284 (ec85815_6426_1_775 P C ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_284 (ec85815_6426_1_212 P C) (ec85815_6426_1_775 P C ν) (ec85815_6426_1_1123 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_212 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_284 (ec85815_6426_1_212 P C) (ec85815_6426_1_775 P C ν) (ec85815_6426_1_1123 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_703) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_703 Bool.false (nat_lit 49) (ec85815_6426_1_1126 P C f m ν hf hc)

omit hf hc in
theorem ec85815_6426_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_147 ν) ec85815_6426_1_521 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_212 P C) (ec85815_6426_1_147 ν)) (Nat.add ec85815_6426_1_515 ec85815_6426_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_864 P C f ν (ec85815_6426_1_212 P C) (ec85815_6426_1_147 ν) ec85815_6426_1_515 ec85815_6426_1_521 (ec85815_6426_1_1132 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_47 P) (ec85815_6426_1_161 P C)) ec85815_6426_1_692 → @Eq.{1} Real (ec85815_6426_1_212 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_47 P) (ec85815_6426_1_161 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_516 ec85815_6426_1_692) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_870 P C f ν (ec85815_6426_1_212 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_47 P) (ec85815_6426_1_161 P C)) ec85815_6426_1_516 ec85815_6426_1_692 (ec85815_6426_1_1134 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_282 P C ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_277) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_277 (ec85815_6426_1_282 P C ν) (ec85815_6426_1_768 P C) (ec85815_6426_1_1133 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_282 P C ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_277) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_277 (ec85815_6426_1_282 P C ν) (ec85815_6426_1_768 P C) (ec85815_6426_1_1133 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_277 (ec85815_6426_1_768 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_277 (ec85815_6426_1_282 P C ν) (ec85815_6426_1_768 P C) (ec85815_6426_1_1133 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_673 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_704 ec85815_6426_1_673) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_704 ec85815_6426_1_673 Bool.false Bool.false (ec85815_6426_1_1136 P C f m ν hf hc)

omit hf hc in
theorem ec85815_6426_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_212 P C) (ec85815_6426_1_147 ν)) ec85815_6426_1_659 → @Eq.{1} Real (ec85815_6426_1_282 P C ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_212 P C) (ec85815_6426_1_147 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_513 ec85815_6426_1_659) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_870 P C f ν (ec85815_6426_1_282 P C ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_212 P C) (ec85815_6426_1_147 ν)) ec85815_6426_1_513 ec85815_6426_1_659 (ec85815_6426_1_1145 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_267 (ec85815_6426_1_763 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_267 (ec85815_6426_1_131 P C) (ec85815_6426_1_763 P C) (ec85815_6426_1_1146 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_131 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_267 (ec85815_6426_1_131 P C) (ec85815_6426_1_763 P C) (ec85815_6426_1_1146 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_264 (ec85815_6426_1_749 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_264 (ec85815_6426_1_288 P) (ec85815_6426_1_749 P C) (ec85815_6426_1_1155 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_327 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_259 (ec85815_6426_1_327 P C) (ec85815_6426_1_728 P) (ec85815_6426_1_1169 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_259 (ec85815_6426_1_728 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_259 (ec85815_6426_1_327 P C) (ec85815_6426_1_728 P) (ec85815_6426_1_1169 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_286 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_243 (ec85815_6426_1_286 P) (ec85815_6426_1_696 P) (ec85815_6426_1_1179 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_243 (ec85815_6426_1_696 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_243 (ec85815_6426_1_286 P) (ec85815_6426_1_696 P) (ec85815_6426_1_1179 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) ec85815_6426_1_136 ec85815_6426_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_293 P) ec85815_6426_1_136) (Nat.add ec85815_6426_1_497 ec85815_6426_1_429) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_864 P C f ν (ec85815_6426_1_293 P) ec85815_6426_1_136 ec85815_6426_1_497 ec85815_6426_1_429 (ec85815_6426_1_1182 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_226 (ec85815_6426_1_650 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_226 (ec85815_6426_1_294 P) (ec85815_6426_1_650 P) (ec85815_6426_1_1184 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_219 (ec85815_6426_1_631 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_219 (ec85815_6426_1_73 P) (ec85815_6426_1_631 P) (ec85815_6426_1_1193 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_201 (ec85815_6426_1_607 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_201 (ec85815_6426_1_68 P) (ec85815_6426_1_607 P) (ec85815_6426_1_1197 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_47 P) (ec85815_6426_1_161 P C)) (Nat.add ec85815_6426_1_552 ec85815_6426_1_557) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1053 P C f ν (ec85815_6426_1_1031 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_193 (ec85815_6426_1_524 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_193 (ec85815_6426_1_235 P) (ec85815_6426_1_524 P) (ec85815_6426_1_1203 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LT.lt.{0} Real Real.instLT (ec85815_6426_1_340 f) (ec85815_6426_1_282 P C ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_587 ec85815_6426_1_512) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_927 P C f ν (ec85815_6426_1_1144 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_184 ec85815_6426_1_484 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_184 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_6426_1_484 (ec85815_6426_1_1208 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_167 ec85815_6426_1_423 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_167 ec85815_6426_1_43 ec85815_6426_1_423 (ec85815_6426_1_1213 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_156 ec85815_6426_1_381 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_156 ec85815_6426_1_37 ec85815_6426_1_381 (ec85815_6426_1_1223 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_124 ec85815_6426_1_332 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_124 ec85815_6426_1_39 ec85815_6426_1_332 (ec85815_6426_1_1229 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_61 ec85815_6426_1_221 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_61 ec85815_6426_1_227 ec85815_6426_1_221 (ec85815_6426_1_1237 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν) ec85815_6426_1_33 ec85815_6426_1_164 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_858 P C f ν ec85815_6426_1_33 ec85815_6426_1_42 ec85815_6426_1_164 (ec85815_6426_1_1242 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6176709667332)) (ec85815_6426_1_1246 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_6426_1_94) (Nat.mul (nat_lit 1048576) ec85815_6426_1_419) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_868 P C f ν ec85815_6426_1_94 ec85815_6426_1_419 (nat_lit 1048576) (ec85815_6426_1_1257 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_6426_1_161 P C) (ec85815_6426_1_327 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_558 ec85815_6426_1_506) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1039 P C f ν (ec85815_6426_1_1177 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_224 f) (ec85815_6426_1_131 P C))) (Nat.add ec85815_6426_1_535 ec85815_6426_1_511) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1099 P C f ν (ec85815_6426_1_1156 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_283 P C f) ec85815_6426_1_530 → @Eq.{1} Real (ec85815_6426_1_283 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_224 f) (ec85815_6426_1_131 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_663 ec85815_6426_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_224 f) (ec85815_6426_1_131 P C)) (ec85815_6426_1_283 P C f) ec85815_6426_1_663 ec85815_6426_1_530 (ec85815_6426_1_1290 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_212 P C) (ec85815_6426_1_147 ν)) (Nat.add ec85815_6426_1_515 ec85815_6426_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1140 P C f ν (ec85815_6426_1_1124 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_212 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_47 P) (ec85815_6426_1_161 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_516 ec85815_6426_1_692) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1141 P C f ν (ec85815_6426_1_1205 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_293 P) ec85815_6426_1_136) (Nat.add ec85815_6426_1_497 ec85815_6426_1_429) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1190 P C f ν (ec85815_6426_1_1263 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_283 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_224 f) (ec85815_6426_1_131 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_663 ec85815_6426_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1294 P C f ν (ec85815_6426_1_1104 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_663 ec85815_6426_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_1338 P C f ν ((ec85815_6426_1_260 P C f).2.2.2.2.2.2.2.2.2.2.1 (ec85815_6426_1_685 P C f hf))

omit hf hc in
theorem ec85815_6426_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_733) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_733 Bool.false (nat_lit 49) (ec85815_6426_1_1339 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_743 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_734 ec85815_6426_1_743) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_734 ec85815_6426_1_743 Bool.false Bool.false (ec85815_6426_1_1341 P C f ν hf)

omit hf hc in
theorem ec85815_6426_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_282 P C ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_212 P C) (ec85815_6426_1_147 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_513 ec85815_6426_1_659) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1154 P C f ν (ec85815_6426_1_1296 P C f ν)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {C : Setup P}

/-! ## Batching and composition -/

section

variable {M I J : Type} [Fintype I] [Fintype J] {e d : ℝ}

/-- Composing elementary repairs with additive costs. -/
lemma word_p0 {j : Label P}
    {S : Set (Mask P)} {g : I → Mask P} {z : Mask P} {n : ℕ}
    (move : ∀ a ∈ S, Match g (fun i => g i * a) d ∧ IdentityTransport C j g (fun i => g i * a) e)
    (hz : z ∈ S ^ n) :
    IdentityTransport C j g (fun i => g i * z) (n * (e + 2 * d)) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    simpa [hz] using IdentityTransport.refl C j g
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨m, trip⟩ := move a ha
    -- Adjust the remaining corrections to start after the first shift.
    simp only [← mul_assoc]
    refine (trip.trans (IdentityTransport.rematch (· * b) m.symm (ih hb))).mono ?_
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

end

/-! ## The padded list -/

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

omit hL in
theorem ec47247_3649_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

theorem ec82752_1634_1_102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Prop (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) True :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @eq_self.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

theorem ec82752_1634_1_129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {a₁ a₂ : Int} (f : Int → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing), @Eq.{1} Int a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @congrArg.{1, 1} Int (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)

@[reducible] noncomputable def ec82752_1634_1_369 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_350

@[reducible] noncomputable def ec82752_1634_1_402 :
    Nat :=
  ec82752_1634_1_369 ec82752_1634_1_1

@[reducible] noncomputable def ec82752_1634_1_437 :
    Nat :=
  ec82752_1634_1_369 ec82752_1634_1_85

@[reducible] noncomputable def ec82752_1634_1_509 :
    Nat :=
  ec82752_1634_1_369 ec82752_1634_1_266

@[reducible] noncomputable def ec82752_1634_1_551 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_543

@[reducible] noncomputable def ec82752_1634_1_707 :
    Nat :=
  Nat.add ec82752_1634_1_402 ec82752_1634_1_437

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


