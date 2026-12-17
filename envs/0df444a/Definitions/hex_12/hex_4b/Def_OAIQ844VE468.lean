-- Prove2me | Definitions.hex_12.hex_4b.Def_OAIQ844VE468
-- name    : OAIQ844VE468
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:09:08.637944+00:00
-- url     : https://prove2.me/theorems/124b7711-9971-5168-9331-1720c4880748
-- title:
--   Definitions bundle OAIQ844VE468 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 153 declarations of OpenAI's Lean: 52 definitions and 101 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_368`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_385`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_393`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_399`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_406`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_413`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_431`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_437`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_449`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_487`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_515`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_519`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_523`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_531`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_532`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_537`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_553`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_564`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_599`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_607`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_626`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_628`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_636`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_645`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_655`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_661`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_666`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_669`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_674`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_681`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_708`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_710`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_713`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_714`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_716`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_717`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_719`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_721`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_722`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_725` and 12 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE454`, `OAIQ844VE456`, `OAIQ844VE457` and `OAIQ844VE458` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE476`, `OAIQ844VE477` and `OAIQ844VE478`.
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
import Definitions.hex_44.hex_a8.Def_OAIQ844VE454
import Definitions.hex_5b.hex_1c.Def_OAIQ844VE456
import Definitions.hex_52.hex_c4.Def_OAIQ844VE457
import Definitions.hex_1b.hex_59.Def_OAIQ844VE458

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_3236_1_368 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_385 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_100

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_393 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_3236_1_385

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_399 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_133

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_406 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_3236_1_399

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_413 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_431 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_186

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_437 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_449 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_487 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_251

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_515 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_519 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_285

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_523 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_3236_1_515

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_531 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_532 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_3236_1_531

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_537 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_296

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_553 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_337

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_564 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_3236_1_553

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_599 :
    Nat :=
  Nat.add ec85815_3236_1_368 ec85815_3236_1_379

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_607 :
    Nat :=
  ec85815_3236_1_23 ec85815_3236_1_599

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_626 :
    Nat :=
  Nat.add ec85815_3236_1_406 ec85815_3236_1_389

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_628 :
    Nat :=
  Nat.add ec85815_3236_1_393 ec85815_3236_1_412

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_636 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21990232538742783)) ec85815_3236_1_626

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_645 :
    Nat :=
  ec85815_3236_1_6 ec85815_3236_1_628

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_655 :
    Nat :=
  Nat.add ec85815_3236_1_413 ec85815_3236_1_410

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_661 :
    Nat :=
  ec85815_3236_1_6 ec85815_3236_1_655

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_666 :
    Nat :=
  Nat.add ec85815_3236_1_431 ec85815_3236_1_424

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_669 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_666

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_674 :
    Nat :=
  Nat.add ec85815_3236_1_449 ec85815_3236_1_439

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_681 :
    Nat :=
  ec85815_3236_1_3 ec85815_3236_1_674

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_708 :
    Nat :=
  Nat.add ec85815_3236_1_437 ec85815_3236_1_530

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_710 :
    Nat :=
  Nat.add ec85815_3236_1_519 ec85815_3236_1_463

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_713 :
    Nat :=
  ec85815_3236_1_3 ec85815_3236_1_708

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_714 :
    Nat :=
  Nat.add ec85815_3236_1_487 ec85815_3236_1_508

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_716 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_710

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_717 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_714

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_719 :
    Nat :=
  Nat.add ec85815_3236_1_532 ec85815_3236_1_468

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_721 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_719

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_722 :
    Nat :=
  Nat.add ec85815_3236_1_523 ec85815_3236_1_509

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_725 :
    Nat :=
  Nat.add ec85815_3236_1_537 ec85815_3236_1_498

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_727 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215)) ec85815_3236_1_722

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_729 :
    Nat :=
  ec85815_3236_1_24 ec85815_3236_1_725

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_751 :
    Nat :=
  Nat.add ec85815_3236_1_564 ec85815_3236_1_551

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_754 :
    Nat :=
  ec85815_3236_1_24 ec85815_3236_1_751

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_805 :
    Nat :=
  Nat.add ec85815_3236_1_636 ec85815_3236_1_661

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_831 :
    Nat :=
  Nat.add ec85815_3236_1_645 ec85815_3236_1_727

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_834 :
    Nat :=
  Nat.add ec85815_3236_1_681 ec85815_3236_1_717

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_846 :
    Nat :=
  Nat.add ec85815_3236_1_716 ec85815_3236_1_721

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_859 :
    Nat :=
  Nat.add ec85815_3236_1_607 ec85815_3236_1_805

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_876 :
    Nat :=
  Nat.add ec85815_3236_1_669 ec85815_3236_1_834

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_902 :
    Nat :=
  Nat.add ec85815_3236_1_831 ec85815_3236_1_846

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_953 :
    Nat :=
  Nat.add ec85815_3236_1_876 ec85815_3236_1_902

omit hf hc in
theorem ec85815_3236_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) ec85815_3236_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_160 P).1 (ec85815_3236_1_975 P)

omit hf hc in
theorem ec85815_3236_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_432 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_95 (ec85815_3236_1_619 P f) (Nat.add ec85815_3236_1_141 ec85815_3236_1_170) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_432 P f) (nat_lit 0) ec85815_3236_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_3236_1_657 P f)) (ec85815_3236_1_648 P f ec85815_3236_1_16 (ec85815_3236_1_432 P f) (ec85815_3236_1_339 P f) (ec85815_3236_1_647 P f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_3236_1_657 P f) ec85815_3236_1_141 ec85815_3236_1_170 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_3236_1_657 P f) ec85815_3236_1_110 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_3236_1_657 P f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_310 P f) (nat_lit 0) ec85815_3236_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_3236_1_657 P f)) (ec85815_3236_1_649 P f (nat_lit 1) (ec85815_3236_1_310 P f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_3236_1_861 P f)) ((ec85815_3236_1_193 f (ec85815_3236_1_211 P)).1 (ec85815_3236_1_683 P f hf) (ec85815_3236_1_978 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_3236_1_657 P f) (ec85815_3236_1_327 P f) (ec85815_3236_1_432 P f) ec85815_3236_1_116 ec85815_3236_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_3236_1_657 P f) (ec85815_3236_1_310 P f) ec85815_3236_1_93 (nat_lit 2) (ec85815_3236_1_648 P f (nat_lit 1) (ec85815_3236_1_310 P f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_3236_1_861 P f))) (ec85815_3236_1_649 P f ec85815_3236_1_16 (ec85815_3236_1_432 P f) (ec85815_3236_1_339 P f) (ec85815_3236_1_647 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec85815_3236_1_168 f) (ec85815_3236_1_313 P) (ec85815_3236_1_226 P) (ec85815_3236_1_432 P f) (ec85815_3236_1_327 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec85815_3236_1_230 f (ec85815_3236_1_313 P)) (ec85815_3236_1_432 P f) (ec85815_3236_1_492 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_3236_1_168 f) (ec85815_3236_1_313 P) (ec85815_3236_1_254 f) (ec85815_3236_1_377 P) (ec85815_3236_1_492 P f) (ec85815_3236_1_177 f) (ec85815_3236_1_322 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec85815_3236_1_168 f) ec85815_3236_1_62 (ec85815_3236_1_377 P) (ec85815_3236_1_377 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec85815_3236_1_377 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_3236_1_313 P) (ec85815_3236_1_168 f) (ec85815_3236_1_377 P) (ec85815_3236_1_254 f) (ec85815_3236_1_492 P f) (ec85815_3236_1_322 P) (ec85815_3236_1_177 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec85815_3236_1_168 f) (ec85815_3236_1_377 P) ec85815_3236_1_62 (ec85815_3236_1_377 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec85815_3236_1_377 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec85815_3236_1_168 f) (nat_lit 2) (ec85815_3236_1_211 P) (ec85815_3236_1_310 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec85815_3236_1_310 P f))) (ec85815_3236_1_602 P))))

omit hf hc in
theorem ec85815_3236_1_1054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_3236_1_35 ec85815_3236_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_564 ec85815_3236_1_551) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f ec85815_3236_1_70 ec85815_3236_1_35 ec85815_3236_1_564 ec85815_3236_1_551 (ec85815_3236_1_967 P C f ec85815_3236_1_31 ec85815_3236_1_553 (nat_lit 6) (ec85815_3236_1_956 P C f ec85815_3236_1_337 ec85815_3236_1_31 (ec85815_3236_1_934 P C f) (ec85815_3236_1_955 P C f))) (ec85815_3236_1_959 P C f ec85815_3236_1_318 ec85815_3236_1_35 (ec85815_3236_1_928 P C f) (ec85815_3236_1_1025 P C f))

omit hf hc in
theorem ec85815_3236_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_564 ec85815_3236_1_551) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1054 P C f ec85815_3236_1_102

omit hf hc in
theorem ec85815_3236_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 6597069761622834431)) ec85815_3236_1_751) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_751 Bool.false (nat_lit 6597069761622834431) (ec85815_3236_1_1055 P C f)

omit hf hc in
theorem ec85815_3236_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_94 P) ec85815_3236_1_498 → @LE.le.{0} Real Real.instLE ec85815_3236_1_240 (ec85815_3236_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_537 ec85815_3236_1_498) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_968 P C f ec85815_3236_1_240 (ec85815_3236_1_94 P) ec85815_3236_1_537 ec85815_3236_1_498 (ec85815_3236_1_1056 P C f)

omit hf hc in
theorem ec85815_3236_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_7 f))) (Nat.mul (nat_lit 5) ec85815_3236_1_531) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f (ec85815_3236_1_7 f) ec85815_3236_1_531 (nat_lit 5) (ec85815_3236_1_1068 P C f)

omit hf hc in
theorem ec85815_3236_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_187 f) ec85815_3236_1_468 → @Eq.{1} Real (ec85815_3236_1_187 f) (ec85815_3236_1_53 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_532 ec85815_3236_1_468) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (ec85815_3236_1_53 f) (ec85815_3236_1_187 f) ec85815_3236_1_532 ec85815_3236_1_468 (ec85815_3236_1_1075 P C f)

omit hf hc in
theorem ec85815_3236_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_264 P)) ec85815_3236_1_463 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_264 P)) (ec85815_3236_1_59 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_519 ec85815_3236_1_463) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (ec85815_3236_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_264 P)) ec85815_3236_1_519 ec85815_3236_1_463 (ec85815_3236_1_1079 P C f)

omit hf hc in
theorem ec85815_3236_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_32 P))) (Nat.mul (nat_lit 2) ec85815_3236_1_515) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f (ec85815_3236_1_32 P) ec85815_3236_1_515 (nat_lit 2) (ec85815_3236_1_1093 P C f)

omit hf hc in
theorem ec85815_3236_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_202 P) ec85815_3236_1_509 → @Eq.{1} Real (ec85815_3236_1_202 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_523 ec85815_3236_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_32 P)) (ec85815_3236_1_202 P) ec85815_3236_1_523 ec85815_3236_1_509 (ec85815_3236_1_1102 P C f)

omit hf hc in
theorem ec85815_3236_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_117 P) ec85815_3236_1_508 → @Eq.{1} Real (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_487 ec85815_3236_1_508) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_3236_1_957 P C f) (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) ec85815_3236_1_487 ec85815_3236_1_508 (ec85815_3236_1_1139 P C f)

omit hf hc in
theorem ec85815_3236_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_272 P) ec85815_3236_1_439 → @Eq.{1} Real (ec85815_3236_1_272 P) (ec85815_3236_1_264 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_449 ec85815_3236_1_439) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (ec85815_3236_1_264 P) (ec85815_3236_1_272 P) ec85815_3236_1_449 ec85815_3236_1_439 (ec85815_3236_1_1207 P C f)

omit hf hc in
theorem ec85815_3236_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_7 f) ec85815_3236_1_530 → @LE.le.{0} Real Real.instLE (ec85815_3236_1_272 P) (ec85815_3236_1_7 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_437 ec85815_3236_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_968 P C f (ec85815_3236_1_272 P) (ec85815_3236_1_7 f) ec85815_3236_1_437 ec85815_3236_1_530 (ec85815_3236_1_1220 P C f)

omit hf hc in
theorem ec85815_3236_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_206 P) ec85815_3236_1_424 → @Eq.{1} Real (ec85815_3236_1_206 P) (ec85815_3236_1_173 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_431 ec85815_3236_1_424) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (ec85815_3236_1_173 P) (ec85815_3236_1_206 P) ec85815_3236_1_431 ec85815_3236_1_424 (ec85815_3236_1_1232 P C f)

omit hf hc in
theorem ec85815_3236_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE ec85815_3236_1_240 (ec85815_3236_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_537 ec85815_3236_1_498) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1064 P C f (ec85815_3236_1_1125 P C f)

omit hf hc in
theorem ec85815_3236_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_101 P C) ec85815_3236_1_479 → @LE.le.{0} Real Real.instLE (ec85815_3236_1_206 P) (ec85815_3236_1_101 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_421 ec85815_3236_1_479) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_968 P C f (ec85815_3236_1_206 P) (ec85815_3236_1_101 P C) ec85815_3236_1_421 ec85815_3236_1_479 (ec85815_3236_1_1251 P C f)

omit hf hc in
theorem ec85815_3236_1_1263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_243 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_159 (ec85815_3236_1_243 P) (ec85815_3236_1_709 P) (ec85815_3236_1_1253 P C f)

omit hf hc in
theorem ec85815_3236_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_255 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_149 (ec85815_3236_1_255 P) (ec85815_3236_1_610 P) (ec85815_3236_1_1264 P C f)

omit hf hc in
theorem ec85815_3236_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_255 P) ec85815_3236_1_410 → @Eq.{1} Real (ec85815_3236_1_255 P) (ec85815_3236_1_243 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_413 ec85815_3236_1_410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (ec85815_3236_1_243 P) (ec85815_3236_1_255 P) ec85815_3236_1_413 ec85815_3236_1_410 (ec85815_3236_1_1263 P C f)

omit hf hc in
theorem ec85815_3236_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_42 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_133 (ec85815_3236_1_42 P) (ec85815_3236_1_569 P) (ec85815_3236_1_1275 P C f)

omit hf hc in
theorem ec85815_3236_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_32 P) ec85815_3236_1_516 → @LE.le.{0} Real Real.instLE (ec85815_3236_1_255 P) (ec85815_3236_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_409 ec85815_3236_1_516) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_968 P C f (ec85815_3236_1_255 P) (ec85815_3236_1_32 P) ec85815_3236_1_409 ec85815_3236_1_516 (ec85815_3236_1_1273 P C f)

omit hf hc in
theorem ec85815_3236_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_3236_1_42 P))) (Nat.mul (nat_lit 300) ec85815_3236_1_399) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f (ec85815_3236_1_42 P) ec85815_3236_1_399 (nat_lit 300) (ec85815_3236_1_1281 P C f)

omit hf hc in
theorem ec85815_3236_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_205 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_113 (ec85815_3236_1_205 P) (ec85815_3236_1_435 P) (ec85815_3236_1_1282 P C f)

omit hf hc in
theorem ec85815_3236_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_202 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_523 ec85815_3236_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1114 P C f (ec85815_3236_1_1107 P C f)

omit hf hc in
theorem ec85815_3236_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_523 ec85815_3236_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1296 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_3236_1_46 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_3236_1_1305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_205 P) ec85815_3236_1_389 → @Eq.{1} Real (ec85815_3236_1_205 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_3236_1_42 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_406 ec85815_3236_1_389) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_3236_1_42 P)) (ec85815_3236_1_205 P) ec85815_3236_1_406 ec85815_3236_1_389 (ec85815_3236_1_1290 P C f)

omit hf hc in
theorem ec85815_3236_1_1308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 16777215)) ec85815_3236_1_722) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_722 Bool.false (nat_lit 16777215) (ec85815_3236_1_1297 P C f)

omit hf hc in
theorem ec85815_3236_1_1310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_188 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_47 (ec85815_3236_1_188 P) ec85815_3236_1_277 (ec85815_3236_1_1301 P C f)

omit hf hc in
theorem ec85815_3236_1_1313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec85815_3236_1_385) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_3236_1_385 (nat_lit 10000) (ec85815_3236_1_1302 P C f)

omit hf hc in
theorem ec85815_3236_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_3236_1_379 → @LE.le.{0} Real Real.instLE (ec85815_3236_1_188 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_368 ec85815_3236_1_379) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_968 P C f (ec85815_3236_1_188 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_3236_1_368 ec85815_3236_1_379 (ec85815_3236_1_1310 P C f)

omit hf hc in
theorem ec85815_3236_1_1328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_243 P) ec85815_3236_1_412 → @Eq.{1} Real (ec85815_3236_1_243 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_393 ec85815_3236_1_412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_3236_1_243 P) ec85815_3236_1_393 ec85815_3236_1_412 (ec85815_3236_1_1313 P C f)

omit hf hc in
theorem ec85815_3236_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_187 f) (ec85815_3236_1_53 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_532 ec85815_3236_1_468) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1087 P C f (ec85815_3236_1_1171 P C f)

omit hf hc in
theorem ec85815_3236_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_532 ec85815_3236_1_468) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1329 P C f (ec85815_3236_1_145 f)

omit hf hc in
theorem ec85815_3236_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_719) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_719 Bool.false (nat_lit 255) (ec85815_3236_1_1330 P C f)

omit hf hc in
theorem ec85815_3236_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_3236_1_272 P) (ec85815_3236_1_7 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_437 ec85815_3236_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1231 P C f (ec85815_3236_1_1066 P C f)

omit hf hc in
theorem ec85815_3236_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_437 ec85815_3236_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1350 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_3236_1_263 P) f (ec85815_3236_1_411 P f hf) (ec85815_3236_1_266 P))

omit hf hc in
theorem ec85815_3236_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_487 ec85815_3236_1_508) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1155 P C f (ec85815_3236_1_1137 P C f)

omit hf hc in
theorem ec85815_3236_1_1355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_487 ec85815_3236_1_508) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1354 P C f (ec85815_3236_1_162 P)

omit hf hc in
theorem ec85815_3236_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec85815_3236_1_708) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_708 Bool.false (nat_lit 1279) (ec85815_3236_1_1352 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_264 P)) (ec85815_3236_1_59 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_519 ec85815_3236_1_463) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1088 P C f (ec85815_3236_1_1218 P C f)

omit hf hc in
theorem ec85815_3236_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_519 ec85815_3236_1_463) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1366 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_3236_1_264 P) (ec85815_3236_1_59 P) Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_3236_1_59 P) ec85815_3236_1_207 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_3236_1_171 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))))

omit hf hc in
theorem ec85815_3236_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_714) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_714 Bool.false (nat_lit 255) (ec85815_3236_1_1355 P C f)

omit hf hc in
theorem ec85815_3236_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_710) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_710 Bool.false (nat_lit 255) (ec85815_3236_1_1367 P C f)

omit hf hc in
theorem ec85815_3236_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_721 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_716 ec85815_3236_1_721) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_716 ec85815_3236_1_721 Bool.false Bool.false (ec85815_3236_1_1376 P C f)

omit hf hc in
theorem ec85815_3236_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_3236_1_255 P) (ec85815_3236_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_409 ec85815_3236_1_516) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1284 P C f (ec85815_3236_1_1092 P C f)

omit hf hc in
theorem ec85815_3236_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_409 ec85815_3236_1_516) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1413 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_3236_1_244 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_3236_1_2 P).2 (ec85815_3236_1_250 P).1)

omit hf hc in
theorem ec85815_3236_1_1431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_3236_1_206 P) (ec85815_3236_1_101 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_421 ec85815_3236_1_479) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1261 P C f (ec85815_3236_1_1158 P C f)

omit hf hc in
theorem ec85815_3236_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_421 ec85815_3236_1_479) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1431 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_3236_1_194 P) (ec85815_3236_1_73 P C) (ec85815_3236_1_27 P C) (ec85815_3236_1_196 P))

omit hf hc in
theorem ec85815_3236_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_272 P) (ec85815_3236_1_264 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_449 ec85815_3236_1_439) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1219 P C f (ec85815_3236_1_1222 P C f)

omit hf hc in
theorem ec85815_3236_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_449 ec85815_3236_1_439) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1447 P C f (ec85815_3236_1_265 P).2

omit hf hc in
theorem ec85815_3236_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 1279)) ec85815_3236_1_674) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_674 Bool.false (nat_lit 1279) (ec85815_3236_1_1448 P C f)

omit hf hc in
theorem ec85815_3236_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_717 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_681 ec85815_3236_1_717) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_681 ec85815_3236_1_717 Bool.false Bool.false (ec85815_3236_1_1453 P C f)

omit hf hc in
theorem ec85815_3236_1_1468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_206 P) (ec85815_3236_1_173 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_431 ec85815_3236_1_424) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1249 P C f (ec85815_3236_1_1252 P C f)

omit hf hc in
theorem ec85815_3236_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_431 ec85815_3236_1_424) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1468 P C f (ec85815_3236_1_191 P).2

omit hf hc in
theorem ec85815_3236_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_666) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_666 Bool.false (nat_lit 255) (ec85815_3236_1_1469 P C f)

omit hf hc in
theorem ec85815_3236_1_1480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_834 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_669 ec85815_3236_1_834) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_669 ec85815_3236_1_834 Bool.false Bool.false (ec85815_3236_1_1476 P C f)

omit hf hc in
theorem ec85815_3236_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_255 P) (ec85815_3236_1_243 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_413 ec85815_3236_1_410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1276 P C f (ec85815_3236_1_1274 P C f)

omit hf hc in
theorem ec85815_3236_1_1494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_413 ec85815_3236_1_410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1493 P C f (ec85815_3236_1_250 P).2

omit hf hc in
theorem ec85815_3236_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 33554431)) ec85815_3236_1_655) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_655 Bool.false (nat_lit 33554431) (ec85815_3236_1_1494 P C f)

omit hf hc in
theorem ec85815_3236_1_1509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_243 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_393 ec85815_3236_1_412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1328 P C f (ec85815_3236_1_1262 P C f)

omit hf hc in
theorem ec85815_3236_1_1511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_393 ec85815_3236_1_412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1509 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_3236_1_243 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_3236_1_174 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit hf hc in
theorem ec85815_3236_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 33554431)) ec85815_3236_1_628) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_628 Bool.false (nat_lit 33554431) (ec85815_3236_1_1511 P C f)

omit hf hc in
theorem ec85815_3236_1_1516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_205 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_3236_1_42 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_406 ec85815_3236_1_389) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1305 P C f (ec85815_3236_1_1292 P C f)

omit hf hc in
theorem ec85815_3236_1_1517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_406 ec85815_3236_1_389) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1516 P C f (ec85815_3236_1_56 P ec85815_3236_1_48 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_3236_1_1522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 21990232538742783)) ec85815_3236_1_626) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_626 Bool.false (nat_lit 21990232538742783) (ec85815_3236_1_1517 P C f)

omit hf hc in
theorem ec85815_3236_1_1523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_645 ec85815_3236_1_727) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_645 ec85815_3236_1_727 Bool.false Bool.false (ec85815_3236_1_1515 P C f)

omit hf hc in
theorem ec85815_3236_1_1525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_661 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_636 ec85815_3236_1_661) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_636 ec85815_3236_1_661 Bool.false Bool.false (ec85815_3236_1_1522 P C f)

omit hf hc in
theorem ec85815_3236_1_1528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_3236_1_188 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_368 ec85815_3236_1_379) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1325 P C f (ec85815_3236_1_1303 P C f)

omit hf hc in
theorem ec85815_3236_1_1529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_368 ec85815_3236_1_379) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1528 P C f (ec85815_3236_1_2 P).1

omit hf hc in
theorem ec85815_3236_1_1536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 335544319743)) ec85815_3236_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_599 Bool.false (nat_lit 335544319743) (ec85815_3236_1_1529 P C f)

omit hf hc in
theorem ec85815_3236_1_1540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_805 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_607 ec85815_3236_1_805) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_607 ec85815_3236_1_805 Bool.false Bool.false (ec85815_3236_1_1536 P C f)

omit hf hc in
theorem ec85815_3236_1_1564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_181 (ec85815_3236_1_810 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_181 ec85815_3236_1_35 (ec85815_3236_1_810 P C f) (ec85815_3236_1_1554 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_716 ec85815_3236_1_721) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1385 P C f (ec85815_3236_1_1340 P C f)

omit hf hc in
theorem ec85815_3236_1_1570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_167 (ec85815_3236_1_794 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_167 (ec85815_3236_1_42 P) (ec85815_3236_1_794 P C f) (ec85815_3236_1_1564 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_157 (ec85815_3236_1_781 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_157 ec85815_3236_1_39 (ec85815_3236_1_781 P C f) (ec85815_3236_1_1570 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_151 (ec85815_3236_1_760 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_151 ec85815_3236_1_37 (ec85815_3236_1_760 P C f) (ec85815_3236_1_1576 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_131 (ec85815_3236_1_740 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_131 ec85815_3236_1_33 (ec85815_3236_1_740 P C f) (ec85815_3236_1_1581 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_115 (ec85815_3236_1_618 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_115 (ec85815_3236_1_387 P C f) (ec85815_3236_1_618 f) (ec85815_3236_1_1588 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_98 ec85815_3236_1_419 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_98 (ec85815_3236_1_321 f) ec85815_3236_1_419 (ec85815_3236_1_1592 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_321 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_98 (ec85815_3236_1_321 f) ec85815_3236_1_419 (ec85815_3236_1_1592 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_681 ec85815_3236_1_717) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1457 P C f (ec85815_3236_1_1369 P C f)

omit hf hc in
theorem ec85815_3236_1_1633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_645 ec85815_3236_1_727) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1523 P C f (ec85815_3236_1_1308 P C f)

omit hf hc in
theorem ec85815_3236_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_846 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_831 ec85815_3236_1_846) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_831 ec85815_3236_1_846 Bool.false Bool.false (ec85815_3236_1_1633 P C f)

omit hf hc in
theorem ec85815_3236_1_1670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_572 ec85815_3236_1_790) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1669 P C f m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_3236_1_316 P) (ec85815_3236_1_208 P) Bool.false (nat_lit 4) (nat_lit 1) (ec85815_3236_1_308 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_3236_1_979 P))

omit hf hc in
theorem ec85815_3236_1_1673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_848) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_848 Bool.false (nat_lit 12799) (ec85815_3236_1_1670 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_863 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_850 ec85815_3236_1_863) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_850 ec85815_3236_1_863 Bool.false Bool.false (ec85815_3236_1_1673 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_636 ec85815_3236_1_661) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1525 P C f (ec85815_3236_1_1501 P C f)

omit hf hc in
theorem ec85815_3236_1_1705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_669 ec85815_3236_1_834) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1480 P C f (ec85815_3236_1_1609 P C f)

omit hf hc in
theorem ec85815_3236_1_1706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_769 ec85815_3236_1_590) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1702 P C f m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_3236_1_313 P) (ec85815_3236_1_168 f)).2.2.2.2.2.2.2.2.2.2.1 (ec85815_3236_1_1032 P f hf))

omit hf hc in
theorem ec85815_3236_1_1707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_902 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_876 ec85815_3236_1_902) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_876 ec85815_3236_1_902 Bool.false Bool.false (ec85815_3236_1_1705 P C f)

omit hf hc in
theorem ec85815_3236_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_839 Bool.false (nat_lit 12799) (ec85815_3236_1_1706 P C f m ν hf)

omit hf hc in
theorem ec85815_3236_1_1715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_843 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_841 ec85815_3236_1_843) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_841 ec85815_3236_1_843 Bool.false Bool.false (ec85815_3236_1_1708 P C f m ν hf)

omit hf hc in
theorem ec85815_3236_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_831 ec85815_3236_1_846) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1639 P C f (ec85815_3236_1_1566 P C f)

omit hf hc in
theorem ec85815_3236_1_1750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_607 ec85815_3236_1_805) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1540 P C f (ec85815_3236_1_1681 P C f)

omit hf hc in
theorem ec85815_3236_1_1780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_841 ec85815_3236_1_843) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_3236_1_1715 P C f m ν hf (ec85815_3236_1_1703 P C f m ν hf hc)

omit hf hc in
theorem ec85815_3236_1_1781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_919 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_903 ec85815_3236_1_919) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_903 ec85815_3236_1_919 Bool.false Bool.true (ec85815_3236_1_1780 P C f m ν hf hc)

omit hf hc in
theorem ec85815_3236_1_1786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_876 ec85815_3236_1_902) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1707 P C f (ec85815_3236_1_1729 P C f)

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
theorem ec27420_2864_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27420_2864_1_353 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec27420_2864_1_360 P) (ec27420_2864_1_30 P)

omit hy in
theorem ec27420_2864_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_120 (ec27420_2864_1_551 P)

omit hy in
theorem ec27420_2864_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_134 (ec27420_2864_1_551 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


