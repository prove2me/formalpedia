-- Prove2me | Definitions.hex_72.hex_2b.Def_OAIQ844VE467
-- name    : OAIQ844VE467
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:34:51.492577+00:00
-- url     : https://prove2.me/theorems/722b8fe3-3276-5293-b9c3-8305ffe2c5b5
-- title:
--   Definitions bundle OAIQ844VE467 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 161 declarations of OpenAI's Lean: 37 definitions and 124 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_366`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_370`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_391`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_401`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_462`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_472`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_478`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_497`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_510`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_517`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_539`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_546`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_549`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_552`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_673`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_680`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_697`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_699`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_701`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_704`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_724`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_726`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_731`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_737`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_744`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_764`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_768`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_783`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_787`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_819`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_821`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_853`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_865`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_881`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_900`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_910`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE456` and `OAIQ844VE457` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE476` and `OAIQ844VE477`.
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
import Definitions.hex_5b.hex_1c.Def_OAIQ844VE456
import Definitions.hex_52.hex_c4.Def_OAIQ844VE457

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_3236_1_358 :
    Nat :=
  ec85815_3236_1_348 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_366 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_1

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_370 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_3236_1_366

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_391 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_401 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_3236_1_391

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_462 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_228

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_472 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_478 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_497 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_260

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_510 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_517 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_3236_1_510

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_539 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_546 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_304

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_549 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_552 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_3236_1_546

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_673 :
    Nat :=
  Nat.add ec85815_3236_1_497 ec85815_3236_1_400

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_680 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6597069761622835199)) ec85815_3236_1_673

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_697 :
    Nat :=
  Nat.add ec85815_3236_1_472 ec85815_3236_1_478

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_699 :
    Nat :=
  Nat.add ec85815_3236_1_462 ec85815_3236_1_482

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_701 :
    Nat :=
  Nat.add ec85815_3236_1_370 ec85815_3236_1_563

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_704 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_699

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_724 :
    Nat :=
  Nat.add ec85815_3236_1_401 ec85815_3236_1_588

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_726 :
    Nat :=
  ec85815_3236_1_23 ec85815_3236_1_724

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_731 :
    Nat :=
  Nat.add ec85815_3236_1_539 ec85815_3236_1_534

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_737 :
    Nat :=
  ec85815_3236_1_24 ec85815_3236_1_731

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_744 :
    Nat :=
  Nat.add ec85815_3236_1_552 ec85815_3236_1_549

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_764 :
    Nat :=
  Nat.add ec85815_3236_1_517 ec85815_3236_1_622

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_768 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_764

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_783 :
    Nat :=
  Nat.add ec85815_3236_1_697 ec85815_3236_1_459

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_787 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_783

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_819 :
    Nat :=
  Nat.add ec85815_3236_1_744 ec85815_3236_1_540

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_821 :
    Nat :=
  ec85815_3236_1_24 ec85815_3236_1_819

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_853 :
    Nat :=
  Nat.add ec85815_3236_1_768 ec85815_3236_1_680

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_865 :
    Nat :=
  Nat.add ec85815_3236_1_704 ec85815_3236_1_787

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_881 :
    Nat :=
  Nat.add ec85815_3236_1_737 ec85815_3236_1_821

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_900 :
    Nat :=
  Nat.add ec85815_3236_1_684 ec85815_3236_1_881

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_910 :
    Nat :=
  Nat.add ec85815_3236_1_853 ec85815_3236_1_865

omit hf hc in
theorem ec85815_3236_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_3236_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_58 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_3236_1_232 (ec85815_3236_1_58 P) (ec85815_3236_1_242 P) ec85815_3236_1_971

omit hf hc in
theorem ec85815_3236_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_58 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_9 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_3236_1_58 P) (ec85815_3236_1_9 P) (ec85815_3236_1_8 P) (ec85815_3236_1_975 P)

omit hf hc in
theorem ec85815_3236_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_192 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_210 P).2.1 ((ec85815_3236_1_152 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_58 P) (ec85815_3236_1_9 P) (ec85815_3236_1_975 P) (ec85815_3236_1_8 P)))

omit hf hc in
theorem ec85815_3236_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_313 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_211 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_3236_1_313 P) (ec85815_3236_1_211 P) Bool.false (nat_lit 2) (nat_lit 1) (ec85815_3236_1_305 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_3236_1_978 P)

omit hf hc in
theorem ec85815_3236_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_274 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_223 P) (ec85815_3236_1_274 P) (ec85815_3236_1_981 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec85815_3236_1_274 P) (ec85815_3236_1_223 P) (ec85815_3236_1_533 P))

omit hf hc in
theorem ec85815_3236_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_347 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_268 (ec85815_3236_1_347 P) (ec85815_3236_1_906 P) (ec85815_3236_1_1037 P f)

omit hf hc in
theorem ec85815_3236_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_231 P)) ec85815_3236_1_334 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_347 P) (ec85815_3236_1_231 P))) (Nat.add ec85815_3236_1_467 ec85815_3236_1_334) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_946 P f (ec85815_3236_1_347 P) (ec85815_3236_1_231 P) ec85815_3236_1_467 ec85815_3236_1_334 (ec85815_3236_1_1048 P f)

omit hf hc in
theorem ec85815_3236_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_529 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_258 (ec85815_3236_1_529 P) (ec85815_3236_1_895 P) (ec85815_3236_1_1047 P f)

omit hf hc in
theorem ec85815_3236_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) ec85815_3236_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_249) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_249 ec85815_3236_1_31 (ec85815_3236_1_889 P) (ec85815_3236_1_1074 P f)

omit hf hc in
theorem ec85815_3236_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_249) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_249 ec85815_3236_1_31 (ec85815_3236_1_889 P) (ec85815_3236_1_1074 P f)

omit hf hc in
theorem ec85815_3236_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_3236_1_31)) (Nat.mul (nat_lit 6) ec85815_3236_1_443) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_944 P f ec85815_3236_1_31 ec85815_3236_1_443 (nat_lit 6) (ec85815_3236_1_1086 P f)

omit hf hc in
theorem ec85815_3236_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_3236_1_31) (Nat.mul (nat_lit 256) ec85815_3236_1_444) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_949 P f ec85815_3236_1_31 ec85815_3236_1_444 (nat_lit 256) (ec85815_3236_1_1084 P f)

omit hf hc in
theorem ec85815_3236_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_236 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_238 (ec85815_3236_1_236 P) (ec85815_3236_1_875 P) (ec85815_3236_1_1085 P f)

omit hf hc in
theorem ec85815_3236_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) ec85815_3236_1_35 ec85815_3236_1_423 → @Eq.{1} Real ec85815_3236_1_35 ec85815_3236_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_454 ec85815_3236_1_423) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f ec85815_3236_1_70 ec85815_3236_1_35 ec85815_3236_1_454 ec85815_3236_1_423 (ec85815_3236_1_1089 P f)

omit hf hc in
theorem ec85815_3236_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) ec85815_3236_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_233 ec85815_3236_1_35 (ec85815_3236_1_870 P) (ec85815_3236_1_1095 P f)

omit hf hc in
theorem ec85815_3236_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_233 ec85815_3236_1_35 (ec85815_3236_1_870 P) (ec85815_3236_1_1095 P f)

omit hf hc in
theorem ec85815_3236_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) ec85815_3236_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_198 ec85815_3236_1_33 (ec85815_3236_1_856 P) (ec85815_3236_1_1118 P f)

omit hf hc in
theorem ec85815_3236_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_198 ec85815_3236_1_33 (ec85815_3236_1_856 P) (ec85815_3236_1_1118 P f)

omit hf hc in
theorem ec85815_3236_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) ec85815_3236_1_240 ec85815_3236_1_403 → @Eq.{1} Real ec85815_3236_1_240 ec85815_3236_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_405 ec85815_3236_1_403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f ec85815_3236_1_33 ec85815_3236_1_240 ec85815_3236_1_405 ec85815_3236_1_403 (ec85815_3236_1_1135 P f)

omit hf hc in
theorem ec85815_3236_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) ec85815_3236_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_179 ec85815_3236_1_240 (ec85815_3236_1_837 P) (ec85815_3236_1_1134 P f)

omit hf hc in
theorem ec85815_3236_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_179 ec85815_3236_1_240 (ec85815_3236_1_837 P) (ec85815_3236_1_1134 P f)

omit hf hc in
theorem ec85815_3236_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_94 P) ec85815_3236_1_378 → @LE.le.{0} Real Real.instLE ec85815_3236_1_240 (ec85815_3236_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_398 ec85815_3236_1_378) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_948 P f ec85815_3236_1_240 (ec85815_3236_1_94 P) ec85815_3236_1_398 ec85815_3236_1_378 (ec85815_3236_1_1150 P f)

omit hf hc in
theorem ec85815_3236_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_477 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_165 (ec85815_3236_1_477 P) (ec85815_3236_1_782 P) (ec85815_3236_1_1148 P f)

omit hf hc in
theorem ec85815_3236_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_477 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_165 (ec85815_3236_1_477 P) (ec85815_3236_1_782 P) (ec85815_3236_1_1148 P f)

omit hf hc in
theorem ec85815_3236_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_3236_1_7 f) (ec85815_3236_1_236 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_488 ec85815_3236_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_948 P f (ec85815_3236_1_7 f) (ec85815_3236_1_236 P) ec85815_3236_1_488 ec85815_3236_1_430 (ec85815_3236_1_936 P f ec85815_3236_1_286 (ec85815_3236_1_7 f) (ec85815_3236_1_921 P f) (ec85815_3236_1_1029 P f)) (ec85815_3236_1_1096 P f)

omit hf hc in
theorem ec85815_3236_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_158 (ec85815_3236_1_94 P) (ec85815_3236_1_758 P) (ec85815_3236_1_1164 P f)

omit hf hc in
theorem ec85815_3236_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_94 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_158 (ec85815_3236_1_94 P) (ec85815_3236_1_758 P) (ec85815_3236_1_1164 P f)

omit hf hc in
theorem ec85815_3236_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_488 ec85815_3236_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1169 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false f (ec85815_3236_1_225 P) (@And.right (@LE.le.{0} Real Real.instLE (ec85815_3236_1_263 P) f) (@LE.le.{0} Real Real.instLE f (ec85815_3236_1_225 P)) hf) (ec85815_3236_1_668 P f hf))

omit hf hc in
theorem ec85815_3236_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_529 P) ec85815_3236_1_458 → @Eq.{1} Real (ec85815_3236_1_529 P) (ec85815_3236_1_477 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_395 ec85815_3236_1_458) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f (ec85815_3236_1_477 P) (ec85815_3236_1_529 P) ec85815_3236_1_395 ec85815_3236_1_458 (ec85815_3236_1_1166 P f)

omit hf hc in
theorem ec85815_3236_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_3236_1_94 P)) (Nat.mul (nat_lit 3) ec85815_3236_1_378) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_949 P f (ec85815_3236_1_94 P) ec85815_3236_1_378 (nat_lit 3) (ec85815_3236_1_1180 P f)

omit hf hc in
theorem ec85815_3236_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_42 P) ec85815_3236_1_416 → @LE.le.{0} Real Real.instLE (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_380 ec85815_3236_1_416) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_948 P f (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) ec85815_3236_1_380 ec85815_3236_1_416 (ec85815_3236_1_1179 P f)

omit hf hc in
theorem ec85815_3236_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 15999)) ec85815_3236_1_687) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_943 P f ec85815_3236_1_687 Bool.false (nat_lit 15999) (ec85815_3236_1_1181 P f hf)

omit hf hc in
theorem ec85815_3236_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_147 ec85815_3236_1_36 (ec85815_3236_1_735 P) (ec85815_3236_1_1178 P f)

omit hf hc in
theorem ec85815_3236_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) ec85815_3236_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_147 ec85815_3236_1_36 (ec85815_3236_1_735 P) (ec85815_3236_1_1178 P f)

omit hf hc in
theorem ec85815_3236_1_1200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_3236_1_36)) (Nat.mul (nat_lit 6) ec85815_3236_1_373) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_944 P f ec85815_3236_1_36 ec85815_3236_1_373 (nat_lit 6) (ec85815_3236_1_1190 P f)

omit hf hc in
theorem ec85815_3236_1_1202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_130) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_130 (ec85815_3236_1_224 P) (ec85815_3236_1_689 P) (ec85815_3236_1_1191 P f)

omit hf hc in
theorem ec85815_3236_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_224 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_130) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_130 (ec85815_3236_1_224 P) (ec85815_3236_1_689 P) (ec85815_3236_1_1191 P f)

omit hf hc in
theorem ec85815_3236_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_776 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_693 ec85815_3236_1_776) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_941 P f ec85815_3236_1_693 ec85815_3236_1_776 Bool.false Bool.true (ec85815_3236_1_1189 P f hf)

omit hf hc in
theorem ec85815_3236_1_1210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_35) ec85815_3236_1_418 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_3236_1_68 ec85815_3236_1_35)) (Nat.add ec85815_3236_1_382 ec85815_3236_1_418) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_946 P f ec85815_3236_1_68 ec85815_3236_1_35 ec85815_3236_1_382 ec85815_3236_1_418 (ec85815_3236_1_1200 P f)

omit hf hc in
theorem ec85815_3236_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) ec85815_3236_1_36 ec85815_3236_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_224 P) ec85815_3236_1_36) (Nat.add ec85815_3236_1_361 ec85815_3236_1_371) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_950 P f (ec85815_3236_1_224 P) ec85815_3236_1_36 ec85815_3236_1_361 ec85815_3236_1_371 (ec85815_3236_1_1202 P f)

omit hf hc in
theorem ec85815_3236_1_1212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_117 P) ec85815_3236_1_394 → @Eq.{1} Real (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_359 ec85815_3236_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_942 P f (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) ec85815_3236_1_359 ec85815_3236_1_394 (ec85815_3236_1_1204 P f)

omit hf hc in
theorem ec85815_3236_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_80 ec85815_3236_1_199 (ec85815_3236_1_538 P) (ec85815_3236_1_1215 P f)

omit hf hc in
theorem ec85815_3236_1_1236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_3236_1_199)) (Nat.mul (nat_lit 594) ec85815_3236_1_343) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_944 P f ec85815_3236_1_199 ec85815_3236_1_343 (nat_lit 594) (ec85815_3236_1_1224 P f)

omit hf hc in
theorem ec85815_3236_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_231 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_44 (ec85815_3236_1_231 P) (ec85815_3236_1_404 P) (ec85815_3236_1_1225 P f)

omit hf hc in
theorem ec85815_3236_1_1241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) ec85815_3236_1_36 ec85815_3236_1_371 → @Eq.{1} Real ec85815_3236_1_36 ec85815_3236_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_343 ec85815_3236_1_371) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f ec85815_3236_1_199 ec85815_3236_1_36 ec85815_3236_1_343 ec85815_3236_1_371 (ec85815_3236_1_1224 P f)

omit hf hc in
theorem ec85815_3236_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_332 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_20 (ec85815_3236_1_332 P) ec85815_3236_1_128 (ec85815_3236_1_1239 P f)

omit hf hc in
theorem ec85815_3236_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) ec85815_3236_1_64 ec85815_3236_1_455 → @LE.le.{0} Real Real.instLE ec85815_3236_1_215 ec85815_3236_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_357 ec85815_3236_1_455) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_948 P f ec85815_3236_1_215 ec85815_3236_1_64 ec85815_3236_1_357 ec85815_3236_1_455 (ec85815_3236_1_1236 P f)

omit hf hc in
theorem ec85815_3236_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_245 P) ec85815_3236_1_589 → @Eq.{1} Real (ec85815_3236_1_332 P) (ec85815_3236_1_245 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_319 ec85815_3236_1_589) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_942 P f (ec85815_3236_1_332 P) (ec85815_3236_1_245 P) ec85815_3236_1_319 ec85815_3236_1_589 (ec85815_3236_1_1247 P f)

omit hf hc in
theorem ec85815_3236_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_3236_1_62) (Nat.mul (nat_lit 1048576) ec85815_3236_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_949 P f ec85815_3236_1_62 ec85815_3236_1_306 (nat_lit 1048576) (ec85815_3236_1_1258 P f)

omit hf hc in
theorem ec85815_3236_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_3236_1_35 ec85815_3236_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_454 ec85815_3236_1_423) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1099 P f (ec85815_3236_1_1104 P f)

omit hf hc in
theorem ec85815_3236_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_454 ec85815_3236_1_423) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1285 P f ec85815_3236_1_102

omit hf hc in
theorem ec85815_3236_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 241172447999)) ec85815_3236_1_670) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_670 Bool.false (nat_lit 241172447999) (ec85815_3236_1_1286 P f)

omit hf hc in
theorem ec85815_3236_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_529 P) (ec85815_3236_1_477 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_395 ec85815_3236_1_458) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1182 P f (ec85815_3236_1_1060 P f)

omit hf hc in
theorem ec85815_3236_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_672 ec85815_3236_1_644) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_672 ec85815_3236_1_644 Bool.false Bool.false (ec85815_3236_1_1294 P f)

omit hf hc in
theorem ec85815_3236_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_395 ec85815_3236_1_458) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1295 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_3236_1_520 P) (ec85815_3236_1_471 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec85815_3236_1_336 P) (ec85815_3236_1_274 P) (ec85815_3236_1_223 P) (ec85815_3236_1_520 P) (ec85815_3236_1_471 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec85815_3236_1_367 P (ec85815_3236_1_274 P)) (ec85815_3236_1_520 P) (ec85815_3236_1_560 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_3236_1_336 P) (ec85815_3236_1_274 P) (ec85815_3236_1_396 P) (ec85815_3236_1_324 P) (ec85815_3236_1_560 P) (ec85815_3236_1_338 P) (ec85815_3236_1_280 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec85815_3236_1_274 P) (ec85815_3236_1_396 P) ec85815_3236_1_62 (ec85815_3236_1_396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec85815_3236_1_396 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_3236_1_274 P) (ec85815_3236_1_336 P) (ec85815_3236_1_324 P) (ec85815_3236_1_396 P) (ec85815_3236_1_560 P) (ec85815_3236_1_280 P) (ec85815_3236_1_338 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec85815_3236_1_274 P) ec85815_3236_1_62 (ec85815_3236_1_396 P) (ec85815_3236_1_396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec85815_3236_1_396 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec85815_3236_1_471 P)) (ec85815_3236_1_533 P)))

omit hf hc in
theorem ec85815_3236_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_189 P) ec85815_3236_1_103) (Nat.add ec85815_3236_1_502 ec85815_3236_1_329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_950 P f (ec85815_3236_1_189 P) ec85815_3236_1_103 ec85815_3236_1_502 ec85815_3236_1_329 (ec85815_3236_1_938 P f ec85815_3236_1_290 (ec85815_3236_1_189 P) (ec85815_3236_1_923 P f) (ec85815_3236_1_1024 P f)) (ec85815_3236_1_1270 P f)

omit hf hc in
theorem ec85815_3236_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_665) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_665 Bool.false (nat_lit 3199) (ec85815_3236_1_1314 P f)

omit hf hc in
theorem ec85815_3236_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_646 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_667 ec85815_3236_1_646) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_667 ec85815_3236_1_646 Bool.false Bool.false (ec85815_3236_1_1324 P f)

omit hf hc in
theorem ec85815_3236_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_347 P) (ec85815_3236_1_231 P))) (Nat.add ec85815_3236_1_467 ec85815_3236_1_334) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1059 P f (ec85815_3236_1_1237 P f)

omit hf hc in
theorem ec85815_3236_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_477 P) ec85815_3236_1_388 → @Eq.{1} Real (ec85815_3236_1_477 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_347 P) (ec85815_3236_1_231 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_629 ec85815_3236_1_388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_347 P) (ec85815_3236_1_231 P)) (ec85815_3236_1_477 P) ec85815_3236_1_629 ec85815_3236_1_388 (ec85815_3236_1_1344 P f)

omit hf hc in
theorem ec85815_3236_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_3236_1_240 ec85815_3236_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_405 ec85815_3236_1_403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1147 P f (ec85815_3236_1_1149 P f)

omit hf hc in
theorem ec85815_3236_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_405 ec85815_3236_1_403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1357 P f ec85815_3236_1_345

omit hf hc in
theorem ec85815_3236_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_209 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_189 P) ec85815_3236_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_514 ec85815_3236_1_651) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_951 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_209 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_189 P) ec85815_3236_1_103) ec85815_3236_1_514 ec85815_3236_1_651 (ec85815_3236_1_944 P f (ec85815_3236_1_209 P) ec85815_3236_1_506 (nat_lit 65536) (ec85815_3236_1_936 P f ec85815_3236_1_297 (ec85815_3236_1_209 P) (ec85815_3236_1_927 P f) (ec85815_3236_1_939 P f))) (ec85815_3236_1_1320 P f)

omit hf hc in
theorem ec85815_3236_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_514 ec85815_3236_1_651) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1368 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_3236_1_189 P)).2.1 (ec85815_3236_1_38 P ec85815_3236_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1)

omit hf hc in
theorem ec85815_3236_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_380 ec85815_3236_1_416) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1187 P f (ec85815_3236_1_1120 P f)

omit hf hc in
theorem ec85815_3236_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 241172447999)) ec85815_3236_1_634) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_634 Bool.false (nat_lit 241172447999) (ec85815_3236_1_1362 P f)

omit hf hc in
theorem ec85815_3236_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_3236_1_68 ec85815_3236_1_35)) (Nat.add ec85815_3236_1_382 ec85815_3236_1_418) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1210 P f (ec85815_3236_1_1106 P f)

omit hf hc in
theorem ec85815_3236_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 15999)) ec85815_3236_1_771) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_771 Bool.true (nat_lit 15999) (ec85815_3236_1_1370 P f)

omit hf hc in
theorem ec85815_3236_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_380 ec85815_3236_1_416) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1371 P f (ec85815_3236_1_977 P)

omit hf hc in
theorem ec85815_3236_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) ec85815_3236_1_33 ec85815_3236_1_407 → @Eq.{1} Real ec85815_3236_1_33 ec85815_3236_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_632 ec85815_3236_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f ec85815_3236_1_125 ec85815_3236_1_33 ec85815_3236_1_632 ec85815_3236_1_407 (ec85815_3236_1_1377 P f)

omit hf hc in
theorem ec85815_3236_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 241172457599)) ec85815_3236_1_625) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_625 Bool.false (nat_lit 241172457599) (ec85815_3236_1_1379 P f)

omit hf hc in
theorem ec85815_3236_1_1390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE ec85815_3236_1_215 ec85815_3236_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_357 ec85815_3236_1_455) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1250 P f (ec85815_3236_1_1090 P f)

omit hf hc in
theorem ec85815_3236_1_1391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_357 ec85815_3236_1_455) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1390 P f ec85815_3236_1_146

omit hf hc in
theorem ec85815_3236_1_1393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE ec85815_3236_1_240 (ec85815_3236_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_398 ec85815_3236_1_378) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1163 P f (ec85815_3236_1_1180 P f)

omit hf hc in
theorem ec85815_3236_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 5652479249)) ec85815_3236_1_631) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_631 Bool.false (nat_lit 5652479249) (ec85815_3236_1_1391 P f)

omit hf hc in
theorem ec85815_3236_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_851 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_635 ec85815_3236_1_851) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_635 ec85815_3236_1_851 Bool.false Bool.false (ec85815_3236_1_1389 P f)

omit hf hc in
theorem ec85815_3236_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_398 ec85815_3236_1_378) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1393 P f (ec85815_3236_1_976 P)

omit hf hc in
theorem ec85815_3236_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_203 P) (ec85815_3236_1_83 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_353 ec85815_3236_1_417) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1227 P f (ec85815_3236_1_1126 P f)

omit hf hc in
theorem ec85815_3236_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_353 ec85815_3236_1_417) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1403 P f (ec85815_3236_1_154 P)

omit hf hc in
theorem ec85815_3236_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 241172447999)) ec85815_3236_1_611) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_611 Bool.false (nat_lit 241172447999) (ec85815_3236_1_1401 P f)

omit hf hc in
theorem ec85815_3236_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_613) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_613 Bool.false (nat_lit 3199) (ec85815_3236_1_1404 P f)

omit hf hc in
theorem ec85815_3236_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_858 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_620 ec85815_3236_1_858) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_620 ec85815_3236_1_858 Bool.false Bool.true (ec85815_3236_1_1406 P f)

omit hf hc in
theorem ec85815_3236_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_621 ec85815_3236_1_606) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_621 ec85815_3236_1_606 Bool.false Bool.false (ec85815_3236_1_1411 P f)

omit hf hc in
theorem ec85815_3236_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_359 ec85815_3236_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1212 P f (ec85815_3236_1_1185 P f)

omit hf hc in
theorem ec85815_3236_1_1421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_359 ec85815_3236_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1420 P f (ec85815_3236_1_162 P)

omit hf hc in
theorem ec85815_3236_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_224 P) ec85815_3236_1_36) (Nat.add ec85815_3236_1_361 ec85815_3236_1_371) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1211 P f (ec85815_3236_1_1192 P f)

omit hf hc in
theorem ec85815_3236_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_603) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_603 Bool.false (nat_lit 3199) (ec85815_3236_1_1421 P f)

omit hf hc in
theorem ec85815_3236_1_1436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_3236_1_36 ec85815_3236_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_343 ec85815_3236_1_371) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1241 P f (ec85815_3236_1_1192 P f)

omit hf hc in
theorem ec85815_3236_1_1437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_343 ec85815_3236_1_371) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1436 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_3236_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 1447034684799)) ec85815_3236_1_578) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_578 Bool.false (nat_lit 1447034684799) (ec85815_3236_1_1437 P f)

omit hf hc in
theorem ec85815_3236_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_586 ec85815_3236_1_811) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_586 ec85815_3236_1_811 Bool.false Bool.false (ec85815_3236_1_1444 P f)

omit hf hc in
theorem ec85815_3236_1_1488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_477 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_347 P) (ec85815_3236_1_231 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_629 ec85815_3236_1_388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1353 P f (ec85815_3236_1_1165 P f)

omit hf hc in
theorem ec85815_3236_1_1491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_3236_1_33 ec85815_3236_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_632 ec85815_3236_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1384 P f (ec85815_3236_1_1133 P f)

omit hf hc in
theorem ec85815_3236_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_632 ec85815_3236_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1491 P f ec85815_3236_1_140

omit hf hc in
theorem ec85815_3236_1_1497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 241172447999)) ec85815_3236_1_738) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_738 Bool.false (nat_lit 241172447999) (ec85815_3236_1_1492 P f)

omit hf hc in
theorem ec85815_3236_1_1502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_814 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_742 ec85815_3236_1_814) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_742 ec85815_3236_1_814 Bool.false Bool.false (ec85815_3236_1_1497 P f)

omit hf hc in
theorem ec85815_3236_1_1503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_629 ec85815_3236_1_388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1488 P f ((ec85815_3236_1_445 P).2.2.2.2.2.2.2.2.2.2.1 ((ec85815_3236_1_445 P).1 (ec85815_3236_1_1026 P) (ec85815_3236_1_981 P)))

omit hf hc in
theorem ec85815_3236_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_734 Bool.false (nat_lit 3199) (ec85815_3236_1_1503 P f)

omit hf hc in
theorem ec85815_3236_1_1513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_693 ec85815_3236_1_776) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1205 P f hf (ec85815_3236_1_1378 P f)

omit hf hc in
theorem ec85815_3236_1_1556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_667 ec85815_3236_1_646) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1339 P f (ec85815_3236_1_1372 P f)

omit hf hc in
theorem ec85815_3236_1_1557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_672 ec85815_3236_1_644) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1306 P f (ec85815_3236_1_1397 P f)

omit hf hc in
theorem ec85815_3236_1_1558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_332 P) (ec85815_3236_1_245 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_319 ec85815_3236_1_589) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1260 P f (ec85815_3236_1_1425 P f)

omit hf hc in
theorem ec85815_3236_1_1565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_319 ec85815_3236_1_589) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1558 P f (ec85815_3236_1_985 P)

omit hf hc in
theorem ec85815_3236_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_702) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_702 Bool.false (nat_lit 3199) (ec85815_3236_1_1565 P f)

omit hf hc in
theorem ec85815_3236_1_1573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_736 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_705 ec85815_3236_1_736) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_705 ec85815_3236_1_736 Bool.false Bool.false (ec85815_3236_1_1567 P f)

omit hf hc in
theorem ec85815_3236_1_1615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_621 ec85815_3236_1_606) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1416 P f (ec85815_3236_1_1429 P f)

omit hf hc in
theorem ec85815_3236_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_620 ec85815_3236_1_858) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1414 P f (ec85815_3236_1_1513 P f hf)

omit hf hc in
theorem ec85815_3236_1_1658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_879 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_887 ec85815_3236_1_879) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_941 P f ec85815_3236_1_887 ec85815_3236_1_879 Bool.true Bool.false (ec85815_3236_1_1655 P f hf)

omit hf hc in
theorem ec85815_3236_1_1679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_586 ec85815_3236_1_811) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1452 P f (ec85815_3236_1_1556 P f)

omit hf hc in
theorem ec85815_3236_1_1683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_878 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_860 ec85815_3236_1_878) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_860 ec85815_3236_1_878 Bool.false Bool.false (ec85815_3236_1_1679 P f)

omit hf hc in
theorem ec85815_3236_1_1694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_742 ec85815_3236_1_814) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1502 P f (ec85815_3236_1_1557 P f)

omit hf hc in
theorem ec85815_3236_1_1700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_705 ec85815_3236_1_736) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1573 P f (ec85815_3236_1_1510 P f)

omit hf hc in
theorem ec85815_3236_1_1704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_573 ec85815_3236_1_792) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1470 P f (ec85815_3236_1_1615 P f)

omit hf hc in
theorem ec85815_3236_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_635 ec85815_3236_1_851) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1399 P f (ec85815_3236_1_1700 P f)

omit hf hc in
theorem ec85815_3236_1_1768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_872 ec85815_3236_1_849) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1586 P f (ec85815_3236_1_1704 P f)

omit hf hc in
theorem ec85815_3236_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_860 ec85815_3236_1_878) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1683 P f (ec85815_3236_1_1694 P f)

omit hf hc in
theorem ec85815_3236_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_929 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_920 ec85815_3236_1_929) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_920 ec85815_3236_1_929 Bool.false Bool.true (ec85815_3236_1_1776 P f)

omit hf hc in
theorem ec85815_3236_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_887 ec85815_3236_1_879) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1658 P f hf (ec85815_3236_1_1739 P f)

omit hf hc in
theorem ec85815_3236_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_920 ec85815_3236_1_929) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1777 P f (ec85815_3236_1_1779 P f hf)

omit hf hc in
theorem ec85815_3236_1_1807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f

omit hf hc in
theorem ec85815_3236_1_1808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → Not (@LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (ec85815_3236_1_518 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (ec85815_3236_1_518 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) (Nat.add ec85815_3236_1_984 ec85815_3236_1_996) (ec85815_3236_1_1807 P f ec85815_3236_1_984 ec85815_3236_1_996 Bool.true Bool.true (ec85815_3236_1_1807 P f ec85815_3236_1_898 ec85815_3236_1_915 Bool.true Bool.false (ec85815_3236_1_1807 P f ec85815_3236_1_761 ec85815_3236_1_868 Bool.true Bool.true (ec85815_3236_1_1807 P f ec85815_3236_1_700 ec85815_3236_1_340 Bool.true Bool.true (ec85815_3236_1_943 P f ec85815_3236_1_694 Bool.true (nat_lit 3199) (ec85815_3236_1_1146 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_3236_1_520 P) (ec85815_3236_1_168 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_3236_1_168 f) (ec85815_3236_1_518 P) h) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_3236_1_267 P) (ec85815_3236_1_336 P)).1 (ec85815_3236_1_989 P) (ec85815_3236_1_1026 P))))) (ec85815_3236_1_1288 P f)) (ec85815_3236_1_1647 P f)) (ec85815_3236_1_1768 P f)) (ec85815_3236_1_1799 P f hf)) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_3236_1_1809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (ec85815_3236_1_518 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (ec85815_3236_1_518 P)) (ec85815_3236_1_1808 P f hf)

omit hf hc in
theorem ec85815_3236_1_1810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (ec85815_3236_1_120 (ec85815_3236_1_28 P) (ec85815_3236_1_313 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (by have ec_h := (ec85815_3236_1_1809 P f hf); (try unfold One.toOfNat1 OAI.NumberTheory.ABC.Scale.S at ec_h); exact ec_h)

omit hf hc in
theorem ec85815_3236_1_1811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (@Nat.cast.{0} Real Real.instNatCast (ec85815_3236_1_29 P C))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ν) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (@Nat.cast.{0} Real Real.instNatCast (ec85815_3236_1_29 P C))) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast.{0} Real Real.instNatCast (ec85815_3236_1_29 P C))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (ec85815_3236_1_168 f)) (ec85815_3236_1_28 P)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast m) (@Nat.cast.{0} Real Real.instNatCast ν))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec85815_3236_1_28 P) (ec85815_3236_1_168 f) (ec85815_3236_1_29 P C) m ν :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @OAI.NumberTheory.ABC.Transport.Hermite.Fits.mk (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec85815_3236_1_28 P) (ec85815_3236_1_168 f) (ec85815_3236_1_29 P C) m ν ((by have ec_h := (@pow_pos.{0} Real Real.instMonoidWithZero Real.partialOrder f (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) Real.instZeroLEOneClass (ec85815_3236_1_668 P f hf) ec85815_3236_1_49); (try unfold Preorder.toLT PartialOrder.toPreorder Real.partialOrder MulZeroClass.toZero MulZeroOneClass.toMulZeroClass MonoidWithZero.toMulZeroOneClass Real.instMonoidWithZero MonoidWithZero.toMonoid at ec_h); exact ec_h)) (ec85815_3236_1_1810 P f hf)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


