-- Prove2me | Definitions.hex_f7.hex_86.Def_OAIQ844VE426
-- name    : OAIQ844VE426
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:11:24.420479+00:00
-- url     : https://prove2.me/theorems/f786eca7-55ac-5da9-b9f5-dda23effbbb1
-- title:
--   Definitions bundle OAIQ844VE426 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 275 declarations of OpenAI's Lean: 103 definitions and 172 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_313`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_316`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_326`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_339`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_361`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_362`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_72`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_73`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_74`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_78`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_96`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_98`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_275`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_424`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_454` and 63 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE414`, `OAIQ844VE416`, `OAIQ844VE417`, `OAIQ844VE418`, `OAIQ844VE419`, `OAIQ844VE420` and `OAIQ844VE421` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE429` and `OAIQ844VE431`.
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
import Definitions.hex_94.hex_fe.Def_OAIQ844VE414
import Definitions.hex_ad.hex_22.Def_OAIQ844VE416
import Definitions.hex_eb.hex_0b.Def_OAIQ844VE417
import Definitions.hex_22.hex_ec.Def_OAIQ844VE418
import Definitions.hex_98.hex_ff.Def_OAIQ844VE419
import Definitions.hex_0d.hex_8e.Def_OAIQ844VE420
import Definitions.hex_35.hex_a0.Def_OAIQ844VE421

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec85815_2805_1_275 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_2805_1_266

@[reducible] noncomputable def ec85815_2805_1_424 :
    Nat :=
  ec85815_2805_1_19 ec85815_2805_1_419

@[reducible] noncomputable def ec85815_2805_1_454 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38843546756435253657599)) ec85815_2805_1_448

@[reducible] noncomputable def ec85815_2805_1_461 :
    Nat :=
  Nat.add ec85815_2805_1_275 ec85815_2805_1_399

@[reducible] noncomputable def ec85815_2805_1_464 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 151732604517325209599)) ec85815_2805_1_461

@[reducible] noncomputable def ec85815_2805_1_513 :
    Nat :=
  Nat.add ec85815_2805_1_424 ec85815_2805_1_462

@[reducible] noncomputable def ec85815_2805_1_530 :
    Nat :=
  Nat.add ec85815_2805_1_492 ec85815_2805_1_464

@[reducible] noncomputable def ec85815_2805_1_542 :
    Nat :=
  Nat.add ec85815_2805_1_518 ec85815_2805_1_454

@[reducible] noncomputable def ec85815_2805_1_548 :
    Nat :=
  Nat.add ec85815_2805_1_507 ec85815_2805_1_514

@[reducible] noncomputable def ec85815_2805_1_551 :
    Nat :=
  Nat.add ec85815_2805_1_520 ec85815_2805_1_515

@[reducible] noncomputable def ec85815_2805_1_553 :
    Nat :=
  Nat.add ec85815_2805_1_524 ec85815_2805_1_513

@[reducible] noncomputable def ec85815_2805_1_559 :
    Nat :=
  Nat.add ec85815_2805_1_530 ec85815_2805_1_525

@[reducible] noncomputable def ec85815_2805_1_580 :
    Nat :=
  Nat.add ec85815_2805_1_532 ec85815_2805_1_542

@[reducible] noncomputable def ec85815_2805_1_585 :
    Nat :=
  Nat.add ec85815_2805_1_539 ec85815_2805_1_548

@[reducible] noncomputable def ec85815_2805_1_595 :
    Nat :=
  Nat.add ec85815_2805_1_553 ec85815_2805_1_551

@[reducible] noncomputable def ec85815_2805_1_615 :
    Nat :=
  Nat.add ec85815_2805_1_580 ec85815_2805_1_559

@[reducible] noncomputable def ec85815_2805_1_617 :
    Nat :=
  Nat.add ec85815_2805_1_585 ec85815_2805_1_595

@[reducible] noncomputable def ec85815_2805_1_619 :
    Nat :=
  Nat.add ec85815_2805_1_615 ec85815_2805_1_616

theorem ec85815_2805_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_464 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_492 ec85815_2805_1_464) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_492 ec85815_2805_1_464 Bool.false Bool.false (ec85815_2805_1_673 P f C)

theorem ec85815_2805_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) ec85815_2805_1_151 ec85815_2805_1_225 → @Eq.{1} Real ec85815_2805_1_151 ec85815_2805_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_233 ec85815_2805_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_572 P f ec85815_2805_1_27 ec85815_2805_1_151 ec85815_2805_1_233 ec85815_2805_1_225 (ec85815_2805_1_696 P f)

theorem ec85815_2805_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_2805_1_2 f)) (Nat.mul (nat_lit 10) ec85815_2805_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_571 P f (ec85815_2805_1_2 f) ec85815_2805_1_218 (nat_lit 10) (ec85815_2805_1_717 P f)

theorem ec85815_2805_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_148 P) ec85815_2805_1_323 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_2 f) (ec85815_2805_1_148 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_367 ec85815_2805_1_323) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C (ec85815_2805_1_2 f) (ec85815_2805_1_148 P) ec85815_2805_1_367 ec85815_2805_1_323 (ec85815_2805_1_729 P f C)

theorem ec85815_2805_1_815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_518 ec85815_2805_1_454) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_518 ec85815_2805_1_454 Bool.false Bool.false (ec85815_2805_1_801 P f C)

theorem ec85815_2805_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_2805_1_151 ec85815_2805_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_233 ec85815_2805_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_705 P f (ec85815_2805_1_713 P f)

theorem ec85815_2805_1_831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add ec85815_2805_1_233 ec85815_2805_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_2805_1_830 P f ec85815_2805_1_222

theorem ec85815_2805_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_2805_1_32 P))) (Nat.mul (nat_lit 230) ec85815_2805_1_292) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (ec85815_2805_1_32 P) ec85815_2805_1_292 (nat_lit 230) (ec85815_2805_1_915 P f C)

theorem ec85815_2805_1_924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_131 P) ec85815_2805_1_349 → @Eq.{1} Real (ec85815_2805_1_131 P) (ec85815_2805_1_58 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_297 ec85815_2805_1_349) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (ec85815_2805_1_58 P) (ec85815_2805_1_131 P) ec85815_2805_1_297 ec85815_2805_1_349 (ec85815_2805_1_917 P f C)

theorem ec85815_2805_1_935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_2805_1_268 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_2805_1_603 P f C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_2805_1_268 (ec85815_2805_1_927 P f C)

theorem ec85815_2805_1_936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec85815_2805_1_274) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_2805_1_274 (nat_lit 10000) (ec85815_2805_1_928 P f C)

theorem ec85815_2805_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_2805_1_122)) (Nat.mul (nat_lit 594) ec85815_2805_1_266) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C ec85815_2805_1_122 ec85815_2805_1_266 (nat_lit 594) (ec85815_2805_1_933 P f C)

theorem ec85815_2805_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_28 ec85815_2805_1_389 → @Eq.{1} Real ec85815_2805_1_28 ec85815_2805_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_266 ec85815_2805_1_389) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C ec85815_2805_1_122 ec85815_2805_1_28 ec85815_2805_1_266 ec85815_2805_1_389 (ec85815_2805_1_933 P f C)

theorem ec85815_2805_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_38 P) ec85815_2805_1_342 → @Eq.{1} Real (ec85815_2805_1_38 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_268 ec85815_2805_1_342) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_2805_1_38 P) ec85815_2805_1_268 ec85815_2805_1_342 (ec85815_2805_1_935 P f C)

theorem ec85815_2805_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_153 P) ec85815_2805_1_302 → @Eq.{1} Real (ec85815_2805_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_277 ec85815_2805_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_2805_1_153 P) ec85815_2805_1_277 ec85815_2805_1_302 (ec85815_2805_1_936 P f C)

theorem ec85815_2805_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_47 ec85815_2805_1_399 → @LE.le.{0} Real Real.instLE ec85815_2805_1_136 ec85815_2805_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_275 ec85815_2805_1_399) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C ec85815_2805_1_136 ec85815_2805_1_47 ec85815_2805_1_275 ec85815_2805_1_399 (ec85815_2805_1_939 P f C)

theorem ec85815_2805_1_954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec85815_2805_1_2 f) (ec85815_2805_1_148 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_367 ec85815_2805_1_323) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_747 P f C (ec85815_2805_1_869 P f C)

theorem ec85815_2805_1_955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_367 ec85815_2805_1_323) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_954 P f C (ec85815_2805_1_340 P f hf)

theorem ec85815_2805_1_956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 429496729272319)) ec85815_2805_1_465) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_465 Bool.false (nat_lit 429496729272319) (ec85815_2805_1_955 P f C hf)

theorem ec85815_2805_1_957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE ec85815_2805_1_136 ec85815_2805_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_275 ec85815_2805_1_399) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_948 P f C (ec85815_2805_1_610 P f C ec85815_2805_1_26 ec85815_2805_1_396 (nat_lit 256) (ec85815_2805_1_600 P f C ec85815_2805_1_243 ec85815_2805_1_26 (ec85815_2805_1_598 P f C) (ec85815_2805_1_604 P f C)))

theorem ec85815_2805_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_275 ec85815_2805_1_399) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_957 P f C ec85815_2805_1_93

theorem ec85815_2805_1_962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_540 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_467 ec85815_2805_1_540) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_467 ec85815_2805_1_540 Bool.false Bool.false (ec85815_2805_1_956 P f C hf)

theorem ec85815_2805_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 151732604517325209599)) ec85815_2805_1_461) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_461 Bool.false (nat_lit 151732604517325209599) (ec85815_2805_1_958 P f C)

theorem ec85815_2805_1_964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec85815_2805_1_28 ec85815_2805_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_266 ec85815_2805_1_389) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_941 P f C (ec85815_2805_1_630 P f C)

theorem ec85815_2805_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_266 ec85815_2805_1_389) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_964 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec85815_2805_1_967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 38843546756435253657599)) ec85815_2805_1_448) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_448 Bool.false (nat_lit 38843546756435253657599) (ec85815_2805_1_965 P f C)

theorem ec85815_2805_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_492 ec85815_2805_1_464) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_692 P f C (ec85815_2805_1_963 P f C)

theorem ec85815_2805_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_532 ec85815_2805_1_542) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_532 ec85815_2805_1_542 Bool.false Bool.false (ec85815_2805_1_989 P f C)

theorem ec85815_2805_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_131 P) (ec85815_2805_1_58 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_297 ec85815_2805_1_349) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_924 P f C (ec85815_2805_1_782 P f C)

theorem ec85815_2805_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_297 ec85815_2805_1_349) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_993 P f C (ec85815_2805_1_97 P)

theorem ec85815_2805_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 28147497649590763519)) ec85815_2805_1_441) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_441 Bool.false (nat_lit 28147497649590763519) (ec85815_2805_1_994 P f C)

theorem ec85815_2805_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_525 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_530 ec85815_2805_1_525) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_530 ec85815_2805_1_525 Bool.false Bool.false (ec85815_2805_1_991 P f C)

theorem ec85815_2805_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_38 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_268 ec85815_2805_1_342) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_942 P f C (ec85815_2805_1_802 P f C)

theorem ec85815_2805_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_268 ec85815_2805_1_342) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1007 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

theorem ec85815_2805_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 85899345919999)) ec85815_2805_1_433) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_433 Bool.false (nat_lit 85899345919999) (ec85815_2805_1_1008 P f C)

theorem ec85815_2805_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_436 ec85815_2805_1_445) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_436 ec85815_2805_1_445 Bool.false Bool.false (ec85815_2805_1_1011 P f C)

theorem ec85815_2805_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_518 ec85815_2805_1_454) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_815 P f C (ec85815_2805_1_967 P f C)

theorem ec85815_2805_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_277 ec85815_2805_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_943 P f C (ec85815_2805_1_908 P f C)

theorem ec85815_2805_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_277 ec85815_2805_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1030 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_2805_1_153 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_2805_1_109 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

theorem ec85815_2805_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 8589934591)) ec85815_2805_1_419) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_419 Bool.false (nat_lit 8589934591) (ec85815_2805_1_1031 P f C)

theorem ec85815_2805_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_424 ec85815_2805_1_462) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_424 ec85815_2805_1_462 Bool.false Bool.false (ec85815_2805_1_1032 P f C)

theorem ec85815_2805_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_436 ec85815_2805_1_445) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1014 P f C (ec85815_2805_1_997 P f C)

theorem ec85815_2805_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_424 ec85815_2805_1_462) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1034 P f C (ec85815_2805_1_978 P f C)

theorem ec85815_2805_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_532 ec85815_2805_1_542) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_992 P f C (ec85815_2805_1_1023 P f C)

theorem ec85815_2805_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_559 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_580 ec85815_2805_1_559) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_580 ec85815_2805_1_559 Bool.false Bool.false (ec85815_2805_1_1064 P f C)

theorem ec85815_2805_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_530 ec85815_2805_1_525) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_998 P f C (ec85815_2805_1_1046 P f C)

theorem ec85815_2805_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_524 ec85815_2805_1_513) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_524 ec85815_2805_1_513 Bool.true Bool.false (ec85815_2805_1_1073 P f C)

theorem ec85815_2805_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_520 ec85815_2805_1_515) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1058 P f C (ec85815_2805_1_1060 P f C)

theorem ec85815_2805_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_507 ec85815_2805_1_514) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1070 P f C (ec85815_2805_1_1061 P f C)

theorem ec85815_2805_1_1079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_580 ec85815_2805_1_559) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1066 P f C (ec85815_2805_1_1072 P f C)

theorem ec85815_2805_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_616 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_615 ec85815_2805_1_616) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_615 ec85815_2805_1_616 Bool.false Bool.true (ec85815_2805_1_1079 P f C)

theorem ec85815_2805_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_524 ec85815_2805_1_513) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1074 P f C (ec85815_2805_1_1062 P f C)

theorem ec85815_2805_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_553 ec85815_2805_1_551) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_553 ec85815_2805_1_551 Bool.true Bool.false (ec85815_2805_1_1083 P f C)

theorem ec85815_2805_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_553 ec85815_2805_1_551) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1084 P f C (ec85815_2805_1_1076 P f C)

theorem ec85815_2805_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) (Nat.add ec85815_2805_1_617 ec85815_2805_1_619) (ec85815_2805_1_1098 P f C ec85815_2805_1_617 ec85815_2805_1_619 Bool.true Bool.true (ec85815_2805_1_1098 P f C ec85815_2805_1_585 ec85815_2805_1_595 Bool.true Bool.true (ec85815_2805_1_1098 P f C ec85815_2805_1_539 ec85815_2805_1_548 Bool.true Bool.false (ec85815_2805_1_1098 P f C ec85815_2805_1_493 ec85815_2805_1_499 Bool.true Bool.true (ec85815_2805_1_1098 P f C ec85815_2805_1_446 ec85815_2805_1_276 Bool.false Bool.true (ec85815_2805_1_983 P f C ((ec85815_2805_1_181 P f C).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_1097 P f C) (ec85815_2805_1_1102 P f C h)))) (ec85815_2805_1_953 P f C)) (ec85815_2805_1_1044 P f C (ec85815_2805_1_1095 P f C ec85815_2805_1_414 Bool.true (nat_lit 1) (ec85815_2805_1_1033 P f C (ec85815_2805_1_1101 P f C h))))) (ec85815_2805_1_1077 P f C)) (ec85815_2805_1_1089 P f C)) (ec85815_2805_1_1080 P f C (ec85815_2805_1_1082 P f C hf (ec85815_2805_1_1068 P f C (ec85815_2805_1_962 P f C hf (ec85815_2805_1_1098 P f C ec85815_2805_1_479 ec85815_2805_1_508 Bool.false Bool.false (ec85815_2805_1_1095 P f C ec85815_2805_1_476 Bool.false (nat_lit 65535) (ec85815_2805_1_863 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_2805_1_1097 P f C) (ec85815_2805_1_185 P f C) (ec85815_2805_1_180 P f C).1 (ec85815_2805_1_1102 P f C h)))) (ec85815_2805_1_1095 P f C ec85815_2805_1_506 Bool.false (nat_lit 65535) (ec85815_2805_1_982 P f C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_2805_1_103 f) (ec85815_2805_1_46 P C)).2.2.2.2.2.2.2.2.2.2.1 (ec85815_2805_1_1102 P f C h)))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_2805_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (ec85815_2805_1_1103 P f C hf)

theorem ec85815_2805_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C) → And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C)) (ec85815_2805_1_1104 P f C hf)

theorem ec85815_2805_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_191 P f C) (ec85815_2805_1_160 P f C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_2805_1_1105 P f C hf ((by have ec_h := (@Nat.floor_le.{0} Real Real.semiring Real.linearOrder ec85815_2805_1_37 (ec85815_2805_1_160 P f C) (@mul_nonneg.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring) (ec85815_2805_1_103 f) (ec85815_2805_1_46 P C) ec85815_2805_1_23 (@IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@le_of_lt.{0} Real ec85815_2805_1_23 ec85815_2805_1_53 (ec85815_2805_1_103 f) (@pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder f (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@LT.lt.trans_le.{0} Real Real.instPreorder ec85815_2805_1_53 (ec85815_2805_1_170 P) f (Real.exp_pos (ec85815_2805_1_166 P)) (@And.left (@LE.le.{0} Real Real.instLE (ec85815_2805_1_170 P) f) (@LE.le.{0} Real Real.instLE f (ec85815_2805_1_141 P)) hf)) ec85815_2805_1_34)) (@Nat.cast_nonneg'.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)) Real.partialOrder (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) Real.instZeroLEOneClass (ec85815_2805_1_9 P C)))); (try unfold Preorder.toLE PartialOrder.toPreorder SemilatticeInf.toPartialOrder Lattice.toSemilatticeInf DistribLattice.toLattice instDistribLatticeOfLinearOrder AddMonoidWithOne.toNatCast AddCommMonoidWithOne.toAddMonoidWithOne NonAssocSemiring.toAddCommMonoidWithOne Semiring.toNonAssocSemiring at ec_h); exact ec_h))

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
theorem ec85815_3236_1_84 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_3236_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec85815_3236_1_57

omit hf hc in
theorem ec85815_3236_1_87 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_3236_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec85815_3236_1_57

omit hf hc in
theorem ec85815_3236_1_89 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_3236_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec85815_3236_1_57

omit hf hc in
theorem ec85815_3236_1_95 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_3236_1_57) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec85815_3236_1_57 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_3236_1_57 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec85815_3236_1_57

omit hf hc in
theorem ec85815_3236_1_96 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_3236_1_57), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 s ec85815_3236_1_57 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec85815_3236_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_106 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_3236_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_107 :
    Nat :=
  ec85815_3236_1_71 ec85815_3236_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_108 :
    Nat :=
  ec85815_3236_1_74 ec85815_3236_1_16

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_109 :
    Nat :=
  ec85815_3236_1_69 ec85815_3236_1_16

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_110 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_3236_1_97

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_116 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_3236_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_126 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_3236_1_109

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_127 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_3236_1_109

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_135 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_3236_1_108

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_138 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec85815_3236_1_106

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_141 :
    Nat :=
  ec85815_3236_1_12 ec85815_3236_1_110

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_153 :
    Nat :=
  ec85815_3236_1_12 ec85815_3236_1_127

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_170 :
    Nat :=
  Nat.add ec85815_3236_1_116 ec85815_3236_1_109

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_172 :
    Nat :=
  Nat.add ec85815_3236_1_135 ec85815_3236_1_97

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_182 :
    Nat :=
  Nat.add ec85815_3236_1_121 ec85815_3236_1_107

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_185 :
    Nat :=
  Nat.add ec85815_3236_1_93 ec85815_3236_1_126

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec98142_758_1_161 :
    Nat :=
  Nat.add ec98142_758_1_104 ec98142_758_1_110

@[reducible] noncomputable def ec98142_758_1_162 :
    Nat :=
  Nat.add ec98142_758_1_116 ec98142_758_1_101

@[reducible] noncomputable def ec98142_758_1_163 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2005401548)) ec98142_758_1_161

@[reducible] noncomputable def ec98142_758_1_167 :
    Nat :=
  Nat.add ec98142_758_1_115 ec98142_758_1_121

@[reducible] noncomputable def ec98142_758_1_168 :
    Nat :=
  ec98142_758_1_4 ec98142_758_1_167

@[reducible] noncomputable def ec98142_758_1_179 :
    Nat :=
  Nat.add ec98142_758_1_122 ec98142_758_1_151

@[reducible] noncomputable def ec98142_758_1_185 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_179

@[reducible] noncomputable def ec98142_758_1_199 :
    Nat :=
  Nat.add ec98142_758_1_134 ec98142_758_1_162

@[reducible] noncomputable def ec98142_758_1_202 :
    Nat :=
  ec98142_758_1_4 ec98142_758_1_199

@[reducible] noncomputable def ec98142_758_1_209 :
    Nat :=
  Nat.add ec98142_758_1_198 ec98142_758_1_114

@[reducible] noncomputable def ec98142_758_1_215 :
    Nat :=
  Nat.add ec98142_758_1_168 ec98142_758_1_176

@[reducible] noncomputable def ec98142_758_1_219 :
    Nat :=
  Nat.add ec98142_758_1_191 ec98142_758_1_185

@[reducible] noncomputable def ec98142_758_1_223 :
    Nat :=
  Nat.add ec98142_758_1_163 ec98142_758_1_215

@[reducible] noncomputable def ec98142_758_1_228 :
    Nat :=
  Nat.add ec98142_758_1_202 ec98142_758_1_221

@[reducible] noncomputable def ec98142_758_1_229 :
    Nat :=
  Nat.add ec98142_758_1_209 ec98142_758_1_223

@[reducible] noncomputable def ec98142_758_1_232 :
    Nat :=
  Nat.add ec98142_758_1_219 ec98142_758_1_226

@[reducible] noncomputable def ec98142_758_1_233 :
    Nat :=
  Nat.add ec98142_758_1_228 ec98142_758_1_230

@[reducible] noncomputable def ec98142_758_1_234 :
    Nat :=
  Nat.add ec98142_758_1_229 ec98142_758_1_232

@[reducible] noncomputable def ec98142_758_1_236 :
    Nat :=
  Nat.add ec98142_758_1_231 ec98142_758_1_233

theorem ec98142_758_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) ec98142_758_1_233 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add ec98142_758_1_231 ec98142_758_1_233) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_267 P r ec98142_758_1_231 ec98142_758_1_233 Bool.false Bool.true (ec98142_758_1_299 P r)

theorem ec98142_758_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), Not (@LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (h : Not (@LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) (Nat.add ec98142_758_1_234 ec98142_758_1_236) (ec98142_758_1_326 P r ec98142_758_1_234 ec98142_758_1_236 Bool.true Bool.true (ec98142_758_1_326 P r ec98142_758_1_229 ec98142_758_1_232 Bool.true Bool.false (ec98142_758_1_326 P r ec98142_758_1_209 ec98142_758_1_223 Bool.true Bool.true (ec98142_758_1_326 P r ec98142_758_1_198 ec98142_758_1_114 Bool.false Bool.true (ec98142_758_1_304 P r ec98142_758_1_196 Bool.false (nat_lit 255) (ec98142_758_1_322 P r (ec98142_758_1_301 P r) (ec98142_758_1_36 P) ec98142_758_1_145 ec98142_758_1_158 (ec98142_758_1_309 P r ec98142_758_1_72 (ec98142_758_1_301 P r) (ec98142_758_1_331 P r) (ec98142_758_1_303 P r)) (ec98142_758_1_276 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec98142_758_1_314 P r) (ec98142_758_1_23 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec98142_758_1_237 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OAI.NumberTheory.ABC.Decoder.Root.step_le (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec98142_758_1_314 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98142_758_1_314 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec98142_758_1_332 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98142_758_1_314 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_758_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98142_758_1_332 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec98142_758_1_318 P r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_758_1_89 P) (ec98142_758_1_181 P))) (ec98142_758_1_338 P r h)))))) (ec98142_758_1_304 P r ec98142_758_1_102 Bool.true (nat_lit 137835835968) (ec98142_758_1_310 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_758_1_28 (nat_lit 0) ec98142_758_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec98142_758_1_325 P r)) (ec98142_758_1_313 P r) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec98142_758_1_326 P r ec98142_758_1_163 ec98142_758_1_215 Bool.true Bool.false (ec98142_758_1_304 P r ec98142_758_1_161 Bool.true (nat_lit 2005401548) (ec98142_758_1_310 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec98142_758_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98142_758_1_56) ec98142_758_1_104 ec98142_758_1_110 (ec98142_758_1_311 P r ec98142_758_1_28 ec98142_758_1_98 (nat_lit 69) (ec98142_758_1_309 P r (nat_lit 1) ec98142_758_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2040296469844)) (ec98142_758_1_297 P r))) (ec98142_758_1_308 P r ec98142_758_1_56 ec98142_758_1_103 (nat_lit 100) (ec98142_758_1_334 P r ec98142_758_1_5 ec98142_758_1_56 ec98142_758_1_43 (ec98142_758_1_295 P r))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec98142_758_1_326 P r ec98142_758_1_168 ec98142_758_1_176 Bool.false Bool.false (ec98142_758_1_304 P r ec98142_758_1_167 Bool.false (nat_lit 511) (ec98142_758_1_322 P r (ec98142_758_1_53 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec98142_758_1_115 ec98142_758_1_121 (ec98142_758_1_309 P r ec98142_758_1_33 (ec98142_758_1_53 P) ec98142_758_1_109 (ec98142_758_1_317 P r)) (ec98142_758_1_321 P r) (ec98142_758_1_2 P).1)) (ec98142_758_1_304 P r ec98142_758_1_175 Bool.false (nat_lit 33554431) (ec98142_758_1_307 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec98142_758_1_25 P)) (ec98142_758_1_62 P) ec98142_758_1_137 ec98142_758_1_131 (ec98142_758_1_311 P r (ec98142_758_1_25 P) ec98142_758_1_132 (nat_lit 300) (ec98142_758_1_309 P r ec98142_758_1_51 (ec98142_758_1_25 P) (ec98142_758_1_206 P) (ec98142_758_1_312 P r))) (ec98142_758_1_334 P r ec98142_758_1_48 (ec98142_758_1_62 P) (ec98142_758_1_190 P) (ec98142_758_1_320 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec98142_758_1_9 P) ec98142_758_1_27 (@Eq.refl.{1} Bool Bool.true)).2.2.1))))) (ec98142_758_1_326 P r ec98142_758_1_219 ec98142_758_1_226 Bool.false Bool.false (ec98142_758_1_326 P r ec98142_758_1_191 ec98142_758_1_185 Bool.false Bool.false (ec98142_758_1_304 P r ec98142_758_1_189 Bool.false (nat_lit 255) (ec98142_758_1_307 P r (ec98142_758_1_74 P) (ec98142_758_1_82 P) ec98142_758_1_150 ec98142_758_1_140 (ec98142_758_1_309 P r ec98142_758_1_80 (ec98142_758_1_74 P) (ec98142_758_1_327 P r) (ec98142_758_1_306 P r)) (ec98142_758_1_334 P r ec98142_758_1_64 (ec98142_758_1_82 P) (ec98142_758_1_218 P) (ec98142_758_1_316 P r)) (ec98142_758_1_79 P).2)) (ec98142_758_1_304 P r ec98142_758_1_179 Bool.false (nat_lit 255) (ec98142_758_1_307 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_758_1_16 P)) (ec98142_758_1_74 P) ec98142_758_1_122 ec98142_758_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec98142_758_1_325 P r) (ec98142_758_1_16 P) ec98142_758_1_122 (ec98142_758_1_308 P r (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec98142_758_1_121 (nat_lit 385) (ec98142_758_1_321 P r))) (ec98142_758_1_334 P r ec98142_758_1_80 (ec98142_758_1_74 P) (ec98142_758_1_327 P r) (ec98142_758_1_306 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98142_758_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98142_758_1_58 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98142_758_1_49 Bool.false (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 385)))))))) (ec98142_758_1_326 P r ec98142_758_1_201 ec98142_758_1_217 Bool.false Bool.false (ec98142_758_1_304 P r ec98142_758_1_197 Bool.false (nat_lit 255) (ec98142_758_1_315 P r (ec98142_758_1_81 P) (ec98142_758_1_75 P) ec98142_758_1_153 ec98142_758_1_154 (ec98142_758_1_309 P r ec98142_758_1_83 (ec98142_758_1_81 P) (ec98142_758_1_330 P r) (ec98142_758_1_329 P r)) (ec98142_758_1_334 P r ec98142_758_1_87 (ec98142_758_1_75 P) (ec98142_758_1_305 P r) (ec98142_758_1_302 P r)) (ec98142_758_1_76 P).2)) (ec98142_758_1_326 P r ec98142_758_1_188 ec98142_758_1_182 Bool.false Bool.false (ec98142_758_1_304 P r ec98142_758_1_186 Bool.false (nat_lit 255) (ec98142_758_1_315 P r (ec98142_758_1_75 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec98142_758_1_155 ec98142_758_1_125 (ec98142_758_1_309 P r ec98142_758_1_87 (ec98142_758_1_75 P) (ec98142_758_1_305 P r) (ec98142_758_1_302 P r)) (ec98142_758_1_311 P r (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec98142_758_1_120 (nat_lit 387) (ec98142_758_1_309 P r ec98142_758_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_758_1_160 P) (ec98142_758_1_290 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98142_758_1_75 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98142_758_1_59 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98142_758_1_50 Bool.false (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 387))))))) (ec98142_758_1_304 P r ec98142_758_1_177 Bool.false (nat_lit 10066329343) (ec98142_758_1_307 P r ec98142_758_1_17 ec98142_758_1_68 ec98142_758_1_112 ec98142_758_1_156 (ec98142_758_1_309 P r ec98142_758_1_26 ec98142_758_1_17 ec98142_758_1_86 (ec98142_758_1_294 P r)) (ec98142_758_1_334 P r ec98142_758_1_88 ec98142_758_1_68 (ec98142_758_1_257 P r) (ec98142_758_1_275 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec98142_758_1_66 Bool.false (nat_lit 1000000) (nat_lit 1) ec98142_758_1_63))))))) (ec98142_758_1_300 P r (ec98142_758_1_326 P r ec98142_758_1_228 ec98142_758_1_230 Bool.true Bool.false (ec98142_758_1_326 P r ec98142_758_1_202 ec98142_758_1_221 Bool.true Bool.true (ec98142_758_1_304 P r ec98142_758_1_199 Bool.true (nat_lit 511) (ec98142_758_1_310 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98142_758_1_62 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_758_1_53 P) ec98142_758_1_37) ec98142_758_1_134 ec98142_758_1_162 (ec98142_758_1_311 P r (ec98142_758_1_62 P) ec98142_758_1_129 (nat_lit 65536) (ec98142_758_1_309 P r ec98142_758_1_48 (ec98142_758_1_62 P) (ec98142_758_1_190 P) (ec98142_758_1_320 P r))) (ec98142_758_1_328 P r (ec98142_758_1_53 P) ec98142_758_1_37 ec98142_758_1_116 ec98142_758_1_101 (ec98142_758_1_334 P r ec98142_758_1_33 (ec98142_758_1_53 P) ec98142_758_1_109 (ec98142_758_1_317 P r)) (ec98142_758_1_308 P r ec98142_758_1_28 ec98142_758_1_99 (nat_lit 1048576) (ec98142_758_1_313 P r))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec98142_758_1_53 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec98142_758_1_9 P) ec98142_758_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1))) (ec98142_758_1_326 P r ec98142_758_1_195 ec98142_758_1_187 Bool.false Bool.true (ec98142_758_1_304 P r ec98142_758_1_192 Bool.false (nat_lit 10066329599) (ec98142_758_1_322 P r (ec98142_758_1_36 P) (ec98142_758_1_25 P) ec98142_758_1_159 ec98142_758_1_133 (ec98142_758_1_309 P r ec98142_758_1_92 (ec98142_758_1_36 P) (ec98142_758_1_258 P r) (ec98142_758_1_262 P r)) (ec98142_758_1_334 P r ec98142_758_1_51 (ec98142_758_1_25 P) (ec98142_758_1_206 P) (ec98142_758_1_312 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec98142_758_1_23 P) (ec98142_758_1_9 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_758_1_66 (ec98142_758_1_23 P) ec98142_758_1_235 (ec98142_758_1_70 P))))) (ec98142_758_1_304 P r ec98142_758_1_183 Bool.true (nat_lit 255) (ec98142_758_1_310 P r (ec98142_758_1_94 P) (ec98142_758_1_336 P r) ec98142_758_1_136 ec98142_758_1_144 (ec98142_758_1_309 P r ec98142_758_1_57 (ec98142_758_1_94 P) (ec98142_758_1_210 P) (ec98142_758_1_333 P r)) (ec98142_758_1_334 P r ec98142_758_1_69 (ec98142_758_1_336 P r) (ec98142_758_1_224 P) (ec98142_758_1_319 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec98142_758_1_90 P) (ec98142_758_1_332 P r) (ec98142_758_1_337 P r h) (ec98142_758_1_178 P)))))) (ec98142_758_1_326 P r ec98142_758_1_208 ec98142_758_1_227 Bool.false Bool.false (ec98142_758_1_304 P r ec98142_758_1_207 Bool.false (nat_lit 255) (ec98142_758_1_307 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_758_1_82 P) (ec98142_758_1_20 P)) (ec98142_758_1_94 P) ec98142_758_1_184 ec98142_758_1_135 (ec98142_758_1_265 P r (ec98142_758_1_82 P) (ec98142_758_1_20 P) ec98142_758_1_139 ec98142_758_1_141 (ec98142_758_1_309 P r ec98142_758_1_64 (ec98142_758_1_82 P) (ec98142_758_1_218 P) (ec98142_758_1_316 P r)) (ec98142_758_1_309 P r ec98142_758_1_65 (ec98142_758_1_20 P) (ec98142_758_1_222 P) (ec98142_758_1_323 P r))) (ec98142_758_1_334 P r ec98142_758_1_57 (ec98142_758_1_94 P) (ec98142_758_1_210 P) (ec98142_758_1_333 P r)) ((ec98142_758_1_85 P).2.2.2.2.2.2.2.2.2.2.1 (ec98142_758_1_178 P)))) (ec98142_758_1_326 P r ec98142_758_1_214 ec98142_758_1_212 Bool.false Bool.false (ec98142_758_1_304 P r ec98142_758_1_213 Bool.false (nat_lit 255) (ec98142_758_1_315 P r (ec98142_758_1_95 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_758_1_81 P) (ec98142_758_1_20 P)) ec98142_758_1_147 ec98142_758_1_194 (ec98142_758_1_309 P r ec98142_758_1_73 (ec98142_758_1_95 P) (ec98142_758_1_324 P r) (ec98142_758_1_335 P r)) (ec98142_758_1_328 P r (ec98142_758_1_81 P) (ec98142_758_1_20 P) ec98142_758_1_152 ec98142_758_1_142 (ec98142_758_1_334 P r ec98142_758_1_83 (ec98142_758_1_81 P) (ec98142_758_1_330 P r) (ec98142_758_1_329 P r)) (ec98142_758_1_334 P r ec98142_758_1_65 (ec98142_758_1_20 P) (ec98142_758_1_222 P) (ec98142_758_1_323 P r))) ((ec98142_758_1_84 P).2.2.2.2.2.2.2.2.2.2.1 (ec98142_758_1_181 P)))) (ec98142_758_1_304 P r ec98142_758_1_211 Bool.false (nat_lit 255) (ec98142_758_1_315 P r (ec98142_758_1_336 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_758_1_301 P r) (ec98142_758_1_95 P)) ec98142_758_1_143 ec98142_758_1_193 (ec98142_758_1_309 P r ec98142_758_1_69 (ec98142_758_1_336 P r) (ec98142_758_1_224 P) (ec98142_758_1_319 P r)) (ec98142_758_1_328 P r (ec98142_758_1_301 P r) (ec98142_758_1_95 P) ec98142_758_1_146 ec98142_758_1_148 (ec98142_758_1_334 P r ec98142_758_1_72 (ec98142_758_1_301 P r) (ec98142_758_1_331 P r) (ec98142_758_1_303 P r)) (ec98142_758_1_334 P r ec98142_758_1_73 (ec98142_758_1_95 P) (ec98142_758_1_324 P r) (ec98142_758_1_335 P r))) ((ec98142_758_1_318 P r).2.2.2.2.1 (ec98142_758_1_338 P r h))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec98142_758_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P)) (ec98142_758_1_339 P r)

theorem ec98142_758_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real Real.instLE (ec98142_758_1_243 P r) (ec98142_758_1_61 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Iff.mpr (@LE.le.{0} Real Real.instLE (ec98142_758_1_243 P r) (ec98142_758_1_61 P)) (@LE.le.{0} Real Real.instLE (ec98142_758_1_241 P r) (ec98142_758_1_55 P)) (@Real.exp_le_exp (ec98142_758_1_241 P r) (ec98142_758_1_55 P)) (ec98142_758_1_340 P r)

theorem ec98142_758_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec98142_758_1_249 P x r) (ec98142_758_1_61 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @LE.le.trans.{0} Real Real.instPreorder (ec98142_758_1_249 P x r) (ec98142_758_1_243 P r) (ec98142_758_1_61 P) (@ec98142_758_1_7 (ec98142_758_1_249 P x r) (ec98142_758_1_243 P r) (@OAI.NumberTheory.ABC.Transport.Box.coord_lt (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec98142_758_1_54 P) x r)) (ec98142_758_1_341 P r)

theorem ec98142_758_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real Real.instLE (ec98142_758_1_252 P x r) (ec98142_758_1_61 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec98142_758_1_252 P x r) (ec98142_758_1_61 P)) (@LE.le.{0} Real Real.instLE (ec98142_758_1_251 P x r) (ec98142_758_1_61 P)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec98142_758_1_252 P x r) (ec98142_758_1_61 P)) (@LE.le.{0} Real Real.instLE (ec98142_758_1_251 P x r) (ec98142_758_1_61 P))) (@ec98142_758_1_10 (ec98142_758_1_252 P x r) (ec98142_758_1_251 P x r) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec98142_758_1_61 P)) (@abs_of_nonneg.{0} Real Real.lattice Real.instAddGroup (ec98142_758_1_251 P x r) ec98142_758_1_24 (@Nat.cast_nonneg'.{0} Real ec98142_758_1_22 Real.partialOrder ec98142_758_1_24 Real.instZeroLEOneClass (ec98142_758_1_247 P x r))))) (ec98142_758_1_342 P x r)

theorem ec98142_758_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 (ec98142_758_1_250 P x r))) (ec98142_758_1_61 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 (ec98142_758_1_250 P x r))) (ec98142_758_1_61 P)) (@LE.le.{0} Real Real.instLE (ec98142_758_1_252 P x r) (ec98142_758_1_61 P)) ((by (try delta Real.instIntCast); exact (@ec98142_758_1_10 (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec98142_758_1_11) (ec98142_758_1_250 P x r)) (ec98142_758_1_251 P x r) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec98142_758_1_15 _a) (ec98142_758_1_61 P)) (@Int.cast_natCast.{0} Real ec98142_758_1_11 (ec98142_758_1_247 P x r))))) (ec98142_758_1_343 P x r)

theorem ec98142_758_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 (ec98142_758_1_244 P x r))) (ec98142_758_1_61 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 (ec98142_758_1_244 P x r))) (ec98142_758_1_61 P)) (@LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 (ec98142_758_1_250 P x r))) (ec98142_758_1_61 P)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 (ec98142_758_1_244 P x r))) (ec98142_758_1_61 P)) (@LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 (ec98142_758_1_250 P x r))) (ec98142_758_1_61 P))) (@congrArg.{1, 1} Int Prop (ec98142_758_1_244 P x r) (ec98142_758_1_250 P x r) (fun (_a : Int) ↦ @LE.le.{0} Real Real.instLE (ec98142_758_1_15 (ec98142_758_1_12 _a)) (ec98142_758_1_61 P)) (@OAI.NumberTheory.ABC.Transport.Box.entry_val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec98142_758_1_54 P) x r))) (ec98142_758_1_344 P x r)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma tiny_box (x : Box P.s (span P 387)) : _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 385) x.val := by
  exact (@OAI.NumberTheory.ABC.Effective.Fold.Tiny.of_entry (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec98142_758_1_67 P x) (ec98142_758_1_55 P) (@ec98142_758_1_7 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98142_758_1_55 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span_pos P ec98142_758_1_49)) (ec98142_758_1_345 P x))

@[reducible] noncomputable def ec98142_1129_1_338 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec98142_1129_1_331

@[reducible] noncomputable def ec98142_1129_1_370 :
    Nat :=
  Nat.mul (nat_lit 385) ec98142_1129_1_355

@[reducible] noncomputable def ec98142_1129_1_478 :
    Nat :=
  Nat.add ec98142_1129_1_314 ec98142_1129_1_329

@[reducible] noncomputable def ec98142_1129_1_488 :
    Nat :=
  Nat.add ec98142_1129_1_350 ec98142_1129_1_338

@[reducible] noncomputable def ec98142_1129_1_499 :
    Nat :=
  Nat.add ec98142_1129_1_370 ec98142_1129_1_395

@[reducible] noncomputable def ec98142_1129_1_502 :
    Nat :=
  ec98142_1129_1_5 ec98142_1129_1_499

@[reducible] noncomputable def ec98142_1129_1_531 :
    Nat :=
  Nat.add ec98142_1129_1_353 ec98142_1129_1_495

@[reducible] noncomputable def ec98142_1129_1_534 :
    Nat :=
  Nat.add ec98142_1129_1_431 ec98142_1129_1_488

@[reducible] noncomputable def ec98142_1129_1_560 :
    Nat :=
  Nat.add ec98142_1129_1_502 ec98142_1129_1_534

@[reducible] noncomputable def ec98142_1129_1_564 :
    Nat :=
  Nat.add ec98142_1129_1_528 ec98142_1129_1_531

@[reducible] noncomputable def ec98142_1129_1_598 :
    Nat :=
  Nat.add ec98142_1129_1_560 ec98142_1129_1_573

@[reducible] noncomputable def ec98142_1129_1_615 :
    Nat :=
  Nat.add ec98142_1129_1_564 ec98142_1129_1_591

@[reducible] noncomputable def ec98142_1129_1_617 :
    Nat :=
  Nat.add ec98142_1129_1_598 ec98142_1129_1_595

theorem ec98142_1129_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (ec98142_1129_1_334 P) ec98142_1129_1_379 → @Eq.{1} Real (ec98142_1129_1_334 P) (ec98142_1129_1_310 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_397 ec98142_1129_1_379) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_607 P i (ec98142_1129_1_310 P) (ec98142_1129_1_334 P) ec98142_1129_1_397 ec98142_1129_1_379 (ec98142_1129_1_603 P i ec98142_1129_1_172 (ec98142_1129_1_310 P) (ec98142_1129_1_556 P) (ec98142_1129_1_635 P i))

theorem ec98142_1129_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_380 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_333 P) (ec98142_1129_1_27 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_458 ec98142_1129_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_606 P i (ec98142_1129_1_380 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_333 P) (ec98142_1129_1_27 P)) ec98142_1129_1_458 ec98142_1129_1_530 (ec98142_1129_1_603 P i ec98142_1129_1_285 (ec98142_1129_1_380 P) (ec98142_1129_1_594 P i) (ec98142_1129_1_623 P i)) (ec98142_1129_1_609 P i (ec98142_1129_1_333 P) (ec98142_1129_1_27 P) ec98142_1129_1_469 ec98142_1129_1_438 (ec98142_1129_1_602 P i ec98142_1129_1_301 (ec98142_1129_1_333 P) (ec98142_1129_1_597 P i) (ec98142_1129_1_601 P i)) (ec98142_1129_1_602 P i ec98142_1129_1_269 (ec98142_1129_1_27 P) (ec98142_1129_1_592 P i) (ec98142_1129_1_626 P i)))

theorem ec98142_1129_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_458 ec98142_1129_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_639 P i ((ec98142_1129_1_344 P).2.2.2.2.2.2.2.2.2.2.1 ((ec98142_1129_1_344 P).1 (ec98142_1129_1_319 P).1 (ec98142_1129_1_480 P)))

theorem ec98142_1129_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_415 ec98142_1129_1_464) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_644 P i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec98142_1129_1_91 P i) (ec98142_1129_1_371 P) (ec98142_1129_1_30 P i hi).2 (ec98142_1129_1_558 P i hi))

theorem ec98142_1129_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_27 P)) ec98142_1129_1_450 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_334 P) (ec98142_1129_1_27 P))) (Nat.add ec98142_1129_1_377 ec98142_1129_1_450) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec98142_1129_1_604 P i) (ec98142_1129_1_334 P) (ec98142_1129_1_27 P) ec98142_1129_1_377 ec98142_1129_1_450 (ec98142_1129_1_640 P i)

theorem ec98142_1129_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_552) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_552 Bool.false (nat_lit 19660799) (ec98142_1129_1_643 P i)

theorem ec98142_1129_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_612 P i ec98142_1129_1_525 Bool.false (nat_lit 19660799) (ec98142_1129_1_645 P i hi)

theorem ec98142_1129_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_256 P) (ec98142_1129_1_78 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_451 ec98142_1129_1_422) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_607 P i (ec98142_1129_1_78 P) (ec98142_1129_1_256 P) ec98142_1129_1_451 ec98142_1129_1_422 (ec98142_1129_1_614 P i (ec98142_1129_1_46 P) ec98142_1129_1_425 (nat_lit 300) (ec98142_1129_1_603 P i ec98142_1129_1_260 (ec98142_1129_1_46 P) (ec98142_1129_1_589 P i) (ec98142_1129_1_629 P i))) (ec98142_1129_1_602 P i ec98142_1129_1_249 (ec98142_1129_1_256 P) (ec98142_1129_1_579 P i) (ec98142_1129_1_631 P i))

theorem ec98142_1129_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_451 ec98142_1129_1_422) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_659 P i (ec98142_1129_1_200 P)

theorem ec98142_1129_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_531 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_528 ec98142_1129_1_531) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_608 P i ec98142_1129_1_528 ec98142_1129_1_531 Bool.false Bool.true (ec98142_1129_1_652 P i hi)

theorem ec98142_1129_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 399) ec98142_1129_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_614 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec98142_1129_1_356 (nat_lit 399) (ec98142_1129_1_655 P i)

theorem ec98142_1129_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 385) ec98142_1129_1_355) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_610 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec98142_1129_1_355 (nat_lit 385) (ec98142_1129_1_653 P i)

theorem ec98142_1129_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_25 P))) ec98142_1129_1_370 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec98142_1129_1_604 P i) (ec98142_1129_1_25 P) ec98142_1129_1_370 (ec98142_1129_1_663 P i)

theorem ec98142_1129_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 65535)) ec98142_1129_1_526) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_526 Bool.false (nat_lit 65535) (ec98142_1129_1_660 P i)

theorem ec98142_1129_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec98142_1129_1_355 → @LE.le.{0} Real Real.instLE (ec98142_1129_1_246 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_348 ec98142_1129_1_355) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_611 P i (ec98142_1129_1_246 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec98142_1129_1_348 ec98142_1129_1_355 (ec98142_1129_1_664 P i)

theorem ec98142_1129_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) ec98142_1129_1_85 ec98142_1129_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_246 P) ec98142_1129_1_85) (Nat.add ec98142_1129_1_350 ec98142_1129_1_338) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_609 P i (ec98142_1129_1_246 P) ec98142_1129_1_85 ec98142_1129_1_350 ec98142_1129_1_338 (ec98142_1129_1_665 P i)

theorem ec98142_1129_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec98142_1129_1_70 P) (ec98142_1129_1_46 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_410 ec98142_1129_1_429) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_611 P i (ec98142_1129_1_70 P) (ec98142_1129_1_46 P) ec98142_1129_1_410 ec98142_1129_1_429 (ec98142_1129_1_603 P i ec98142_1129_1_227 (ec98142_1129_1_70 P) (ec98142_1129_1_571 P i) (ec98142_1129_1_633 P i)) (ec98142_1129_1_602 P i ec98142_1129_1_260 (ec98142_1129_1_46 P) (ec98142_1129_1_589 P i) (ec98142_1129_1_629 P i))

theorem ec98142_1129_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (ec98142_1129_1_310 P) ec98142_1129_1_395 → @Eq.{1} Real (ec98142_1129_1_310 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_25 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_370 ec98142_1129_1_395) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_607 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_25 P)) (ec98142_1129_1_310 P) ec98142_1129_1_370 ec98142_1129_1_395 (ec98142_1129_1_668 P i)

theorem ec98142_1129_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec98142_1129_1_367 → @Eq.{1} Real (ec98142_1129_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_340 ec98142_1129_1_367) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_606 P i (ec98142_1129_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec98142_1129_1_340 ec98142_1129_1_367 (ec98142_1129_1_671 P i)

theorem ec98142_1129_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_527 ec98142_1129_1_517) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_527 ec98142_1129_1_517 Bool.false Bool.false (ec98142_1129_1_669 P i)

theorem ec98142_1129_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) (Nat.add ec98142_1129_1_409 ec98142_1129_1_448) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_586 P i z ec98142_1129_1_409 ec98142_1129_1_448 Bool.false Bool.false (ec98142_1129_1_587 P i z (ec98142_1129_1_349 P i z) (ec98142_1129_1_351 P i z) ec98142_1129_1_266 ec98142_1129_1_270 (ec98142_1129_1_581 P i z ec98142_1129_1_48 (ec98142_1129_1_349 P i z) (ec98142_1129_1_512 P) (ec98142_1129_1_627 P i z)) (ec98142_1129_1_583 P i z ec98142_1129_1_76 (ec98142_1129_1_351 P i z) (ec98142_1129_1_538 P i z) (ec98142_1129_1_625 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec98142_1129_1_341 P i z) (ec98142_1129_1_337 P i z) (ec98142_1129_1_294 P i z))) (ec98142_1129_1_588 P i z (ec98142_1129_1_274 P i) (ec98142_1129_1_252 P i) ec98142_1129_1_283 ec98142_1129_1_296 (ec98142_1129_1_581 P i z ec98142_1129_1_125 (ec98142_1129_1_274 P i) (ec98142_1129_1_555 P i z) (ec98142_1129_1_624 P i z)) (ec98142_1129_1_583 P i z ec98142_1129_1_157 (ec98142_1129_1_252 P i) (ec98142_1129_1_561 P i z) (ec98142_1129_1_622 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec98142_1129_1_264 P i) (ec98142_1129_1_241 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_nat (ec98142_1129_1_220 P i))))

theorem ec98142_1129_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec98142_1129_1_56) (Nat.mul (nat_lit 1048576) ec98142_1129_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_610 P i ec98142_1129_1_56 ec98142_1129_1_331 (nat_lit 1048576) (ec98142_1129_1_677 P i)

theorem ec98142_1129_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec98142_1129_1_56)) (Nat.mul (nat_lit 18446744073709551616) ec98142_1129_1_328) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_614 P i ec98142_1129_1_56 ec98142_1129_1_328 (nat_lit 18446744073709551616) (ec98142_1129_1_676 P i)

theorem ec98142_1129_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) (Nat.add ec98142_1129_1_362 ec98142_1129_1_468) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_586 P i z ec98142_1129_1_362 ec98142_1129_1_468 Bool.false Bool.false (ec98142_1129_1_587 P i z (ec98142_1129_1_368 P) (ec98142_1129_1_386 P) ec98142_1129_1_247 ec98142_1129_1_235 (ec98142_1129_1_581 P i z ec98142_1129_1_3 (ec98142_1129_1_368 P) (ec98142_1129_1_411 P) (ec98142_1129_1_628 P i z)) (ec98142_1129_1_583 P i z (nat_lit 1) (ec98142_1129_1_386 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98142_1129_1_630 P i z)) (ec98142_1129_1_373 P).2) (ec98142_1129_1_588 P i z (ec98142_1129_1_252 P i) (ec98142_1129_1_253 P i) ec98142_1129_1_295 ec98142_1129_1_307 (ec98142_1129_1_581 P i z ec98142_1129_1_157 (ec98142_1129_1_252 P i) (ec98142_1129_1_561 P i z) (ec98142_1129_1_622 P i z)) (ec98142_1129_1_583 P i z ec98142_1129_1_188 (ec98142_1129_1_253 P i) (ec98142_1129_1_568 P i z) (ec98142_1129_1_618 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec98142_1129_1_241 P i) (ec98142_1129_1_244 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec98142_1129_1_0 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))))

theorem ec98142_1129_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_410 ec98142_1129_1_429) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_675 P i (ec98142_1129_1_621 P)

theorem ec98142_1129_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add (nat_lit 0) ec98142_1129_1_331) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_613 P i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_56 (nat_lit 0) ec98142_1129_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec98142_1129_1_604 P i)) (ec98142_1129_1_677 P i)

theorem ec98142_1129_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add (nat_lit 0) ec98142_1129_1_331) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_689 P i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec98142_1129_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_334 P) (ec98142_1129_1_27 P))) (Nat.add ec98142_1129_1_377 ec98142_1129_1_450) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_649 P i (ec98142_1129_1_603 P i ec98142_1129_1_269 (ec98142_1129_1_27 P) (ec98142_1129_1_592 P i) (ec98142_1129_1_626 P i))

theorem ec98142_1129_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (ec98142_1129_1_246 P) ec98142_1129_1_350 → @LT.lt.{0} Real Real.instLT ec98142_1129_1_81 (ec98142_1129_1_246 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_336 ec98142_1129_1_350) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_613 P i ec98142_1129_1_81 (ec98142_1129_1_246 P) ec98142_1129_1_336 ec98142_1129_1_350 (ec98142_1129_1_684 P i)

theorem ec98142_1129_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_70 P) (ec98142_1129_1_132 P i)) (Nat.add ec98142_1129_1_408 ec98142_1129_1_414) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_609 P i (ec98142_1129_1_70 P) (ec98142_1129_1_132 P i) ec98142_1129_1_408 ec98142_1129_1_414 (ec98142_1129_1_602 P i ec98142_1129_1_227 (ec98142_1129_1_70 P) (ec98142_1129_1_571 P i) (ec98142_1129_1_633 P i)) (ec98142_1129_1_602 P i ec98142_1129_1_231 (ec98142_1129_1_132 P i) (ec98142_1129_1_576 P i) (ec98142_1129_1_632 P i))

theorem ec98142_1129_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_521) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_521 Bool.false (nat_lit 19660799) (ec98142_1129_1_687 P i)

theorem ec98142_1129_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 5077488423934698460055339007)) ec98142_1129_1_342) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_342 Bool.true (nat_lit 5077488423934698460055339007) (ec98142_1129_1_690 P i)

theorem ec98142_1129_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_333 P) (ec98142_1129_1_309 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_470 ec98142_1129_1_343) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_606 P i (ec98142_1129_1_333 P) (ec98142_1129_1_309 P) ec98142_1129_1_470 ec98142_1129_1_343 (ec98142_1129_1_603 P i ec98142_1129_1_301 (ec98142_1129_1_333 P) (ec98142_1129_1_597 P i) (ec98142_1129_1_601 P i)) (ec98142_1129_1_670 P i)

theorem ec98142_1129_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_470 ec98142_1129_1_343) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_697 P i (ec98142_1129_1_319 P).2

theorem ec98142_1129_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (ec98142_1129_1_376 P) ec98142_1129_1_363 → @Eq.{1} Real (ec98142_1129_1_376 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_334 P) (ec98142_1129_1_27 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_518 ec98142_1129_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_607 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_334 P) (ec98142_1129_1_27 P)) (ec98142_1129_1_376 P) ec98142_1129_1_518 ec98142_1129_1_363 (ec98142_1129_1_691 P i)

theorem ec98142_1129_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_495 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_353 ec98142_1129_1_495) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_353 ec98142_1129_1_495 Bool.true Bool.false (ec98142_1129_1_696 P i)

theorem ec98142_1129_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_516) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_516 Bool.false (nat_lit 19660799) (ec98142_1129_1_698 P i)

theorem ec98142_1129_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_523 ec98142_1129_1_553) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_523 ec98142_1129_1_553 Bool.false Bool.false (ec98142_1129_1_695 P i)

theorem ec98142_1129_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_334 P) (ec98142_1129_1_310 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_397 ec98142_1129_1_379) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_638 P i (ec98142_1129_1_642 P i)

theorem ec98142_1129_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_397 ec98142_1129_1_379) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_709 P i (ec98142_1129_1_322 P).2

theorem ec98142_1129_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_501) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_501 Bool.false (nat_lit 19660799) (ec98142_1129_1_710 P i)

theorem ec98142_1129_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_310 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_25 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_370 ec98142_1129_1_395) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_678 P i (ec98142_1129_1_602 P i ec98142_1129_1_172 (ec98142_1129_1_310 P) (ec98142_1129_1_556 P) (ec98142_1129_1_635 P i))

theorem ec98142_1129_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_370 ec98142_1129_1_395) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_717 P i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98142_1129_1_310 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98142_1129_1_257 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98142_1129_1_238 Bool.false (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 385)))))

theorem ec98142_1129_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_499) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_499 Bool.false (nat_lit 19660799) (ec98142_1129_1_718 P i)

theorem ec98142_1129_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_254 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_70 P) (ec98142_1129_1_132 P i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_399 ec98142_1129_1_519) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_606 P i (ec98142_1129_1_254 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_70 P) (ec98142_1129_1_132 P i)) ec98142_1129_1_399 ec98142_1129_1_519 (ec98142_1129_1_603 P i ec98142_1129_1_206 (ec98142_1129_1_254 P i) (ec98142_1129_1_563 P) (ec98142_1129_1_634 P i)) (ec98142_1129_1_694 P i)

theorem ec98142_1129_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec98142_1129_1_246 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_348 ec98142_1129_1_355) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_673 P i (ec98142_1129_1_653 P i)

theorem ec98142_1129_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_348 ec98142_1129_1_355) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_722 P i (ec98142_1129_1_1 P).1

theorem ec98142_1129_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_534 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_502 ec98142_1129_1_534) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_502 ec98142_1129_1_534 Bool.false Bool.true (ec98142_1129_1_720 P i)

theorem ec98142_1129_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 275251199)) ec98142_1129_1_493) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_493 Bool.false (nat_lit 275251199) (ec98142_1129_1_723 P i)

theorem ec98142_1129_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_340 ec98142_1129_1_367) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_680 P i (ec98142_1129_1_662 P i)

theorem ec98142_1129_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_340 ec98142_1129_1_367) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_729 P i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec98142_1129_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 399) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec98142_1129_1_255 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec98142_1129_1_234 Bool.false (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 399)))))

theorem ec98142_1129_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_399 ec98142_1129_1_519) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_721 P i ((ec98142_1129_1_213 P i).2.2.2.2.2.2.2.2.2.2.1 ((ec98142_1129_1_213 P i).1 (ec98142_1129_1_620 P) (ec98142_1129_1_558 P i hi)))

theorem ec98142_1129_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec98142_1129_1_376 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_334 P) (ec98142_1129_1_27 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_518 ec98142_1129_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_699 P i (ec98142_1129_1_646 P i)

theorem ec98142_1129_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_492) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_492 Bool.false (nat_lit 19660799) (ec98142_1129_1_730 P i)

theorem ec98142_1129_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_518 ec98142_1129_1_363) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_733 P i ((ec98142_1129_1_346 P).2.2.2.2.2.2.2.2.2.2.1 (ec98142_1129_1_536 P))

theorem ec98142_1129_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_541) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_612 P i ec98142_1129_1_541 Bool.false (nat_lit 19660799) (ec98142_1129_1_732 P i hi)

theorem ec98142_1129_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT ec98142_1129_1_81 (ec98142_1129_1_246 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_336 ec98142_1129_1_350) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_692 P i (ec98142_1129_1_665 P i)

theorem ec98142_1129_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_246 P) ec98142_1129_1_85) (Nat.add ec98142_1129_1_350 ec98142_1129_1_338) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_674 P i (ec98142_1129_1_683 P i)

theorem ec98142_1129_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_523 ec98142_1129_1_553) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_702 P i (ec98142_1129_1_651 P i)

theorem ec98142_1129_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_494 ec98142_1129_1_504) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_494 ec98142_1129_1_504 Bool.false Bool.false (ec98142_1129_1_734 P i)

theorem ec98142_1129_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec98142_1129_1_539) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_539 Bool.false (nat_lit 19660799) (ec98142_1129_1_735 P i)

theorem ec98142_1129_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_543 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_540 ec98142_1129_1_543) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_540 ec98142_1129_1_543 Bool.false Bool.false (ec98142_1129_1_741 P i)

theorem ec98142_1129_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_527 ec98142_1129_1_517) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_681 P i (ec98142_1129_1_701 P i)

theorem ec98142_1129_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_550 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_559 ec98142_1129_1_550) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_559 ec98142_1129_1_550 Bool.false Bool.false (ec98142_1129_1_744 P i)

theorem ec98142_1129_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98142_1129_1_256 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_246 P) ec98142_1129_1_85) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_431 ec98142_1129_1_488) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_613 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98142_1129_1_256 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98142_1129_1_246 P) ec98142_1129_1_85) ec98142_1129_1_431 ec98142_1129_1_488 (ec98142_1129_1_614 P i (ec98142_1129_1_256 P) ec98142_1129_1_421 (nat_lit 65536) (ec98142_1129_1_603 P i ec98142_1129_1_249 (ec98142_1129_1_256 P) (ec98142_1129_1_579 P i) (ec98142_1129_1_631 P i))) (ec98142_1129_1_738 P i)

theorem ec98142_1129_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_431 ec98142_1129_1_488) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_749 P i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec98142_1129_1_246 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec98142_1129_1_6 P) ec98142_1129_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

theorem ec98142_1129_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_353 ec98142_1129_1_495) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_700 P i (ec98142_1129_1_728 P i)

theorem ec98142_1129_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_494 ec98142_1129_1_504) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_740 P i (ec98142_1129_1_712 P i)

theorem ec98142_1129_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_528 ec98142_1129_1_531) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_661 P i hi (ec98142_1129_1_751 P i)

theorem ec98142_1129_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_591 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_564 ec98142_1129_1_591) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_608 P i ec98142_1129_1_564 ec98142_1129_1_591 Bool.true Bool.false (ec98142_1129_1_753 P i hi)

theorem ec98142_1129_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_540 ec98142_1129_1_543) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_742 P i (ec98142_1129_1_736 P i hi)

theorem ec98142_1129_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_549 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_577 ec98142_1129_1_549) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_608 P i ec98142_1129_1_577 ec98142_1129_1_549 Bool.false Bool.true (ec98142_1129_1_755 P i hi)

theorem ec98142_1129_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_502 ec98142_1129_1_534) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_724 P i (ec98142_1129_1_750 P i)

theorem ec98142_1129_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_573 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_560 ec98142_1129_1_573) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_560 ec98142_1129_1_573 Bool.true Bool.false (ec98142_1129_1_757 P i)

theorem ec98142_1129_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_336 ec98142_1129_1_350) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_737 P i (ec98142_1129_1_748 P)

theorem ec98142_1129_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ (nat_lit 275251198)) ec98142_1129_1_487) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_612 P i ec98142_1129_1_487 Bool.true (nat_lit 275251198) (ec98142_1129_1_759 P i)

theorem ec98142_1129_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_491 ec98142_1129_1_503) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_491 ec98142_1129_1_503 Bool.true Bool.false (ec98142_1129_1_760 P i)

theorem ec98142_1129_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_559 ec98142_1129_1_550) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_745 P i (ec98142_1129_1_752 P i)

theorem ec98142_1129_1_763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_560 ec98142_1129_1_573) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_758 P i (ec98142_1129_1_739 P i)

theorem ec98142_1129_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_595 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_598 ec98142_1129_1_595) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_608 P i ec98142_1129_1_598 ec98142_1129_1_595 Bool.true Bool.true (ec98142_1129_1_763 P i)

theorem ec98142_1129_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_564 ec98142_1129_1_591) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_754 P i hi (ec98142_1129_1_762 P i)

theorem ec98142_1129_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) ec98142_1129_1_617 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_615 ec98142_1129_1_617) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_608 P i ec98142_1129_1_615 ec98142_1129_1_617 Bool.true Bool.true (ec98142_1129_1_765 P i hi)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

@[reducible] noncomputable def ec69537_1574_1_194 :
    Nat :=
  Nat.add ec69537_1574_1_175 ec69537_1574_1_136

@[reducible] noncomputable def ec69537_1574_1_206 :
    Nat :=
  Nat.add ec69537_1574_1_176 ec69537_1574_1_194

@[reducible] noncomputable def ec69537_1574_1_212 :
    Nat :=
  Nat.add ec69537_1574_1_184 ec69537_1574_1_206

@[reducible] noncomputable def ec69537_1574_1_220 :
    Nat :=
  Nat.add ec69537_1574_1_205 ec69537_1574_1_212

@[reducible] noncomputable def ec69537_1574_1_238 :
    Nat :=
  Nat.add ec69537_1574_1_215 ec69537_1574_1_220

theorem ec69537_1574_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_206 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_184 ec69537_1574_1_206) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_184 ec69537_1574_1_206 Bool.false Bool.true (ec69537_1574_1_299 P)

theorem ec69537_1574_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (ec69537_1574_1_99 P) ec69537_1574_1_136 → @Eq.{1} Real (ec69537_1574_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_84 P) (ec69537_1574_1_17 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_175 ec69537_1574_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_84 P) (ec69537_1574_1_17 P)) (ec69537_1574_1_99 P) ec69537_1574_1_175 ec69537_1574_1_136 (ec69537_1574_1_322 P)

theorem ec69537_1574_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_145 ec69537_1574_1_182) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_335 P ((ec69537_1574_1_88 P).2.2.2.2.2.2.2.2.2.2.1 ((ec69537_1574_1_88 P).1 (ec69537_1574_1_79 P).1 (ec69537_1574_1_143 P)))

theorem ec69537_1574_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_107 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_195 ec69537_1574_1_107) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_195 ec69537_1574_1_107 Bool.false Bool.true (ec69537_1574_1_336 P)

theorem ec69537_1574_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec69537_1574_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_84 P) (ec69537_1574_1_17 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_175 ec69537_1574_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_326 P (ec69537_1574_1_254 P)

theorem ec69537_1574_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 19583999)) ec69537_1574_1_157) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_157 Bool.true (nat_lit 19583999) (ec69537_1574_1_362 P)

theorem ec69537_1574_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_159 ec69537_1574_1_169) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_159 ec69537_1574_1_169 Bool.true Bool.false (ec69537_1574_1_363 P)

theorem ec69537_1574_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_195 ec69537_1574_1_107) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_339 P (ec69537_1574_1_327 P)

theorem ec69537_1574_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_199 ec69537_1574_1_196) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_199 ec69537_1574_1_196 Bool.true Bool.true (ec69537_1574_1_368 P)

theorem ec69537_1574_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_212 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_205 ec69537_1574_1_212) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_205 ec69537_1574_1_212 Bool.true Bool.true (ec69537_1574_1_377 P)

theorem ec69537_1574_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_159 ec69537_1574_1_169) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_364 P (ec69537_1574_1_344 P)

theorem ec69537_1574_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_161 ec69537_1574_1_198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_360 P (ec69537_1574_1_379 P)

theorem ec69537_1574_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_199 ec69537_1574_1_196) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_369 P (ec69537_1574_1_380 P)

theorem ec69537_1574_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_217 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_211 ec69537_1574_1_217) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_211 ec69537_1574_1_217 Bool.true Bool.false (ec69537_1574_1_385 P)

theorem ec69537_1574_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_202 ec69537_1574_1_204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_382 P (ec69537_1574_1_384 P)

theorem ec69537_1574_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_220 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_215 ec69537_1574_1_220) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_215 ec69537_1574_1_220 Bool.false Bool.true (ec69537_1574_1_387 P)

theorem ec69537_1574_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_211 ec69537_1574_1_217) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_386 P (ec69537_1574_1_383 P)

theorem ec69537_1574_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_236 ec69537_1574_1_238) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_236 ec69537_1574_1_238 Bool.true Bool.true (ec69537_1574_1_389 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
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
@[reducible] noncomputable def ec27420_2864_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_44

omit hy in
@[reducible] noncomputable def ec27420_2864_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec27420_2864_1_42

omit hy in
@[reducible] noncomputable def ec27420_2864_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27420_2864_1_40

omit hy in
@[reducible] noncomputable def ec27420_2864_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec27420_2864_1_55

omit hy in
@[reducible] noncomputable def ec27420_2864_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_74

omit hy in
@[reducible] noncomputable def ec27420_2864_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_74

omit hy in
@[reducible] noncomputable def ec27420_2864_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_78

omit hy in
@[reducible] noncomputable def ec27420_2864_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_78

omit hy in
@[reducible] noncomputable def ec27420_2864_1_117 :
    Nat :=
  ec27420_2864_1_107 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_133 :
    Nat :=
  ec27420_2864_1_98 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_135 :
    Nat :=
  ec27420_2864_1_112 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_144 :
    Nat :=
  ec27420_2864_1_96 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_159 :
    Nat :=
  Nat.mul (nat_lit 69) ec27420_2864_1_133

omit hy in
@[reducible] noncomputable def ec27420_2864_1_164 :
    Nat :=
  ec27420_2864_1_96 ec27420_2864_1_8

omit hy in
@[reducible] noncomputable def ec27420_2864_1_169 :
    Nat :=
  ec27420_2864_1_98 ec27420_2864_1_8

omit hy in
@[reducible] noncomputable def ec27420_2864_1_177 :
    Nat :=
  Nat.mul (nat_lit 3519) ec27420_2864_1_135

omit hy in
@[reducible] noncomputable def ec27420_2864_1_181 :
    Nat :=
  ec27420_2864_1_107 ec27420_2864_1_27

omit hy in
@[reducible] noncomputable def ec27420_2864_1_187 :
    Nat :=
  ec27420_2864_1_112 ec27420_2864_1_27

omit hy in
@[reducible] noncomputable def ec27420_2864_1_198 :
    Nat :=
  ec27420_2864_1_107 ec27420_2864_1_55

omit hy in
@[reducible] noncomputable def ec27420_2864_1_205 :
    Nat :=
  ec27420_2864_1_96 ec27420_2864_1_40

omit hy in
@[reducible] noncomputable def ec27420_2864_1_208 :
    Nat :=
  ec27420_2864_1_98 ec27420_2864_1_40

omit hy in
@[reducible] noncomputable def ec27420_2864_1_214 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_2864_1_164

omit hy in
@[reducible] noncomputable def ec27420_2864_1_217 :
    Nat :=
  ec27420_2864_1_112 ec27420_2864_1_55

omit hy in
@[reducible] noncomputable def ec27420_2864_1_237 :
    Nat :=
  Nat.mul (nat_lit 300) ec27420_2864_1_217

omit hy in
@[reducible] noncomputable def ec27420_2864_1_240 :
    Nat :=
  Nat.mul (nat_lit 256) ec27420_2864_1_198

omit hy in
@[reducible] noncomputable def ec27420_2864_1_313 :
    Nat :=
  Nat.add ec27420_2864_1_169 ec27420_2864_1_205

omit hy in
@[reducible] noncomputable def ec27420_2864_1_316 :
    Nat :=
  Nat.add ec27420_2864_1_159 ec27420_2864_1_214

omit hy in
@[reducible] noncomputable def ec27420_2864_1_326 :
    Nat :=
  Nat.add ec27420_2864_1_177 ec27420_2864_1_240

omit hy in
@[reducible] noncomputable def ec27420_2864_1_334 :
    Nat :=
  Nat.add ec27420_2864_1_237 ec27420_2864_1_181

omit hy in
@[reducible] noncomputable def ec27420_2864_1_339 :
    Nat :=
  ec27420_2864_1_6 ec27420_2864_1_313

omit hy in
@[reducible] noncomputable def ec27420_2864_1_361 :
    Nat :=
  ec27420_2864_1_22 ec27420_2864_1_334

omit hy in
@[reducible] noncomputable def ec27420_2864_1_362 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec27420_2864_1_326

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


