-- Prove2me | Definitions.hex_0d.hex_8e.Def_OAIQ844VE420
-- name    : OAIQ844VE420
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:59:17.93986+00:00
-- url     : https://prove2.me/theorems/0d8e9175-5f58-5dd7-a6ec-376e721779e8
-- title:
--   Definitions bundle OAIQ844VE420 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 194 declarations of OpenAI's Lean: 73 definitions and 121 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_259`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_63`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_65`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_67`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_69`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_77`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_81`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_84`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_92`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_280`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_285`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_290`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_328`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_329`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_330`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_332`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_335`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_344`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_408`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_432`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_446`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_462`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_481`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_484`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_499`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_524`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_539`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_114` and 33 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE407`, `OAIQ844VE408`, `OAIQ844VE410`, `OAIQ844VE411`, `OAIQ844VE412` and `OAIQ844VE413` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE426`.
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
import Definitions.hex_c8.hex_40.Def_OAIQ844VE407
import Definitions.hex_99.hex_9f.Def_OAIQ844VE408
import Definitions.hex_e2.hex_61.Def_OAIQ844VE410
import Definitions.hex_b8.hex_16.Def_OAIQ844VE411
import Definitions.hex_e7.hex_99.Def_OAIQ844VE412
import Definitions.hex_99.hex_2e.Def_OAIQ844VE413

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec85815_2805_1_267 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_2805_1_257

@[reducible] noncomputable def ec85815_2805_1_276 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 88540812586949062688765)) ec85815_2805_1_267

@[reducible] noncomputable def ec85815_2805_1_280 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_65

@[reducible] noncomputable def ec85815_2805_1_285 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_70

@[reducible] noncomputable def ec85815_2805_1_290 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_2805_1_285

@[reducible] noncomputable def ec85815_2805_1_328 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_158

@[reducible] noncomputable def ec85815_2805_1_329 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_162

@[reducible] noncomputable def ec85815_2805_1_330 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_162

@[reducible] noncomputable def ec85815_2805_1_332 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_164

@[reducible] noncomputable def ec85815_2805_1_335 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_174

@[reducible] noncomputable def ec85815_2805_1_344 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_2805_1_335

@[reducible] noncomputable def ec85815_2805_1_408 :
    Nat :=
  Nat.add ec85815_2805_1_280 ec85815_2805_1_257

@[reducible] noncomputable def ec85815_2805_1_432 :
    Nat :=
  Nat.add ec85815_2805_1_290 ec85815_2805_1_329

@[reducible] noncomputable def ec85815_2805_1_446 :
    Nat :=
  Nat.add ec85815_2805_1_328 ec85815_2805_1_329

@[reducible] noncomputable def ec85815_2805_1_460 :
    Nat :=
  Nat.add ec85815_2805_1_344 ec85815_2805_1_332

@[reducible] noncomputable def ec85815_2805_1_462 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294967295)) ec85815_2805_1_460

@[reducible] noncomputable def ec85815_2805_1_481 :
    Nat :=
  Nat.add ec85815_2805_1_330 ec85815_2805_1_408

@[reducible] noncomputable def ec85815_2805_1_484 :
    Nat :=
  ec85815_2805_1_10 ec85815_2805_1_481

@[reducible] noncomputable def ec85815_2805_1_493 :
    Nat :=
  Nat.add ec85815_2805_1_446 ec85815_2805_1_276

@[reducible] noncomputable def ec85815_2805_1_499 :
    Nat :=
  Nat.add ec85815_2805_1_410 ec85815_2805_1_416

@[reducible] noncomputable def ec85815_2805_1_524 :
    Nat :=
  Nat.add ec85815_2805_1_484 ec85815_2805_1_432

@[reducible] noncomputable def ec85815_2805_1_539 :
    Nat :=
  Nat.add ec85815_2805_1_493 ec85815_2805_1_499

theorem ec85815_2805_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_189 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_229 (ec85815_2805_1_189 P f C) (ec85815_2805_1_591 P f C) (ec85815_2805_1_645 P f C)

theorem ec85815_2805_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_66 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_204 (ec85815_2805_1_66 P C) (ec85815_2805_1_582 P f C) (ec85815_2805_1_731 P f C)

theorem ec85815_2805_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_120 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_195 (ec85815_2805_1_120 f) (ec85815_2805_1_581 P f C) (ec85815_2805_1_751 P f C)

theorem ec85815_2805_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_66 P C)) ec85815_2805_1_362 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_120 f) (ec85815_2805_1_66 P C))) (Nat.add ec85815_2805_1_360 ec85815_2805_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_611 P f C (ec85815_2805_1_120 f) (ec85815_2805_1_66 P C) ec85815_2805_1_360 ec85815_2805_1_362 (ec85815_2805_1_761 P f C)

theorem ec85815_2805_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_165 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_192 (ec85815_2805_1_165 P f C) (ec85815_2805_1_565 P f C) (ec85815_2805_1_762 P f C)

theorem ec85815_2805_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_165 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_192 (ec85815_2805_1_165 P f C) (ec85815_2805_1_565 P f C) (ec85815_2805_1_762 P f C)

theorem ec85815_2805_1_779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_189 P f C) ec85815_2805_1_377 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_165 P f C) (ec85815_2805_1_189 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_356 ec85815_2805_1_377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C (ec85815_2805_1_165 P f C) (ec85815_2805_1_189 P f C) ec85815_2805_1_356 ec85815_2805_1_377 (ec85815_2805_1_774 P f C)

theorem ec85815_2805_1_782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_131 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_188 (ec85815_2805_1_131 P) (ec85815_2805_1_560 P f C) (ec85815_2805_1_772 P f C)

theorem ec85815_2805_1_818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_29 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_174 (ec85815_2805_1_29 P) (ec85815_2805_1_552 P f C) (ec85815_2805_1_803 P f C)

theorem ec85815_2805_1_827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_2805_1_29 P))) (Nat.mul (nat_lit 2) ec85815_2805_1_335) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (ec85815_2805_1_29 P) ec85815_2805_1_335 (nat_lit 2) (ec85815_2805_1_818 P f C)

theorem ec85815_2805_1_832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_164 (ec85815_2805_1_126 P) (ec85815_2805_1_549 P f C) (ec85815_2805_1_817 P f C)

theorem ec85815_2805_1_838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_126 P) ec85815_2805_1_332 → @Eq.{1} Real (ec85815_2805_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_2805_1_29 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_344 ec85815_2805_1_332) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_2805_1_29 P)) (ec85815_2805_1_126 P) ec85815_2805_1_344 ec85815_2805_1_332 (ec85815_2805_1_827 P f C)

theorem ec85815_2805_1_843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_160 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_162 (ec85815_2805_1_160 P f C) (ec85815_2805_1_545 P f C) (ec85815_2805_1_833 P f C)

theorem ec85815_2805_1_844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_160 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_162 (ec85815_2805_1_160 P f C) (ec85815_2805_1_545 P f C) (ec85815_2805_1_833 P f C)

theorem ec85815_2805_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_191 P f C) ec85815_2805_1_52) ec85815_2805_1_408 → @LT.lt.{0} Real Real.instLT (ec85815_2805_1_160 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_191 P f C) ec85815_2805_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_330 ec85815_2805_1_408) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_607 P f C (ec85815_2805_1_160 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_191 P f C) ec85815_2805_1_52) ec85815_2805_1_330 ec85815_2805_1_408 (ec85815_2805_1_843 P f C)

theorem ec85815_2805_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_185 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_158 (ec85815_2805_1_185 P f C) (ec85815_2805_1_544 P f C) (ec85815_2805_1_842 P f C)

theorem ec85815_2805_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_160 P f C) ec85815_2805_1_329 → @Eq.{1} Real (ec85815_2805_1_185 P f C) (ec85815_2805_1_160 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_328 ec85815_2805_1_329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_612 P f C (ec85815_2805_1_185 P f C) (ec85815_2805_1_160 P f C) ec85815_2805_1_328 ec85815_2805_1_329 (ec85815_2805_1_852 P f C)

theorem ec85815_2805_1_863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec85815_2805_1_165 P f C) (ec85815_2805_1_189 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_356 ec85815_2805_1_377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_779 P f C (ec85815_2805_1_666 P f C)

theorem ec85815_2805_1_869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_148 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_146 (ec85815_2805_1_148 P) (ec85815_2805_1_533 P f C) (ec85815_2805_1_862 P f C)

theorem ec85815_2805_1_896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_120 f) (ec85815_2805_1_66 P C))) (Nat.add ec85815_2805_1_360 ec85815_2805_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_769 P f C (ec85815_2805_1_753 P f C)

theorem ec85815_2805_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_165 P f C) ec85815_2805_1_355 → @Eq.{1} Real (ec85815_2805_1_165 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_120 f) (ec85815_2805_1_66 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_474 ec85815_2805_1_355) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_120 f) (ec85815_2805_1_66 P C)) (ec85815_2805_1_165 P f C) ec85815_2805_1_474 ec85815_2805_1_355 (ec85815_2805_1_896 P f C)

theorem ec85815_2805_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_99 (ec85815_2805_1_153 P) (ec85815_2805_1_478 P f C) (ec85815_2805_1_901 P f C)

theorem ec85815_2805_1_915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_32 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_82 (ec85815_2805_1_32 P) (ec85815_2805_1_429 P f C) (ec85815_2805_1_910 P f C)

theorem ec85815_2805_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_238 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_70 (ec85815_2805_1_238 P f C) (ec85815_2805_1_331 P f C) (ec85815_2805_1_914 P f C)

theorem ec85815_2805_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_191 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_65 (ec85815_2805_1_191 P f C) (ec85815_2805_1_198 P) (ec85815_2805_1_919 P f C)

theorem ec85815_2805_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_2805_1_238 P f C))) (Nat.mul (nat_lit 2) ec85815_2805_1_285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (ec85815_2805_1_238 P f C) ec85815_2805_1_285 (nat_lit 2) (ec85815_2805_1_918 P f C)

theorem ec85815_2805_1_928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_2805_1_179 (ec85815_2805_1_923 P f C)

theorem ec85815_2805_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_52 ec85815_2805_1_257 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_191 P f C) ec85815_2805_1_52) (Nat.add ec85815_2805_1_280 ec85815_2805_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_609 P f C (ec85815_2805_1_191 P f C) ec85815_2805_1_52 ec85815_2805_1_280 ec85815_2805_1_257 (ec85815_2805_1_922 P f C)

theorem ec85815_2805_1_931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_160 P f C) ec85815_2805_1_329 → @Eq.{1} Real (ec85815_2805_1_242 P f C) (ec85815_2805_1_160 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_290 ec85815_2805_1_329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_612 P f C (ec85815_2805_1_242 P f C) (ec85815_2805_1_160 P f C) ec85815_2805_1_290 ec85815_2805_1_329 (ec85815_2805_1_925 P f C)

theorem ec85815_2805_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add (nat_lit 0) ec85815_2805_1_257) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_607 P f C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_52 (nat_lit 0) ec85815_2805_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_2805_1_603 P f C)) (ec85815_2805_1_937 P f C)

theorem ec85815_2805_1_950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add (nat_lit 0) ec85815_2805_1_257) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_949 P f C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec85815_2805_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 88540812586949062688765)) ec85815_2805_1_267) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_267 Bool.true (nat_lit 88540812586949062688765) (ec85815_2805_1_950 P f C)

theorem ec85815_2805_1_972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_2805_1_29 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_344 ec85815_2805_1_332) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_838 P f C (ec85815_2805_1_832 P f C)

theorem ec85815_2805_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_344 ec85815_2805_1_332) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_972 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_2805_1_33 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec85815_2805_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 4294967295)) ec85815_2805_1_460) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_460 Bool.false (nat_lit 4294967295) (ec85815_2805_1_973 P f C)

theorem ec85815_2805_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_165 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_120 f) (ec85815_2805_1_66 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_474 ec85815_2805_1_355) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_903 P f C (ec85815_2805_1_773 P f C)

theorem ec85815_2805_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_185 P f C) (ec85815_2805_1_160 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_328 ec85815_2805_1_329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_857 P f C (ec85815_2805_1_844 P f C)

theorem ec85815_2805_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_242 P f C) (ec85815_2805_1_160 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_290 ec85815_2805_1_329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_931 P f C (ec85815_2805_1_844 P f C)

theorem ec85815_2805_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_290 ec85815_2805_1_329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1013 P f C (ec85815_2805_1_434 P f C)

theorem ec85815_2805_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_191 P f C) ec85815_2805_1_52) (Nat.add ec85815_2805_1_280 ec85815_2805_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_929 P f C (ec85815_2805_1_937 P f C)

theorem ec85815_2805_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (ec85815_2805_1_160 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_191 P f C) ec85815_2805_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_330 ec85815_2805_1_408) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_849 P f C (ec85815_2805_1_1035 P f C)

theorem ec85815_2805_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_330 ec85815_2805_1_408) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1055 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor (ec85815_2805_1_160 P f C)).2

theorem ec85815_2805_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 1)) ec85815_2805_1_481) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_481 Bool.true (nat_lit 1) (ec85815_2805_1_1056 P f C)

theorem ec85815_2805_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_484 ec85815_2805_1_432) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_484 ec85815_2805_1_432 Bool.true Bool.false (ec85815_2805_1_1057 P f C)

theorem ec85815_2805_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_484 ec85815_2805_1_432) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1059 P f C (ec85815_2805_1_1015 P f C)

theorem ec85815_2805_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C

theorem ec85815_2805_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_51

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_51

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_41

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_81 :
    Nat :=
  ec85815_3236_1_71 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_86 :
    Nat :=
  ec85815_3236_1_66 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_93 :
    Nat :=
  ec85815_3236_1_74 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_97 :
    Nat :=
  ec85815_3236_1_69 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_99 :
    Nat :=
  ec85815_3236_1_67 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_114 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_3236_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_122 :
    Nat :=
  ec85815_3236_1_66 ec85815_3236_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_123 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_3236_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_3236_1_123

omit hf hc in
theorem ec85815_3236_1_152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) ec85815_3236_1_60)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) ec85815_3236_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_3236_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_9 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) ec85815_3236_1_60) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_56 P ec85815_3236_1_60 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
theorem ec85815_3236_1_154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) ec85815_3236_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_3236_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_9 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_152 P).2.1

omit hf hc in
theorem ec85815_3236_1_161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_58 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) ec85815_3236_1_50)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) ec85815_3236_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_3236_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_58 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_58 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) ec85815_3236_1_50) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_90 P ec85815_3236_1_50 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
theorem ec85815_3236_1_162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) ec85815_3236_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_3236_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_58 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_161 P).2.1

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_176 :
    Nat :=
  Nat.add ec85815_3236_1_114 ec85815_3236_1_122

omit hf hc in
theorem ec85815_3236_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_3236_1_173 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_3236_1_173 P))) (ec85815_3236_1_173 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_3236_1_173 P)

omit hf hc in
theorem ec85815_3236_1_196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_3236_1_173 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_191 P).1

omit hf hc in
theorem ec85815_3236_1_210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_192 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_192 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_192 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_192 P))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_192 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_192 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_192 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_192 P))) (@LE.le.{0} Real Real.instLE (ec85815_3236_1_192 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_192 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_3236_1_192 P)

omit hf hc in
theorem ec85815_3236_1_213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_192 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_192 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_210 P).1

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_3236_1_199

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_215 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_3236_1_199

omit hf hc in
theorem ec85815_3236_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_73 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_73 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_73 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_73 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_73 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_73 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_73 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_73 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_73 P C) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_73 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_168 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_73 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_168 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_73 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_193 f (ec85815_3236_1_73 P C)

omit hf hc in
theorem ec85815_3236_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_73 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ (ec85815_3236_1_234 P C f).1

omit hf hc in
theorem ec85815_3236_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_3236_1_212) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_3236_1_212 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
theorem ec85815_3236_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_168 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_73 P C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ (ec85815_3236_1_234 P C f).2.2.2.2.2.2.2.2.2.2.1

omit hf hc in
theorem ec85815_3236_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_3236_1_261 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_3236_1_261 P))) (ec85815_3236_1_261 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_3236_1_261 P)

omit hf hc in
theorem ec85815_3236_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_3236_1_261 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_265 P).1

omit hf hc in
theorem ec85815_4058_1_162 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_4058_1_105 (ec85815_4058_1_117 f)) (ec85815_4058_1_117 f) Bool.false (nat_lit 20) (nat_lit 1) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4058_1_105 (ec85815_4058_1_117 f) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))

omit hf hc in
theorem ec85815_4452_1_444 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec85815_4452_1_424 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_4452_1_424 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4452_1_424

omit hf hc in
theorem ec85815_4452_1_560 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_4452_1_424 (ec85815_4452_1_57 m)) (ec85815_4452_1_57 m) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (m : Nat) ↦ ec85815_4452_1_444 (ec85815_4452_1_57 m) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit hf hc in
theorem ec85815_4452_1_658 :
    ∀ (m ν : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_567 m) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_53 ν) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_567 m) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_53 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_567 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_53 ν) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_567 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_53 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_567 m) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_567 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_53 ν) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_53 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_567 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_53 ν)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_567 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_53 ν)))))))))) :=
  fun (m ν : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)).2.2.2.2

omit hf hc in
theorem ec85815_4452_1_1006 :
    ∀ (m ν : Nat) (t : Int), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_699 m ν) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_744 m t) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_699 m ν) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_744 m t) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_699 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_744 m t)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_699 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_744 m t))))))))) :=
  fun (m ν : Nat) (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)).2.2.2.2.2

omit hf hc in
theorem ec85815_4452_1_1010 :
    ∀ (m ν : Nat) (t : Int), And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_744 m t) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_699 m ν) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_744 m t) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_699 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_744 m t)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_699 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_744 m t)))))))) :=
  fun (m ν : Nat) (t : Int) ↦ (ec85815_4452_1_1006 m ν t).2

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1855 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec85815_4452_1_699 m ν

omit hf hc in
theorem ec85815_4452_1_1856 :
    ∀ (m ν : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_567 m) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_53 ν) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_567 m) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_53 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_567 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_53 ν) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_567 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_53 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_567 m) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_567 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_53 ν) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_53 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_567 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_53 ν)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_567 m) (ec85815_4452_1_53 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_567 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_53 ν)))))))))) :=
  fun (m ν : Nat) ↦ ec85815_4452_1_658 m ν

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1859 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ ec85815_4452_1_1015 m ν t

omit hf hc in
theorem ec85815_4452_1_1860 :
    ∀ (m ν : Nat) (t : Int), And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_744 m t) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_699 m ν) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_699 m ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_744 m t) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_699 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_744 m t)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_699 m ν) (ec85815_4452_1_744 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_699 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_744 m t)))))))) :=
  fun (m ν : Nat) (t : Int) ↦ ec85815_4452_1_1010 m ν t

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_130 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_5068_1_51 (ec85815_5068_1_75 f) ec85815_5068_1_78

omit hf hc in
theorem ec85815_5068_1_177 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5068_1_75 f) ec85815_5068_1_94) (ec85815_5068_1_75 f) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_5068_1_75 f) ec85815_5068_1_94 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_5068_1_78 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_538 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_5526_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_542 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec85815_5526_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_543 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec85815_5526_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_544 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5526_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_546 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5526_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_661 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_204 ec85815_5526_1_543

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec98142_758_1_101 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec98142_758_1_99

@[reducible] noncomputable def ec98142_758_1_102 :
    Nat :=
  Nat.add (nat_lit 0) ec98142_758_1_99

@[reducible] noncomputable def ec98142_758_1_103 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_5

@[reducible] noncomputable def ec98142_758_1_110 :
    Nat :=
  Nat.mul (nat_lit 100) ec98142_758_1_103

@[reducible] noncomputable def ec98142_758_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 137835835968)) ec98142_758_1_102

@[reducible] noncomputable def ec98142_758_1_116 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_33

@[reducible] noncomputable def ec98142_758_1_121 :
    Nat :=
  ec98142_758_1_97 ec98142_758_1_44

@[reducible] noncomputable def ec98142_758_1_122 :
    Nat :=
  Nat.mul (nat_lit 385) ec98142_758_1_121

theorem ec98142_1129_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec98142_1129_1_132 P i) (ec98142_1129_1_380 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add ec98142_1129_1_415 ec98142_1129_1_464) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_611 P i (ec98142_1129_1_132 P i) (ec98142_1129_1_380 P) ec98142_1129_1_415 ec98142_1129_1_464 (ec98142_1129_1_603 P i ec98142_1129_1_231 (ec98142_1129_1_132 P i) (ec98142_1129_1_576 P i) (ec98142_1129_1_632 P i)) (ec98142_1129_1_602 P i ec98142_1129_1_285 (ec98142_1129_1_380 P) (ec98142_1129_1_594 P i) (ec98142_1129_1_623 P i))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

theorem ec69537_1574_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_85 P) (ec69537_1574_1_17 P)) ec69537_1574_1_182 → @Eq.{1} Real (ec69537_1574_1_102 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_85 P) (ec69537_1574_1_17 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_145 ec69537_1574_1_182) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_228 P (ec69537_1574_1_102 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_85 P) (ec69537_1574_1_17 P)) ec69537_1574_1_145 ec69537_1574_1_182 (ec69537_1574_1_221 P ec69537_1574_1_71 (ec69537_1574_1_102 P) (ec69537_1574_1_208 P) (ec69537_1574_1_243 P))

theorem ec69537_1574_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (ec69537_1574_1_17 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_68 (ec69537_1574_1_17 P) (ec69537_1574_1_207 P) (ec69537_1574_1_244 P)

theorem ec69537_1574_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (ec69537_1574_1_84 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_66 (ec69537_1574_1_84 P) (ec69537_1574_1_203 P) (ec69537_1574_1_248 P)

theorem ec69537_1574_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_24 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_54 (ec69537_1574_1_24 P) (ec69537_1574_1_193 P) (ec69537_1574_1_255 P)

theorem ec69537_1574_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec69537_1574_1_85 P) (ec69537_1574_1_78 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_146 ec69537_1574_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_228 P (ec69537_1574_1_85 P) (ec69537_1574_1_78 P) ec69537_1574_1_146 ec69537_1574_1_151 (ec69537_1574_1_221 P ec69537_1574_1_74 (ec69537_1574_1_85 P) (ec69537_1574_1_210 P) (ec69537_1574_1_242 P)) (ec69537_1574_1_223 P ec69537_1574_1_83 (ec69537_1574_1_78 P) (ec69537_1574_1_214 P) (ec69537_1574_1_240 P))

theorem ec69537_1574_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_146 ec69537_1574_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_261 P (ec69537_1574_1_79 P).2

theorem ec69537_1574_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec69537_1574_1_24 P))) (Nat.mul (nat_lit 300) ec69537_1574_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_227 P (ec69537_1574_1_24 P) ec69537_1574_1_133 (nat_lit 300) (ec69537_1574_1_257 P)

theorem ec69537_1574_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (ec69537_1574_1_62 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_51 (ec69537_1574_1_62 P) (ec69537_1574_1_188 P) (ec69537_1574_1_258 P)

theorem ec69537_1574_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (ec69537_1574_1_62 P) ec69537_1574_1_128 → @Eq.{1} Real (ec69537_1574_1_62 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec69537_1574_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_137 ec69537_1574_1_128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec69537_1574_1_24 P)) (ec69537_1574_1_62 P) ec69537_1574_1_137 ec69537_1574_1_128 (ec69537_1574_1_263 P)

theorem ec69537_1574_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_186 ec69537_1574_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_186 ec69537_1574_1_201 Bool.false Bool.false (ec69537_1574_1_262 P)

theorem ec69537_1574_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec69537_1574_1_174 P) (ec69537_1574_1_264 P)

theorem ec69537_1574_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec69537_1574_1_174 P) (ec69537_1574_1_264 P)

theorem ec69537_1574_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 380) ec69537_1574_1_126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_233 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec69537_1574_1_126 (nat_lit 380) (ec69537_1574_1_272 P)

theorem ec69537_1574_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 385) ec69537_1574_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_227 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec69537_1574_1_124 (nat_lit 385) (ec69537_1574_1_270 P)

theorem ec69537_1574_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_14 P))) ec69537_1574_1_130 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec69537_1574_1_224 P) (ec69537_1574_1_14 P) ec69537_1574_1_130 (ec69537_1574_1_273 P)

theorem ec69537_1574_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_56 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_43 (ec69537_1574_1_56 P) ec69537_1574_1_154 (ec69537_1574_1_275 P)

theorem ec69537_1574_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (ec69537_1574_1_76 P) ec69537_1574_1_148 → @Eq.{1} Real (ec69537_1574_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_130 ec69537_1574_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_14 P)) (ec69537_1574_1_76 P) ec69537_1574_1_130 ec69537_1574_1_148 (ec69537_1574_1_280 P)

theorem ec69537_1574_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec69537_1574_1_126 → @LE.le.{0} Real Real.instLE (ec69537_1574_1_56 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_121 ec69537_1574_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_229 P (ec69537_1574_1_56 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec69537_1574_1_121 ec69537_1574_1_126 (ec69537_1574_1_284 P)

theorem ec69537_1574_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec69537_1574_1_84 P) (ec69537_1574_1_76 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_149 ec69537_1574_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P (ec69537_1574_1_76 P) (ec69537_1574_1_84 P) ec69537_1574_1_149 ec69537_1574_1_140 (ec69537_1574_1_221 P ec69537_1574_1_77 (ec69537_1574_1_76 P) (ec69537_1574_1_213 P) (ec69537_1574_1_241 P)) (ec69537_1574_1_250 P)

theorem ec69537_1574_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_149 ec69537_1574_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_297 P (ec69537_1574_1_81 P).2

theorem ec69537_1574_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_85 P) (ec69537_1574_1_17 P)) (Nat.add ec69537_1574_1_147 ec69537_1574_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_234 P (ec69537_1574_1_85 P) (ec69537_1574_1_17 P) ec69537_1574_1_147 ec69537_1574_1_142 (ec69537_1574_1_223 P ec69537_1574_1_74 (ec69537_1574_1_85 P) (ec69537_1574_1_210 P) (ec69537_1574_1_242 P)) (ec69537_1574_1_246 P)

theorem ec69537_1574_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) ec69537_1574_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_20 ec69537_1574_1_60 ec69537_1574_1_57 (ec69537_1574_1_295 P)

theorem ec69537_1574_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec69537_1574_1_60) (Nat.mul (nat_lit 100) ec69537_1574_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_233 P ec69537_1574_1_60 ec69537_1574_1_105 (nat_lit 100) (ec69537_1574_1_301 P)

theorem ec69537_1574_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec69537_1574_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P (nat_lit 1) ec69537_1574_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19924768308)) (ec69537_1574_1_308 P)

theorem ec69537_1574_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec69537_1574_1_31)) (Nat.mul (nat_lit 69) ec69537_1574_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_227 P ec69537_1574_1_31 ec69537_1574_1_96 (nat_lit 69) (ec69537_1574_1_313 P)

theorem ec69537_1574_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec69537_1574_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_150 ec69537_1574_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_228 P (ec69537_1574_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec69537_1574_1_150 ec69537_1574_1_131 (ec69537_1574_1_221 P ec69537_1574_1_83 (ec69537_1574_1_78 P) (ec69537_1574_1_214 P) (ec69537_1574_1_240 P)) (ec69537_1574_1_274 P)

theorem ec69537_1574_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_150 ec69537_1574_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_319 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec69537_1574_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec69537_1574_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec69537_1574_1_52 Bool.false (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 385)))))

theorem ec69537_1574_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec69537_1574_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add (nat_lit 0) ec69537_1574_1_94) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_226 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec69537_1574_1_31 (nat_lit 0) ec69537_1574_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec69537_1574_1_224 P)) (ec69537_1574_1_314 P)

theorem ec69537_1574_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add (nat_lit 0) ec69537_1574_1_94) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_323 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec69537_1574_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec69537_1574_1_60) ec69537_1574_1_111 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec69537_1574_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec69537_1574_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_98 ec69537_1574_1_111) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_226 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec69537_1574_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec69537_1574_1_60) ec69537_1574_1_98 ec69537_1574_1_111 (ec69537_1574_1_318 P)

theorem ec69537_1574_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 1346053119)) ec69537_1574_1_104) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_104 Bool.true (nat_lit 1346053119) (ec69537_1574_1_324 P)

theorem ec69537_1574_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec69537_1574_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_130 ec69537_1574_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_286 P (ec69537_1574_1_223 P ec69537_1574_1_77 (ec69537_1574_1_76 P) (ec69537_1574_1_213 P) (ec69537_1574_1_241 P))

theorem ec69537_1574_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_130 ec69537_1574_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_328 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec69537_1574_1_76 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec69537_1574_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec69537_1574_1_53 Bool.false (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 380)))))

theorem ec69537_1574_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_177 ec69537_1574_1_178) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_177 ec69537_1574_1_178 Bool.false Bool.false (ec69537_1574_1_329 P)

theorem ec69537_1574_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec69537_1574_1_102 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_85 P) (ec69537_1574_1_17 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_145 ec69537_1574_1_182) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_245 P (ec69537_1574_1_300 P)

theorem ec69537_1574_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec69537_1574_1_62 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec69537_1574_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_137 ec69537_1574_1_128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_267 P (ec69537_1574_1_266 P)

theorem ec69537_1574_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_137 ec69537_1574_1_128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_337 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec69537_1574_1_3 P) ec69537_1574_1_25 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec69537_1574_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 327679)) ec69537_1574_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_171 Bool.false (nat_lit 327679) (ec69537_1574_1_338 P)

theorem ec69537_1574_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_173 ec69537_1574_1_181) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_173 ec69537_1574_1_181 Bool.false Bool.false (ec69537_1574_1_340 P)

theorem ec69537_1574_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec69537_1574_1_56 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_121 ec69537_1574_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_293 P (ec69537_1574_1_272 P)

theorem ec69537_1574_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_121 ec69537_1574_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_342 P (ec69537_1574_1_0 P).1

theorem ec69537_1574_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 4)) ec69537_1574_1_166) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_166 Bool.false (nat_lit 4) (ec69537_1574_1_343 P)

theorem ec69537_1574_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec69537_1574_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec69537_1574_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_98 ec69537_1574_1_111) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_325 P (ec69537_1574_1_309 P)

theorem ec69537_1574_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_98 ec69537_1574_1_111) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_361 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec69537_1574_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_177 ec69537_1574_1_178) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_332 P (ec69537_1574_1_320 P)

theorem ec69537_1574_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_173 ec69537_1574_1_181) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_341 P (ec69537_1574_1_298 P)

theorem ec69537_1574_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_200 ec69537_1574_1_209) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_200 ec69537_1574_1_209 Bool.false Bool.false (ec69537_1574_1_366 P)

theorem ec69537_1574_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_186 ec69537_1574_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_269 P (ec69537_1574_1_365 P)

theorem ec69537_1574_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_200 ec69537_1574_1_209) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_367 P (ec69537_1574_1_376 P)

namespace Pad

variable (b : Pad C L)

variable {x y : Label P → Mask P}

/-- Correct the helper representatives and use the identity at the target. -/
lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x P.star = y P.star) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (delta P) := by
  classical
  refine CongruentTransport.mk (transport_one ?_) ?_
  · simp [h]
    unfold delta
    positivity
  · intro i hi
    obtain ⟨R, good, eq⟩ := b.repair i hi (hx i hi).1 (hy i hi).1
      (by rw [(hx i hi).2, (hy i hi).2, h])
    exact ⟨R, good, eq.trans (red_one _).symm⟩

end Pad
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
@[reducible] noncomputable def ec27420_2864_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_56

omit hy in
@[reducible] noncomputable def ec27420_2864_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_41

omit hy in
@[reducible] noncomputable def ec27420_2864_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_56

omit hy in
@[reducible] noncomputable def ec27420_2864_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_41

omit hy in
@[reducible] noncomputable def ec27420_2864_1_77 :
    Nat :=
  ec27420_2864_1_63 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_81 :
    Nat :=
  ec27420_2864_1_67 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_84 :
    Nat :=
  ec27420_2864_1_69 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_92 :
    Nat :=
  ec27420_2864_1_65 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_118 :
    Nat :=
  Nat.mul (nat_lit 70) ec27420_2864_1_77

omit hy in
@[reducible] noncomputable def ec27420_2864_1_130 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec27420_2864_1_92

omit hy in
@[reducible] noncomputable def ec27420_2864_1_139 :
    Nat :=
  ec27420_2864_1_67 ec27420_2864_1_25

omit hy in
@[reducible] noncomputable def ec27420_2864_1_140 :
    Nat :=
  Nat.add (nat_lit 0) ec27420_2864_1_84

omit hy in
@[reducible] noncomputable def ec27420_2864_1_142 :
    Nat :=
  ec27420_2864_1_63 ec27420_2864_1_25

omit hy in
@[reducible] noncomputable def ec27420_2864_1_145 :
    Nat :=
  ec27420_2864_1_69 ec27420_2864_1_3

omit hy in
@[reducible] noncomputable def ec27420_2864_1_160 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_2864_1_139

omit hy in
@[reducible] noncomputable def ec27420_2864_1_189 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec27420_2864_1_140

omit hy in
@[reducible] noncomputable def ec27420_2864_1_259 :
    Nat :=
  Nat.add ec27420_2864_1_130 ec27420_2864_1_145

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


