-- Prove2me | Definitions.hex_c9.hex_46.Def_OAIQ844VE556
-- name    : OAIQ844VE556
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:30:09.18158+00:00
-- url     : https://prove2.me/theorems/c9465785-5709-521f-9032-9a28a145915d
-- title:
--   Definitions bundle OAIQ844VE556 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 494 declarations of OpenAI's Lean: 235 definitions and 259 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1007`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1022`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1045`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1070`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_275`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_285`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_288`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_326`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_328`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_421`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_439`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_442`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_471`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_496`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_516`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_518`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_520`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_521`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_534`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_539`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_560`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_566`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_587`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_588`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_606`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_627` and 195 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE540`, `OAIQ844VE541`, `OAIQ844VE542`, `OAIQ844VE543` and `OAIQ844VE544` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE564` and `OAIQ844VE565`.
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
import Definitions.hex_f5.hex_b4.Def_OAIQ844VE540
import Definitions.hex_e2.hex_60.Def_OAIQ844VE541
import Definitions.hex_1d.hex_b4.Def_OAIQ844VE542
import Definitions.hex_b5.hex_1f.Def_OAIQ844VE543
import Definitions.hex_0f.hex_0c.Def_OAIQ844VE544

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec85815_6426_1_739 :
    Nat :=
  Nat.add ec85815_6426_1_653 ec85815_6426_1_590

omit hf hc in
theorem ec85815_6426_1_1226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_751) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_751 Bool.false (nat_lit 49) (ec85815_6426_1_1218 P C f ν hf)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

/-! ## The padded list -/

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

lemma scales : Scales P.s L (L / (8 * P.s)) :=
  Scales.of_ge (s_min P) (large_p0 hL)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_245 :
    Nat :=
  ec47247_3900_1_233 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_275 :
    Nat :=
  ec47247_3900_1_235 ec47247_3900_1_10

omit hL in
@[reducible] noncomputable def ec47247_3900_1_285 :
    Nat :=
  ec47247_3900_1_233 ec47247_3900_1_10

omit hL in
@[reducible] noncomputable def ec47247_3900_1_288 :
    Nat :=
  ec47247_3900_1_235 ec47247_3900_1_58

omit hL in
@[reducible] noncomputable def ec47247_3900_1_306 :
    Nat :=
  ec47247_3900_1_233 ec47247_3900_1_118

omit hL in
@[reducible] noncomputable def ec47247_3900_1_325 :
    Nat :=
  ec47247_3900_1_233 ec47247_3900_1_168

omit hL in
@[reducible] noncomputable def ec47247_3900_1_326 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_3900_1_312

omit hL in
@[reducible] noncomputable def ec47247_3900_1_328 :
    Nat :=
  ec47247_3900_1_235 ec47247_3900_1_168

omit hL in
@[reducible] noncomputable def ec47247_3900_1_421 :
    Nat :=
  Nat.add ec47247_3900_1_275 ec47247_3900_1_288

omit hL in
@[reducible] noncomputable def ec47247_3900_1_439 :
    Nat :=
  Nat.add ec47247_3900_1_306 ec47247_3900_1_285

omit hL in
@[reducible] noncomputable def ec47247_3900_1_442 :
    Nat :=
  Nat.add ec47247_3900_1_328 ec47247_3900_1_245

omit hL in
@[reducible] noncomputable def ec47247_3900_1_471 :
    Nat :=
  Nat.add ec47247_3900_1_326 ec47247_3900_1_289

omit hL in
@[reducible] noncomputable def ec47247_3900_1_496 :
    Nat :=
  ec47247_3900_1_490 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_516 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_496

omit hL in
@[reducible] noncomputable def ec47247_3900_1_518 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_31

omit hL in
@[reducible] noncomputable def ec47247_3900_1_520 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_3900_1_496

omit hL in
@[reducible] noncomputable def ec47247_3900_1_521 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_3900_1_496

omit hL in
@[reducible] noncomputable def ec47247_3900_1_534 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_70

omit hL in
@[reducible] noncomputable def ec47247_3900_1_539 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21760664734616581070959280127)) ec47247_3900_1_516

omit hL in
@[reducible] noncomputable def ec47247_3900_1_547 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_97

omit hL in
@[reducible] noncomputable def ec47247_3900_1_560 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_153

omit hL in
@[reducible] noncomputable def ec47247_3900_1_566 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_220

omit hL in
@[reducible] noncomputable def ec47247_3900_1_587 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_247

omit hL in
@[reducible] noncomputable def ec47247_3900_1_588 :
    Nat :=
  Nat.add ec47247_3900_1_421 ec47247_3900_1_325

omit hL in
@[reducible] noncomputable def ec47247_3900_1_606 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_283

omit hL in
@[reducible] noncomputable def ec47247_3900_1_627 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_297

omit hL in
@[reducible] noncomputable def ec47247_3900_1_631 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_3900_1_606

omit hL in
@[reducible] noncomputable def ec47247_3900_1_643 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_303

omit hL in
@[reducible] noncomputable def ec47247_3900_1_648 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_327

omit hL in
@[reducible] noncomputable def ec47247_3900_1_661 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_350

omit hL in
@[reducible] noncomputable def ec47247_3900_1_672 :
    Nat :=
  Nat.mul (nat_lit 3) ec47247_3900_1_661

omit hL in
@[reducible] noncomputable def ec47247_3900_1_681 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_369

omit hL in
@[reducible] noncomputable def ec47247_3900_1_692 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_387

omit hL in
@[reducible] noncomputable def ec47247_3900_1_699 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_403

omit hL in
@[reducible] noncomputable def ec47247_3900_1_713 :
    Nat :=
  Nat.add ec47247_3900_1_439 ec47247_3900_1_471

omit hL in
@[reducible] noncomputable def ec47247_3900_1_714 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_423

omit hL in
@[reducible] noncomputable def ec47247_3900_1_718 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_440

omit hL in
@[reducible] noncomputable def ec47247_3900_1_728 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_459

omit hL in
@[reducible] noncomputable def ec47247_3900_1_731 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_469

omit hL in
@[reducible] noncomputable def ec47247_3900_1_747 :
    Nat :=
  Nat.add ec47247_3900_1_442 ec47247_3900_1_588

omit hL in
@[reducible] noncomputable def ec47247_3900_1_761 :
    Nat :=
  Nat.add ec47247_3900_1_546 ec47247_3900_1_520

omit hL in
@[reducible] noncomputable def ec47247_3900_1_773 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 589823)) ec47247_3900_1_761

omit hL in
@[reducible] noncomputable def ec47247_3900_1_777 :
    Nat :=
  Nat.add ec47247_3900_1_522 ec47247_3900_1_566

omit hL in
@[reducible] noncomputable def ec47247_3900_1_778 :
    Nat :=
  Nat.add ec47247_3900_1_566 ec47247_3900_1_521

omit hL in
@[reducible] noncomputable def ec47247_3900_1_783 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1179647998)) ec47247_3900_1_777

omit hL in
@[reducible] noncomputable def ec47247_3900_1_807 :
    Nat :=
  Nat.add ec47247_3900_1_569 ec47247_3900_1_606

omit hL in
@[reducible] noncomputable def ec47247_3900_1_811 :
    Nat :=
  Nat.add ec47247_3900_1_663 ec47247_3900_1_534

omit hL in
@[reducible] noncomputable def ec47247_3900_1_815 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1179647999)) ec47247_3900_1_807

omit hL in
@[reducible] noncomputable def ec47247_3900_1_816 :
    Nat :=
  Nat.add ec47247_3900_1_627 ec47247_3900_1_587

omit hL in
@[reducible] noncomputable def ec47247_3900_1_819 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58982399)) ec47247_3900_1_811

omit hL in
@[reducible] noncomputable def ec47247_3900_1_823 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_816

omit hL in
@[reducible] noncomputable def ec47247_3900_1_834 :
    Nat :=
  Nat.add ec47247_3900_1_697 ec47247_3900_1_547

omit hL in
@[reducible] noncomputable def ec47247_3900_1_839 :
    Nat :=
  Nat.add ec47247_3900_1_514 ec47247_3900_1_718

omit hL in
@[reducible] noncomputable def ec47247_3900_1_840 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_834

omit hL in
@[reducible] noncomputable def ec47247_3900_1_844 :
    Nat :=
  Nat.add ec47247_3900_1_643 ec47247_3900_1_648

omit hL in
@[reducible] noncomputable def ec47247_3900_1_845 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_839

omit hL in
@[reducible] noncomputable def ec47247_3900_1_855 :
    Nat :=
  Nat.add ec47247_3900_1_654 ec47247_3900_1_672

omit hL in
@[reducible] noncomputable def ec47247_3900_1_856 :
    Nat :=
  Nat.add ec47247_3900_1_644 ec47247_3900_1_681

omit hL in
@[reducible] noncomputable def ec47247_3900_1_857 :
    Nat :=
  Nat.add ec47247_3900_1_726 ec47247_3900_1_560

omit hL in
@[reducible] noncomputable def ec47247_3900_1_861 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_855

omit hL in
@[reducible] noncomputable def ec47247_3900_1_862 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_857

omit hL in
@[reducible] noncomputable def ec47247_3900_1_863 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_856

omit hL in
@[reducible] noncomputable def ec47247_3900_1_874 :
    Nat :=
  Nat.add ec47247_3900_1_695 ec47247_3900_1_679

omit hL in
@[reducible] noncomputable def ec47247_3900_1_877 :
    Nat :=
  Nat.add ec47247_3900_1_631 ec47247_3900_1_731

omit hL in
@[reducible] noncomputable def ec47247_3900_1_880 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec47247_3900_1_874

omit hL in
@[reducible] noncomputable def ec47247_3900_1_884 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_877

omit hL in
@[reducible] noncomputable def ec47247_3900_1_885 :
    Nat :=
  Nat.add ec47247_3900_1_773 ec47247_3900_1_539

omit hL in
@[reducible] noncomputable def ec47247_3900_1_889 :
    Nat :=
  Nat.add ec47247_3900_1_788 ec47247_3900_1_518

omit hL in
@[reducible] noncomputable def ec47247_3900_1_892 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_889

omit hL in
@[reducible] noncomputable def ec47247_3900_1_893 :
    Nat :=
  Nat.add ec47247_3900_1_732 ec47247_3900_1_699

omit hL in
@[reducible] noncomputable def ec47247_3900_1_894 :
    Nat :=
  Nat.add ec47247_3900_1_728 ec47247_3900_1_714

omit hL in
@[reducible] noncomputable def ec47247_3900_1_895 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_893

omit hL in
@[reducible] noncomputable def ec47247_3900_1_909 :
    Nat :=
  Nat.add ec47247_3900_1_686 ec47247_3900_1_778

omit hL in
@[reducible] noncomputable def ec47247_3900_1_927 :
    Nat :=
  Nat.add ec47247_3900_1_630 ec47247_3900_1_844

omit hL in
@[reducible] noncomputable def ec47247_3900_1_932 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_927

omit hL in
@[reducible] noncomputable def ec47247_3900_1_960 :
    Nat :=
  Nat.add ec47247_3900_1_886 ec47247_3900_1_692

omit hL in
@[reducible] noncomputable def ec47247_3900_1_961 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_960

omit hL in
@[reducible] noncomputable def ec47247_3900_1_965 :
    Nat :=
  Nat.add ec47247_3900_1_783 ec47247_3900_1_845

omit hL in
@[reducible] noncomputable def ec47247_3900_1_968 :
    Nat :=
  Nat.add ec47247_3900_1_720 ec47247_3900_1_894

omit hL in
@[reducible] noncomputable def ec47247_3900_1_970 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_968

omit hL in
@[reducible] noncomputable def ec47247_3900_1_982 :
    Nat :=
  Nat.add ec47247_3900_1_823 ec47247_3900_1_861

omit hL in
@[reducible] noncomputable def ec47247_3900_1_999 :
    Nat :=
  Nat.add ec47247_3900_1_862 ec47247_3900_1_884

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1001 :
    Nat :=
  Nat.add ec47247_3900_1_819 ec47247_3900_1_909

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1007 :
    Nat :=
  Nat.add ec47247_3900_1_880 ec47247_3900_1_895

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1012 :
    Nat :=
  Nat.add ec47247_3900_1_932 ec47247_3900_1_840

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1022 :
    Nat :=
  Nat.add ec47247_3900_1_814 ec47247_3900_1_982

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1029 :
    Nat :=
  Nat.add ec47247_3900_1_892 ec47247_3900_1_965

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1037 :
    Nat :=
  Nat.add ec47247_3900_1_815 ec47247_3900_1_1007

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1042 :
    Nat :=
  Nat.add ec47247_3900_1_863 ec47247_3900_1_1012

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1045 :
    Nat :=
  Nat.add ec47247_3900_1_961 ec47247_3900_1_970

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1052 :
    Nat :=
  Nat.add ec47247_3900_1_885 ec47247_3900_1_1037

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1063 :
    Nat :=
  Nat.add ec47247_3900_1_999 ec47247_3900_1_1022

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1070 :
    Nat :=
  Nat.add ec47247_3900_1_1001 ec47247_3900_1_1042

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1075 :
    Nat :=
  Nat.add ec47247_3900_1_1045 ec47247_3900_1_1029

omit hL in
theorem ec47247_3900_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) ec47247_3900_1_83 ec47247_3900_1_496 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_3900_1_83) (Nat.mul n ec47247_3900_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1084 P L ec47247_3900_1_83 ec47247_3900_1_496

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1106 :
    Nat :=
  Nat.add ec47247_3900_1_1052 ec47247_3900_1_1063

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1119 :
    Nat :=
  Nat.add ec47247_3900_1_1070 ec47247_3900_1_1075

omit hL in
theorem ec47247_3900_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_21 L) ec47247_3900_1_547 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_495 P) (ec47247_3900_1_21 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_697 ec47247_3900_1_547) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1083 P L (ec47247_3900_1_495 P) (ec47247_3900_1_21 L) ec47247_3900_1_697 ec47247_3900_1_547 (ec47247_3900_1_1168 P L)

omit hL in
theorem ec47247_3900_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_429 P) (ec47247_3900_1_400 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_732 ec47247_3900_1_699) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1089 P L (ec47247_3900_1_400 P) (ec47247_3900_1_429 P) ec47247_3900_1_732 ec47247_3900_1_699 (ec47247_3900_1_1081 P L ec47247_3900_1_469 (ec47247_3900_1_400 P) (ec47247_3900_1_1074 P L) (ec47247_3900_1_1079 P L)) (ec47247_3900_1_1080 P L ec47247_3900_1_403 (ec47247_3900_1_429 P) (ec47247_3900_1_1048 P L) (ec47247_3900_1_1156 P L))

omit hL in
theorem ec47247_3900_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_732 ec47247_3900_1_699) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1181 P L (ec47247_3900_1_415 P)

omit hL in
theorem ec47247_3900_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_426 P) (ec47247_3900_1_48 P)) (Nat.add ec47247_3900_1_728 ec47247_3900_1_714) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1090 P L (ec47247_3900_1_426 P) (ec47247_3900_1_48 P) ec47247_3900_1_728 ec47247_3900_1_714 (ec47247_3900_1_1080 P L ec47247_3900_1_459 (ec47247_3900_1_426 P) (ec47247_3900_1_1069 P L) (ec47247_3900_1_1147 P L)) (ec47247_3900_1_1080 P L ec47247_3900_1_423 (ec47247_3900_1_48 P) (ec47247_3900_1_1057 P L) (ec47247_3900_1_1153 P L))

omit hL in
theorem ec47247_3900_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_333 P) ec47247_3900_1_679 → @Eq.{1} Real (ec47247_3900_1_333 P) (ec47247_3900_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_695 ec47247_3900_1_679) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1089 P L (ec47247_3900_1_103 P) (ec47247_3900_1_333 P) ec47247_3900_1_695 ec47247_3900_1_679 (ec47247_3900_1_1180 P L)

omit hL in
theorem ec47247_3900_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_893) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_893 Bool.false (nat_lit 19660799) (ec47247_3900_1_1182 P L)

omit hL in
theorem ec47247_3900_1_1199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_322 P) ec47247_3900_1_135) ec47247_3900_1_778 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_333 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_322 P) ec47247_3900_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_686 ec47247_3900_1_778) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1085 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_333 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_322 P) ec47247_3900_1_135) ec47247_3900_1_686 ec47247_3900_1_778 (ec47247_3900_1_1190 P L)

omit hL in
theorem ec47247_3900_1_1200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec47247_3900_1_44) (Nat.mul (nat_lit 3) ec47247_3900_1_661) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1084 P L ec47247_3900_1_44 ec47247_3900_1_661 (nat_lit 3) (ec47247_3900_1_1196 P L)

omit hL in
theorem ec47247_3900_1_1201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) ec47247_3900_1_329 ec47247_3900_1_534 → @Eq.{1} Real ec47247_3900_1_44 ec47247_3900_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_663 ec47247_3900_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1088 P L ec47247_3900_1_44 ec47247_3900_1_329 ec47247_3900_1_663 ec47247_3900_1_534 (ec47247_3900_1_1197 P L)

omit hL in
theorem ec47247_3900_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) ec47247_3900_1_87 ec47247_3900_1_672 → @Eq.{1} Real ec47247_3900_1_49 ec47247_3900_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_654 ec47247_3900_1_672) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1088 P L ec47247_3900_1_49 ec47247_3900_1_87 ec47247_3900_1_654 ec47247_3900_1_672 (ec47247_3900_1_1203 P L)

omit hL in
theorem ec47247_3900_1_1212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) ec47247_3900_1_49 ec47247_3900_1_648 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_96 P) ec47247_3900_1_49) (Nat.add ec47247_3900_1_643 ec47247_3900_1_648) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1090 P L (ec47247_3900_1_96 P) ec47247_3900_1_49 ec47247_3900_1_643 ec47247_3900_1_648 (ec47247_3900_1_1209 P L)

omit hL in
theorem ec47247_3900_1_1213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_64 P) ec47247_3900_1_681 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_96 P) (ec47247_3900_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_644 ec47247_3900_1_681) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1083 P L (ec47247_3900_1_96 P) (ec47247_3900_1_64 P) ec47247_3900_1_644 ec47247_3900_1_681 (ec47247_3900_1_1208 P L)

omit hL in
theorem ec47247_3900_1_1222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_495 P) ec47247_3900_1_692 → @Eq.{1} Real (ec47247_3900_1_495 P) (ec47247_3900_1_467 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_886 ec47247_3900_1_692) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1089 P L (ec47247_3900_1_467 P) (ec47247_3900_1_495 P) ec47247_3900_1_886 ec47247_3900_1_692 (ec47247_3900_1_1211 P L)

omit hL in
theorem ec47247_3900_1_1223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_416 P))) ec47247_3900_1_627 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1091 P L (ec47247_3900_1_416 P) ec47247_3900_1_627 (ec47247_3900_1_1217 P L)

omit hL in
theorem ec47247_3900_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_237 P) ec47247_3900_1_844 → @Eq.{1} Real (ec47247_3900_1_416 P) (ec47247_3900_1_237 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_630 ec47247_3900_1_844) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1088 P L (ec47247_3900_1_416 P) (ec47247_3900_1_237 P) ec47247_3900_1_630 ec47247_3900_1_844 (ec47247_3900_1_1216 P L)

omit hL in
theorem ec47247_3900_1_1229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_494 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_426 P) (ec47247_3900_1_48 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_720 ec47247_3900_1_894) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1088 P L (ec47247_3900_1_494 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_426 P) (ec47247_3900_1_48 P)) ec47247_3900_1_720 ec47247_3900_1_894 (ec47247_3900_1_1081 P L ec47247_3900_1_440 (ec47247_3900_1_494 P) (ec47247_3900_1_1059 P L) (ec47247_3900_1_1151 P L)) (ec47247_3900_1_1183 P L)

omit hL in
theorem ec47247_3900_1_1230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_444 P) ec47247_3900_1_587 → @Eq.{1} Real (ec47247_3900_1_444 P) (ec47247_3900_1_428 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_627 ec47247_3900_1_587) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1089 P L (ec47247_3900_1_428 P) (ec47247_3900_1_444 P) ec47247_3900_1_627 ec47247_3900_1_587 (ec47247_3900_1_1223 P L)

omit hL in
theorem ec47247_3900_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 300) ec47247_3900_1_606) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1084 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_606 (nat_lit 300) (ec47247_3900_1_1227 P L)

omit hL in
theorem ec47247_3900_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_720 ec47247_3900_1_894) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1229 P L ((ec47247_3900_1_447 P).2.2.2.2.2.2.2.2.2.2.1 ((ec47247_3900_1_447 P).1 (ec47247_3900_1_413 P).1 (ec47247_3900_1_671 P)))

omit hL in
theorem ec47247_3900_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_41 P))) ec47247_3900_1_631 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1091 P L (ec47247_3900_1_41 P) ec47247_3900_1_631 (ec47247_3900_1_1231 P L)

omit hL in
theorem ec47247_3900_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_968) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_968 Bool.false (nat_lit 19660799) (ec47247_3900_1_1233 P L)

omit hL in
theorem ec47247_3900_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_400 P) ec47247_3900_1_731 → @Eq.{1} Real (ec47247_3900_1_400 P) (ec47247_3900_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_631 ec47247_3900_1_731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1089 P L (ec47247_3900_1_75 P) (ec47247_3900_1_400 P) ec47247_3900_1_631 ec47247_3900_1_731 (ec47247_3900_1_1239 P L)

omit hL in
theorem ec47247_3900_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) ec47247_3900_1_135 ec47247_3900_1_521 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_322 P) ec47247_3900_1_135) (Nat.add ec47247_3900_1_566 ec47247_3900_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1090 P L (ec47247_3900_1_322 P) ec47247_3900_1_135 ec47247_3900_1_566 ec47247_3900_1_521 (ec47247_3900_1_1243 P L)

omit hL in
theorem ec47247_3900_1_1255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_606 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_322 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_569 ec47247_3900_1_606) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1083 P L (ec47247_3900_1_322 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_569 ec47247_3900_1_606 (ec47247_3900_1_1244 P L)

omit hL in
theorem ec47247_3900_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_400 P) (ec47247_3900_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_631 ec47247_3900_1_731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1252 P L (ec47247_3900_1_1080 P L ec47247_3900_1_469 (ec47247_3900_1_400 P) (ec47247_3900_1_1074 P L) (ec47247_3900_1_1079 P L))

omit hL in
theorem ec47247_3900_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_631 ec47247_3900_1_731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1271 P L (ec47247_3900_1_746 P)

omit hL in
theorem ec47247_3900_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_877) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_877 Bool.false (nat_lit 19660799) (ec47247_3900_1_1273 P L)

omit hL in
theorem ec47247_3900_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) ec47247_3900_1_137 ec47247_3900_1_520 → @LT.lt.{0} Real Real.instLT ec47247_3900_1_347 ec47247_3900_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_546 ec47247_3900_1_520) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1085 P L ec47247_3900_1_347 ec47247_3900_1_137 ec47247_3900_1_546 ec47247_3900_1_520 (ec47247_3900_1_1280 P L)

omit hL in
theorem ec47247_3900_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_494 P) ec47247_3900_1_718 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_507 P L) (ec47247_3900_1_494 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_514 ec47247_3900_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1083 P L (ec47247_3900_1_507 P L) (ec47247_3900_1_494 P) ec47247_3900_1_514 ec47247_3900_1_718 (ec47247_3900_1_1277 P L)

omit hL in
theorem ec47247_3900_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_333 P) (ec47247_3900_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_695 ec47247_3900_1_679) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1188 P L (ec47247_3900_1_1186 P L)

omit hL in
theorem ec47247_3900_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_695 ec47247_3900_1_679) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1291 P L (ec47247_3900_1_270 P)

omit hL in
theorem ec47247_3900_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_3900_1_83) (Nat.mul (nat_lit 70) ec47247_3900_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1096 P L (nat_lit 70) (ec47247_3900_1_1286 P L)

omit hL in
theorem ec47247_3900_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_3900_1_83) (Nat.mul (nat_lit 1048576) ec47247_3900_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1096 P L (nat_lit 1048576) (ec47247_3900_1_1286 P L)

omit hL in
theorem ec47247_3900_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_426 P) (ec47247_3900_1_399 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_726 ec47247_3900_1_560) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1088 P L (ec47247_3900_1_426 P) (ec47247_3900_1_399 P) ec47247_3900_1_726 ec47247_3900_1_560 (ec47247_3900_1_1081 P L ec47247_3900_1_459 (ec47247_3900_1_426 P) (ec47247_3900_1_1069 P L) (ec47247_3900_1_1147 P L)) (ec47247_3900_1_1257 P L)

omit hL in
theorem ec47247_3900_1_1298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_726 ec47247_3900_1_560) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1297 P L (ec47247_3900_1_413 P).2

omit hL in
theorem ec47247_3900_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_3900_1_874) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_874 Bool.false (nat_lit 65535) (ec47247_3900_1_1292 P L)

omit hL in
theorem ec47247_3900_1_1300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add (nat_lit 0) ec47247_3900_1_496) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1085 P L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 (nat_lit 0) ec47247_3900_1_496 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3900_1_1078 P L)) (ec47247_3900_1_1286 P L)

omit hL in
theorem ec47247_3900_1_1301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add (nat_lit 0) ec47247_3900_1_496) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1300 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_3900_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_322 P) ec47247_3900_1_566 → @LT.lt.{0} Real Real.instLT ec47247_3900_1_129 (ec47247_3900_1_322 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_522 ec47247_3900_1_566) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1085 P L ec47247_3900_1_129 (ec47247_3900_1_322 P) ec47247_3900_1_522 ec47247_3900_1_566 (ec47247_3900_1_1293 P L)

omit hL in
theorem ec47247_3900_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_857) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_857 Bool.false (nat_lit 19660799) (ec47247_3900_1_1298 P L)

omit hL in
theorem ec47247_3900_1_1305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 21760664734616581070959280127)) ec47247_3900_1_516) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_516 Bool.true (nat_lit 21760664734616581070959280127) (ec47247_3900_1_1301 P L)

omit hL in
theorem ec47247_3900_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_895 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_880 ec47247_3900_1_895) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_880 ec47247_3900_1_895 Bool.false Bool.false (ec47247_3900_1_1299 P L)

omit hL in
theorem ec47247_3900_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_495 P) (ec47247_3900_1_467 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_886 ec47247_3900_1_692) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1222 P L (ec47247_3900_1_1169 P L)

omit hL in
theorem ec47247_3900_1_1308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_886 ec47247_3900_1_692) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1307 P L (ec47247_3900_1_915 P)

omit hL in
theorem ec47247_3900_1_1313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_96 P) (ec47247_3900_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_644 ec47247_3900_1_681) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1213 P L (ec47247_3900_1_1174 P L)

omit hL in
theorem ec47247_3900_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_884 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_862 ec47247_3900_1_884) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_862 ec47247_3900_1_884 Bool.false Bool.false (ec47247_3900_1_1304 P L)

omit hL in
theorem ec47247_3900_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_960) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_960 Bool.false (nat_lit 19660799) (ec47247_3900_1_1308 P L)

omit hL in
theorem ec47247_3900_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_644 ec47247_3900_1_681) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1313 P L (ec47247_3900_1_1113 P)

omit hL in
theorem ec47247_3900_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_961 ec47247_3900_1_970) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_961 ec47247_3900_1_970 Bool.false Bool.false (ec47247_3900_1_1316 P L)

omit hL in
theorem ec47247_3900_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_49 ec47247_3900_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_654 ec47247_3900_1_672) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1206 P L (ec47247_3900_1_1200 P L)

omit hL in
theorem ec47247_3900_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_654 ec47247_3900_1_672) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1321 P L ec47247_3900_1_124

omit hL in
theorem ec47247_3900_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_856) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_856 Bool.false (nat_lit 19660799) (ec47247_3900_1_1317 P L)

omit hL in
theorem ec47247_3900_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_507 P L) (ec47247_3900_1_494 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_514 ec47247_3900_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1289 P L (ec47247_3900_1_1080 P L ec47247_3900_1_440 (ec47247_3900_1_494 P) (ec47247_3900_1_1059 P L) (ec47247_3900_1_1151 P L))

omit hL in
theorem ec47247_3900_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_855) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_855 Bool.false (nat_lit 19660799) (ec47247_3900_1_1322 P L)

omit hL in
theorem ec47247_3900_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_863 ec47247_3900_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_863 ec47247_3900_1_1012 Bool.false Bool.false (ec47247_3900_1_1323 P L)

omit hL in
theorem ec47247_3900_1_1332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_96 P) ec47247_3900_1_49) (Nat.add ec47247_3900_1_643 ec47247_3900_1_648) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1212 P L (ec47247_3900_1_1204 P L)

omit hL in
theorem ec47247_3900_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_495 P) (ec47247_3900_1_21 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_697 ec47247_3900_1_547) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1173 P L (ec47247_3900_1_1262 P L)

omit hL in
theorem ec47247_3900_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_697 ec47247_3900_1_547) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1333 P L (ec47247_3900_1_920 P L hL)

omit hL in
theorem ec47247_3900_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_834) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_834 Bool.false (nat_lit 19660799) (ec47247_3900_1_1334 P L hL)

omit hL in
theorem ec47247_3900_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_44 ec47247_3900_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_663 ec47247_3900_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1201 P L (ec47247_3900_1_1267 P L)

omit hL in
theorem ec47247_3900_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_663 ec47247_3900_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1343 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hL in
theorem ec47247_3900_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_444 P) (ec47247_3900_1_428 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_627 ec47247_3900_1_587) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1230 P L (ec47247_3900_1_1236 P L)

omit hL in
theorem ec47247_3900_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_627 ec47247_3900_1_587) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1348 P L (ec47247_3900_1_425 P)

omit hL in
theorem ec47247_3900_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 58982399)) ec47247_3900_1_811) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_811 Bool.false (nat_lit 58982399) (ec47247_3900_1_1344 P L)

omit hL in
theorem ec47247_3900_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_816 Bool.false (nat_lit 19660799) (ec47247_3900_1_1349 P L)

omit hL in
theorem ec47247_3900_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_322 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_569 ec47247_3900_1_606) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1255 P L (ec47247_3900_1_1227 P L)

omit hL in
theorem ec47247_3900_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_569 ec47247_3900_1_606) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1353 P L (ec47247_3900_1_37 P)

omit hL in
theorem ec47247_3900_1_1355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_909 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_819 ec47247_3900_1_909) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_819 ec47247_3900_1_909 Bool.false Bool.true (ec47247_3900_1_1350 P L)

omit hL in
theorem ec47247_3900_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 1179647999)) ec47247_3900_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_807 Bool.false (nat_lit 1179647999) (ec47247_3900_1_1354 P L)

omit hL in
theorem ec47247_3900_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_823 ec47247_3900_1_861) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_823 ec47247_3900_1_861 Bool.false Bool.false (ec47247_3900_1_1352 P L)

omit hL in
theorem ec47247_3900_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_880 ec47247_3900_1_895) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1306 P L (ec47247_3900_1_1189 P L)

omit hL in
theorem ec47247_3900_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1007 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_815 ec47247_3900_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_815 ec47247_3900_1_1007 Bool.false Bool.false (ec47247_3900_1_1358 P L)

omit hL in
theorem ec47247_3900_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (ec47247_3900_1_507 P L) ec47247_3900_1_518 → @Eq.{1} Real (ec47247_3900_1_507 P L) (ec47247_3900_1_477 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_788 ec47247_3900_1_518) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1089 P L (ec47247_3900_1_477 P L) (ec47247_3900_1_507 P L) ec47247_3900_1_788 ec47247_3900_1_518 (ec47247_3900_1_1368 P L)

omit hL in
theorem ec47247_3900_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_982 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_814 ec47247_3900_1_982) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_814 ec47247_3900_1_982 Bool.false Bool.false (ec47247_3900_1_1367 P L)

omit hL in
theorem ec47247_3900_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_322 P) ec47247_3900_1_135) (Nat.add ec47247_3900_1_566 ec47247_3900_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1254 P L (ec47247_3900_1_1295 P L)

omit hL in
theorem ec47247_3900_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT ec47247_3900_1_129 (ec47247_3900_1_322 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_522 ec47247_3900_1_566) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1302 P L (ec47247_3900_1_1243 P L)

omit hL in
theorem ec47247_3900_1_1386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_416 P) (ec47247_3900_1_237 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_630 ec47247_3900_1_844) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1224 P L (ec47247_3900_1_1332 P L)

omit hL in
theorem ec47247_3900_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_961 ec47247_3900_1_970) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1319 P L (ec47247_3900_1_1246 P L)

omit hL in
theorem ec47247_3900_1_1391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT ec47247_3900_1_347 ec47247_3900_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_546 ec47247_3900_1_520) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1288 P L (ec47247_3900_1_1294 P L)

omit hL in
theorem ec47247_3900_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_546 ec47247_3900_1_520) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1391 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hL in
theorem ec47247_3900_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_630 ec47247_3900_1_844) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1386 P L (ec47247_3900_1_1116 P)

omit hL in
theorem ec47247_3900_1_1395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 589823)) ec47247_3900_1_761) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_761 Bool.true (nat_lit 589823) (ec47247_3900_1_1392 P L)

omit hL in
theorem ec47247_3900_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1029 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_1045 ec47247_3900_1_1029) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_1045 ec47247_3900_1_1029 Bool.false Bool.true (ec47247_3900_1_1387 P L)

omit hL in
theorem ec47247_3900_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_927) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_927 Bool.false (nat_lit 19660799) (ec47247_3900_1_1394 P L)

omit hL in
theorem ec47247_3900_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_773 ec47247_3900_1_539) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_773 ec47247_3900_1_539 Bool.true Bool.true (ec47247_3900_1_1395 P L)

omit hL in
theorem ec47247_3900_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_862 ec47247_3900_1_884) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1314 P L (ec47247_3900_1_1284 P L)

omit hL in
theorem ec47247_3900_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_932 ec47247_3900_1_840) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_932 ec47247_3900_1_840 Bool.false Bool.false (ec47247_3900_1_1398 P L)

omit hL in
theorem ec47247_3900_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1022 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_999 ec47247_3900_1_1022) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_999 ec47247_3900_1_1022 Bool.false Bool.false (ec47247_3900_1_1401 P L)

omit hL in
theorem ec47247_3900_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_846 ec47247_3900_1_836) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1413 P L (ec47247_3900_1_1111 P)

omit hL in
theorem ec47247_3900_1_1421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_333 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_322 P) ec47247_3900_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_686 ec47247_3900_1_778) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1199 P L (ec47247_3900_1_1379 P L)

omit hL in
theorem ec47247_3900_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_686 ec47247_3900_1_778) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1421 P L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_3900_1_322 P)).2.1 (ec47247_3900_1_231 P))

omit hL in
theorem ec47247_3900_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1562294349986201599)) ec47247_3900_1_979) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_979 Bool.false (nat_lit 1562294349986201599) (ec47247_3900_1_1417 P L)

omit hL in
theorem ec47247_3900_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_983 ec47247_3900_1_912) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_983 ec47247_3900_1_912 Bool.false Bool.false (ec47247_3900_1_1424 P L)

omit hL in
theorem ec47247_3900_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_507 P L) (ec47247_3900_1_477 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_788 ec47247_3900_1_518) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1370 P L (ec47247_3900_1_1278 P L)

omit hL in
theorem ec47247_3900_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_788 ec47247_3900_1_518) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1438 P L (ec47247_3900_1_1149 P L hL)

omit hL in
theorem ec47247_3900_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_889) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_889 Bool.false (nat_lit 19660799) (ec47247_3900_1_1447 P L hL)

omit hL in
theorem ec47247_3900_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_823 ec47247_3900_1_861) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1359 P L (ec47247_3900_1_1327 P L)

omit hL in
theorem ec47247_3900_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_965 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_892 ec47247_3900_1_965) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_892 ec47247_3900_1_965 Bool.false Bool.true (ec47247_3900_1_1450 P L hL)

omit hL in
theorem ec47247_3900_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_522 ec47247_3900_1_566) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1380 P L (ec47247_3900_1_1326 P)

omit hL in
theorem ec47247_3900_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 1179647998)) ec47247_3900_1_777) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_777 Bool.true (nat_lit 1179647998) (ec47247_3900_1_1469 P L)

omit hL in
theorem ec47247_3900_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_845 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_783 ec47247_3900_1_845) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_783 ec47247_3900_1_845 Bool.true Bool.false (ec47247_3900_1_1470 P L)

omit hL in
theorem ec47247_3900_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_773 ec47247_3900_1_539) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1399 P L (ec47247_3900_1_1305 P L)

omit hL in
theorem ec47247_3900_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_832 ec47247_3900_1_821) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1478 P L (ec47247_3900_1_425 P)

omit hL in
theorem ec47247_3900_1_1480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1037 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_885 ec47247_3900_1_1037) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_885 ec47247_3900_1_1037 Bool.true Bool.false (ec47247_3900_1_1477 P L)

omit hL in
theorem ec47247_3900_1_1484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_815 ec47247_3900_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1366 P L (ec47247_3900_1_1360 P L)

omit hL in
theorem ec47247_3900_1_1485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_971) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_971 Bool.false (nat_lit 1638399) (ec47247_3900_1_1479 P L)

omit hL in
theorem ec47247_3900_1_1494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_932 ec47247_3900_1_840) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1402 P L (ec47247_3900_1_1337 P L hL)

omit hL in
theorem ec47247_3900_1_1506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_975 ec47247_3900_1_851) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1500 P L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec47247_3900_1_432 P) (ec47247_3900_1_63 P) Bool.false (nat_lit 1) (nat_lit 5) (ec47247_3900_1_598 P) (@Eq.refl.{1} Bool Bool.true)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P) ec47247_3900_1_390 (ec47247_3900_1_63 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_110 (nat_lit 0) (ec47247_3900_1_759 P) (ec47247_3900_1_365 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_3900_1_570 P Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_356 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec47247_3900_1_167 (ec47247_3900_1_365 P) (ec47247_3900_1_657 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_322 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_1114 P) (ec47247_3900_1_37 P))) (ec47247_3900_1_953 P))))

omit hL in
theorem ec47247_3900_1_1511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 5207647833292799)) ec47247_3900_1_1026) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_1026 Bool.false (nat_lit 5207647833292799) (ec47247_3900_1_1506 P L)

omit hL in
theorem ec47247_3900_1_1532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_831 ec47247_3900_1_977) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1523 P L (ec47247_3900_1_1116 P)

omit hL in
theorem ec47247_3900_1_1539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_819 ec47247_3900_1_909) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1355 P L (ec47247_3900_1_1422 P L)

omit hL in
theorem ec47247_3900_1_1540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_1023) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_1023 Bool.false (nat_lit 1638399) (ec47247_3900_1_1532 P L)

omit hL in
theorem ec47247_3900_1_1542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1042 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_1001 ec47247_3900_1_1042) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_1001 ec47247_3900_1_1042 Bool.true Bool.false (ec47247_3900_1_1539 P L)

omit hL in
theorem ec47247_3900_1_1552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_814 ec47247_3900_1_982) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1371 P L (ec47247_3900_1_1451 P L)

omit hL in
theorem ec47247_3900_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_863 ec47247_3900_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1331 P L (ec47247_3900_1_1494 P L hL)

omit hL in
theorem ec47247_3900_1_1558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_837 ec47247_3900_1_725) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1557 P L (ec47247_3900_1_1113 P)

omit hL in
theorem ec47247_3900_1_1560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1562294349987839999)) ec47247_3900_1_948) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_948 Bool.false (nat_lit 1562294349987839999) (ec47247_3900_1_1558 P L)

omit hL in
theorem ec47247_3900_1_1563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1025 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_951 ec47247_3900_1_1025) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_951 ec47247_3900_1_1025 Bool.false Bool.false (ec47247_3900_1_1560 P L)

omit hL in
theorem ec47247_3900_1_1566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_738 ec47247_3900_1_818) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1564 P L (ec47247_3900_1_920 P L hL)

omit hL in
theorem ec47247_3900_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_946) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_946 Bool.false (nat_lit 1638399) (ec47247_3900_1_1566 P L hL)

omit hL in
theorem ec47247_3900_1_1580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_722 ec47247_3900_1_813) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1579 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_3900_1_322 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_37 P) (ec47247_3900_1_1114 P))

omit hL in
theorem ec47247_3900_1_1585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 5207647833292799)) ec47247_3900_1_936) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_936 Bool.false (nat_lit 5207647833292799) (ec47247_3900_1_1580 P L)

omit hL in
theorem ec47247_3900_1_1586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_966 ec47247_3900_1_801) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1581 P L (ec47247_3900_1_1149 P L hL)

omit hL in
theorem ec47247_3900_1_1588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_939 ec47247_3900_1_949) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_939 ec47247_3900_1_949 Bool.false Bool.false (ec47247_3900_1_1585 P L)

omit hL in
theorem ec47247_3900_1_1589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_1017) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_1017 Bool.false (nat_lit 1638399) (ec47247_3900_1_1586 P L hL)

omit hL in
theorem ec47247_3900_1_1591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1005 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1018 ec47247_3900_1_1005) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1018 ec47247_3900_1_1005 Bool.false Bool.true (ec47247_3900_1_1589 P L hL)

omit hL in
theorem ec47247_3900_1_1593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_776 ec47247_3900_1_741) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1592 P L (ec47247_3900_1_415 P)

omit hL in
theorem ec47247_3900_1_1595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_928) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_928 Bool.false (nat_lit 1638399) (ec47247_3900_1_1593 P L)

omit hL in
theorem ec47247_3900_1_1596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_945 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_935 ec47247_3900_1_945) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_935 ec47247_3900_1_945 Bool.false Bool.false (ec47247_3900_1_1595 P L)

omit hL in
theorem ec47247_3900_1_1605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_885 ec47247_3900_1_1037) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1480 P L (ec47247_3900_1_1484 P L)

omit hL in
theorem ec47247_3900_1_1607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1063 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_1052 ec47247_3900_1_1063) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_1052 ec47247_3900_1_1063 Bool.true Bool.false (ec47247_3900_1_1605 P L)

omit hL in
theorem ec47247_3900_1_1611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_721 ec47247_3900_1_774) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1610 P L (ec47247_3900_1_746 P)

omit hL in
theorem ec47247_3900_1_1612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_999 ec47247_3900_1_1022) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1407 P L (ec47247_3900_1_1552 P L)

omit hL in
theorem ec47247_3900_1_1614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_729 ec47247_3900_1_744) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1613 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_3900_1_384 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_3900_1_38 P) (ec47247_3900_1_392 P))

omit hL in
theorem ec47247_3900_1_1615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_917) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_917 Bool.false (nat_lit 1638399) (ec47247_3900_1_1611 P L)

omit hL in
theorem ec47247_3900_1_1616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_911) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_911 Bool.false (nat_lit 1638399) (ec47247_3900_1_1614 P L)

omit hL in
theorem ec47247_3900_1_1618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_736 ec47247_3900_1_730) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1617 P L (ec47247_3900_1_383 P).2

omit hL in
theorem ec47247_3900_1_1619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_903) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_903 Bool.false (nat_lit 1638399) (ec47247_3900_1_1618 P L)

omit hL in
theorem ec47247_3900_1_1620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_908 ec47247_3900_1_934) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_908 ec47247_3900_1_934 Bool.false Bool.false (ec47247_3900_1_1619 P L)

omit hL in
theorem ec47247_3900_1_1624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_733 ec47247_3900_1_719) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1623 P L (ec47247_3900_1_270 P)

omit hL in
theorem ec47247_3900_1_1626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_964 ec47247_3900_1_973) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1547 P L (ec47247_3900_1_1485 P L)

omit hL in
theorem ec47247_3900_1_1627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 5207647833292799)) ec47247_3900_1_896) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_896 Bool.false (nat_lit 5207647833292799) (ec47247_3900_1_1624 P L)

omit hL in
theorem ec47247_3900_1_1629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_853 ec47247_3900_1_913) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1628 P L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_3900_1_432 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P) (Nat.add ec47247_3900_1_146 ec47247_3900_1_309) (ec47247_3900_1_432 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_94 ec47247_3900_1_10) (nat_lit 0) (ec47247_3900_1_597 P ec47247_3900_1_10 (ec47247_3900_1_432 P) (ec47247_3900_1_189 P) (ec47247_3900_1_593 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3900_1_594 P)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_594 P) ec47247_3900_1_146 ec47247_3900_1_309 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_594 P) (ec47247_3900_1_63 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_111 (nat_lit 0) (ec47247_3900_1_591 P (nat_lit 1) (ec47247_3900_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_3900_1_897 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_3900_1_594 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P) ec47247_3900_1_390 (ec47247_3900_1_63 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_110 (nat_lit 0) (ec47247_3900_1_759 P) (ec47247_3900_1_365 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec47247_3900_1_570 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_356 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec47247_3900_1_167 (ec47247_3900_1_365 P) (ec47247_3900_1_657 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_322 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_231 P) (ec47247_3900_1_37 P))) (ec47247_3900_1_953 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_3900_1_594 P) (ec47247_3900_1_448 P) (ec47247_3900_1_63 P) ec47247_3900_1_202 ec47247_3900_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_594 P) (ec47247_3900_1_432 P) ec47247_3900_1_175 (nat_lit 5) (ec47247_3900_1_591 P ec47247_3900_1_10 (ec47247_3900_1_432 P) (ec47247_3900_1_189 P) (ec47247_3900_1_593 P))) (ec47247_3900_1_597 P (nat_lit 1) (ec47247_3900_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_3900_1_897 P)) (ec47247_3900_1_775 P)))))

omit hL in
theorem ec47247_3900_1_1630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 79462399799)) ec47247_3900_1_1009) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_1009 Bool.true (nat_lit 79462399799) (ec47247_3900_1_1629 P L)

omit hL in
theorem ec47247_3900_1_1631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1058 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1011 ec47247_3900_1_1058) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1011 ec47247_3900_1_1058 Bool.true Bool.true (ec47247_3900_1_1630 P L)

omit hL in
theorem ec47247_3900_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_804 ec47247_3900_1_924) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1638 P L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_3900_1_489 P L)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_489 P L) (ec47247_3900_1_1148 P L hL)))

omit hL in
theorem ec47247_3900_1_1640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_1001 ec47247_3900_1_1042) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1542 P L (ec47247_3900_1_1553 P L hL)

omit hL in
theorem ec47247_3900_1_1641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 24)) ec47247_3900_1_1003) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_1003 Bool.true (nat_lit 24) (ec47247_3900_1_1639 P L hL)

omit hL in
theorem ec47247_3900_1_1642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1075 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_1070 ec47247_3900_1_1075) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_1070 ec47247_3900_1_1075 Bool.true Bool.true (ec47247_3900_1_1640 P L hL)

omit hL in
theorem ec47247_3900_1_1643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_951 ec47247_3900_1_1025) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1563 P L (ec47247_3900_1_1540 P L)

omit hL in
theorem ec47247_3900_1_1644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1054 ec47247_3900_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1054 ec47247_3900_1_1035 Bool.false Bool.false (ec47247_3900_1_1643 P L)

omit hL in
theorem ec47247_3900_1_1645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_983 ec47247_3900_1_912) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1429 P L (ec47247_3900_1_1616 P L)

omit hL in
theorem ec47247_3900_1_1647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_916 ec47247_3900_1_737) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1646 P L (ec47247_3900_1_915 P)

omit hL in
theorem ec47247_3900_1_1648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_990) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_990 Bool.false (nat_lit 1638399) (ec47247_3900_1_1647 P L)

omit hL in
theorem ec47247_3900_1_1649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1027 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_991 ec47247_3900_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_991 ec47247_3900_1_1027 Bool.false Bool.false (ec47247_3900_1_1648 P L)

omit hL in
theorem ec47247_3900_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_939 ec47247_3900_1_949) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1588 P L (ec47247_3900_1_1567 P L hL)

omit hL in
theorem ec47247_3900_1_1653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_935 ec47247_3900_1_945) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1596 P L (ec47247_3900_1_1582 P L)

omit hL in
theorem ec47247_3900_1_1654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1030 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1032 ec47247_3900_1_1030) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1032 ec47247_3900_1_1030 Bool.false Bool.false (ec47247_3900_1_1653 P L)

omit hL in
theorem ec47247_3900_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_950 ec47247_3900_1_919) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1575 P L (ec47247_3900_1_1615 P L)

omit hL in
theorem ec47247_3900_1_1656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_1052 ec47247_3900_1_1063) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1607 P L (ec47247_3900_1_1612 P L)

omit hL in
theorem ec47247_3900_1_1658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) ec47247_3900_1_1119 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_1106 ec47247_3900_1_1119) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1092 P L ec47247_3900_1_1106 ec47247_3900_1_1119 Bool.true Bool.true (ec47247_3900_1_1656 P L)

omit hL in
theorem ec47247_3900_1_1660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_908 ec47247_3900_1_934) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1620 P L (ec47247_3900_1_1601 P L)

omit hL in
theorem ec47247_3900_1_1661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1021 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1020 ec47247_3900_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1020 ec47247_3900_1_1021 Bool.false Bool.false (ec47247_3900_1_1660 P L)

omit hL in
theorem ec47247_3900_1_1663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_991 ec47247_3900_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1649 P L (ec47247_3900_1_1511 P L)

omit hL in
theorem ec47247_3900_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_959 ec47247_3900_1_1038) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1551 P L (ec47247_3900_1_1645 P L)

omit hL in
theorem ec47247_3900_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_926 ec47247_3900_1_1047) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1604 P L (ec47247_3900_1_1626 P L)

omit hL in
theorem ec47247_3900_1_1666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1095 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1060 ec47247_3900_1_1095) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1060 ec47247_3900_1_1095 Bool.false Bool.true (ec47247_3900_1_1663 P L)

omit hL in
theorem ec47247_3900_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1018 ec47247_3900_1_1005) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1591 P L hL (ec47247_3900_1_1641 P L hL)

omit hL in
theorem ec47247_3900_1_1668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_890 ec47247_3900_1_901) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1635 P L (ec47247_3900_1_1627 P L)

omit hL in
theorem ec47247_3900_1_1669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1050 ec47247_3900_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1406 P L (ec47247_3900_1_1664 P L)

omit hL in
theorem ec47247_3900_1_1670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1054 ec47247_3900_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1644 P L (ec47247_3900_1_1652 P L hL)

omit hL in
theorem ec47247_3900_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1121 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1097 ec47247_3900_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1097 ec47247_3900_1_1121 Bool.false Bool.true (ec47247_3900_1_1670 P L hL)

omit hL in
theorem ec47247_3900_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1011 ec47247_3900_1_1058) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1631 P L (ec47247_3900_1_1667 P L hL)

omit hL in
theorem ec47247_3900_1_1673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1039 ec47247_3900_1_1065) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1651 P L (ec47247_3900_1_1665 P L)

omit hL in
theorem ec47247_3900_1_1674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1032 ec47247_3900_1_1030) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1654 P L (ec47247_3900_1_1655 P L)

omit hL in
theorem ec47247_3900_1_1675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1099 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1072 ec47247_3900_1_1099) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1072 ec47247_3900_1_1099 Bool.false Bool.false (ec47247_3900_1_1674 P L)

omit hL in
theorem ec47247_3900_1_1676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1020 ec47247_3900_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1661 P L (ec47247_3900_1_1657 P L)

omit hL in
theorem ec47247_3900_1_1677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1101 ec47247_3900_1_1105) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1662 P L (ec47247_3900_1_1669 P L)

omit hL in
theorem ec47247_3900_1_1678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1146 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1145 ec47247_3900_1_1146) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1145 ec47247_3900_1_1146 Bool.false Bool.true (ec47247_3900_1_1677 P L)

omit hL in
theorem ec47247_3900_1_1679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1060 ec47247_3900_1_1095) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1666 P L (ec47247_3900_1_1672 P L hL)

omit hL in
theorem ec47247_3900_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) ec47247_3900_1_10 (ec47247_3900_1_529 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1711 P L r ec47247_3900_1_10 (ec47247_3900_1_1684 P L) (ec47247_3900_1_529 P) (ec47247_3900_1_1746 P L r)

omit hL in
theorem ec47247_3900_1_1767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_879 ec47247_3900_1_883) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1736 P L r ec47247_3900_1_879 ec47247_3900_1_883 Bool.false Bool.false (ec47247_3900_1_1730 P L r ec47247_3900_1_872 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_1693 P r) (ec47247_3900_1_21 L)) (ec47247_3900_1_1695 P L r) ec47247_3900_1_765 ec47247_3900_1_498 (ec47247_3900_1_1731 P L r (ec47247_3900_1_1693 P r) (ec47247_3900_1_21 L) ec47247_3900_1_515 ec47247_3900_1_545 (ec47247_3900_1_1729 P L r ec47247_3900_1_177 (ec47247_3900_1_1693 P r) (ec47247_3900_1_1700 P L r) (ec47247_3900_1_1762 P L r)) (ec47247_3900_1_1729 P L r ec47247_3900_1_267 (ec47247_3900_1_21 L) (ec47247_3900_1_1703 P L r) (ec47247_3900_1_1758 P L r))) (ec47247_3900_1_1728 P L r ec47247_3900_1_104 (ec47247_3900_1_1695 P L r) (ec47247_3900_1_1680 P L) (ec47247_3900_1_1763 P L r)) ((ec47247_3900_1_1694 P L r).2.2.2.2.2.2.2.2.2.2.1 (ec47247_3900_1_1704 P L hL r)))) (ec47247_3900_1_1730 P L r ec47247_3900_1_878 Bool.false (nat_lit 6399) (ec47247_3900_1_1740 P L r (ec47247_3900_1_1685 P L) (ec47247_3900_1_477 P L) ec47247_3900_1_465 ec47247_3900_1_780 (ec47247_3900_1_1729 P L r ec47247_3900_1_22 (ec47247_3900_1_1685 P L) ec47247_3900_1_212 (ec47247_3900_1_1765 P L r)) (ec47247_3900_1_1737 P L r (ec47247_3900_1_21 L) (ec47247_3900_1_444 P) ec47247_3900_1_550 ec47247_3900_1_557 (ec47247_3900_1_1728 P L r ec47247_3900_1_267 (ec47247_3900_1_21 L) (ec47247_3900_1_1703 P L r) (ec47247_3900_1_1758 P L r)) (ec47247_3900_1_1728 P L r ec47247_3900_1_277 (ec47247_3900_1_444 P) (ec47247_3900_1_1706 P L r) (ec47247_3900_1_1757 P L r))) (ec47247_3900_1_1149 P L hL)))

omit hL in
theorem ec47247_3900_1_1771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_1000 ec47247_3900_1_1002) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1736 P L r ec47247_3900_1_1000 ec47247_3900_1_1002 Bool.false Bool.false (ec47247_3900_1_1736 P L r ec47247_3900_1_809 ec47247_3900_1_910 Bool.false Bool.false (ec47247_3900_1_1730 P L r ec47247_3900_1_799 Bool.false (nat_lit 6399) (ec47247_3900_1_1734 P L r ec47247_3900_1_190 (ec47247_3900_1_1693 P r) ec47247_3900_1_653 ec47247_3900_1_524 (ec47247_3900_1_1729 P L r ec47247_3900_1_374 ec47247_3900_1_190 (ec47247_3900_1_1720 P L r) (ec47247_3900_1_1750 P L r)) (ec47247_3900_1_1728 P L r ec47247_3900_1_177 (ec47247_3900_1_1693 P r) (ec47247_3900_1_1700 P L r) (ec47247_3900_1_1762 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec47247_3900_1_130 (ec47247_3900_1_1689 P r) (ec47247_3900_1_1697 P r) ec47247_3900_1_596))) (ec47247_3900_1_1730 P L r ec47247_3900_1_905 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r (ec47247_3900_1_237 P) (ec47247_3900_1_416 P) ec47247_3900_1_812 ec47247_3900_1_575 (ec47247_3900_1_1731 P L r (ec47247_3900_1_96 P) ec47247_3900_1_49 ec47247_3900_1_581 ec47247_3900_1_613 (ec47247_3900_1_1729 P L r ec47247_3900_1_307 (ec47247_3900_1_96 P) (ec47247_3900_1_1716 P L r) (ec47247_3900_1_1755 P L r)) (ec47247_3900_1_1729 P L r ec47247_3900_1_331 ec47247_3900_1_49 (ec47247_3900_1_1717 P L r) (ec47247_3900_1_1753 P L r))) (ec47247_3900_1_1728 P L r ec47247_3900_1_296 (ec47247_3900_1_416 P) (ec47247_3900_1_1715 P L r) (ec47247_3900_1_1756 P L r)) (ec47247_3900_1_1116 P)))) (ec47247_3900_1_1767 P L hL r)

omit hL in
theorem ec47247_3900_1_1774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_1056 ec47247_3900_1_1053) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1736 P L r ec47247_3900_1_1056 ec47247_3900_1_1053 Bool.false Bool.false (ec47247_3900_1_1736 P L r ec47247_3900_1_1016 ec47247_3900_1_989 Bool.false Bool.false (ec47247_3900_1_1736 P L r ec47247_3900_1_852 ec47247_3900_1_944 Bool.false Bool.false (ec47247_3900_1_1730 P L r ec47247_3900_1_848 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r ec47247_3900_1_45 ec47247_3900_1_373 ec47247_3900_1_664 ec47247_3900_1_640 (ec47247_3900_1_1729 P L r ec47247_3900_1_391 ec47247_3900_1_45 (ec47247_3900_1_1721 P L r) (ec47247_3900_1_1749 P L r)) (ec47247_3900_1_1728 P L r ec47247_3900_1_362 ec47247_3900_1_373 (ec47247_3900_1_1719 P L r) (ec47247_3900_1_1751 P L r)) ec47247_3900_1_574)) (ec47247_3900_1_1730 P L r ec47247_3900_1_940 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r ec47247_3900_1_200 ec47247_3900_1_45 ec47247_3900_1_850 ec47247_3900_1_665 (ec47247_3900_1_1731 P L r ec47247_3900_1_91 ec47247_3900_1_39 ec47247_3900_1_646 ec47247_3900_1_674 (ec47247_3900_1_1741 P L r (nat_lit 6) (ec47247_3900_1_1754 P L r)) (ec47247_3900_1_1729 P L r ec47247_3900_1_404 ec47247_3900_1_39 (ec47247_3900_1_1722 P L r) (ec47247_3900_1_1748 P L r))) (ec47247_3900_1_1728 P L r ec47247_3900_1_391 ec47247_3900_1_45 (ec47247_3900_1_1721 P L r) (ec47247_3900_1_1749 P L r)) ec47247_3900_1_232))) (ec47247_3900_1_1736 P L r ec47247_3900_1_881 ec47247_3900_1_827 Bool.false Bool.false (ec47247_3900_1_1730 P L r ec47247_3900_1_871 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r ec47247_3900_1_77 ec47247_3900_1_39 ec47247_3900_1_691 ec47247_3900_1_677 (ec47247_3900_1_1738 P L r ec47247_3900_1_40 ec47247_3900_1_684 (nat_lit 6) (ec47247_3900_1_1729 P L r ec47247_3900_1_418 ec47247_3900_1_40 (ec47247_3900_1_1723 P L r) (ec47247_3900_1_1726 P L r))) (ec47247_3900_1_1728 P L r ec47247_3900_1_404 ec47247_3900_1_39 (ec47247_3900_1_1722 P L r) (ec47247_3900_1_1748 P L r)) ec47247_3900_1_128)) (ec47247_3900_1_1730 P L r ec47247_3900_1_822 Bool.false (nat_lit 6399) (ec47247_3900_1_1734 P L r ec47247_3900_1_373 (ec47247_3900_1_96 P) ec47247_3900_1_645 ec47247_3900_1_579 (ec47247_3900_1_1729 P L r ec47247_3900_1_362 ec47247_3900_1_373 (ec47247_3900_1_1719 P L r) (ec47247_3900_1_1751 P L r)) (ec47247_3900_1_1728 P L r ec47247_3900_1_307 (ec47247_3900_1_96 P) (ec47247_3900_1_1716 P L r) (ec47247_3900_1_1755 P L r)) (ec47247_3900_1_1111 P))))) (ec47247_3900_1_1771 P L hL r)

omit hL in
theorem ec47247_3900_1_1775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_1071 ec47247_3900_1_1103) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1773 P L r (ec47247_3900_1_1774 P L hL r)

omit hL in
theorem ec47247_3900_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LT.lt.{0} Real Real.instLT (ec47247_3900_1_1682 P L) (ec47247_3900_1_1695 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) (Nat.add ec47247_3900_1_1071 ec47247_3900_1_1103) (ec47247_3900_1_1682 P L) (ec47247_3900_1_1695 P L r) (Nat.add ec47247_3900_1_466 ec47247_3900_1_549) (ec47247_3900_1_443 ec47247_3900_1_104) (ec47247_3900_1_1737 P L r (ec47247_3900_1_1685 P L) ec47247_3900_1_345 ec47247_3900_1_466 ec47247_3900_1_549 (ec47247_3900_1_1728 P L r ec47247_3900_1_22 (ec47247_3900_1_1685 P L) ec47247_3900_1_212 (ec47247_3900_1_1765 P L r)) (ec47247_3900_1_1742 P L r (nat_lit 1) (ec47247_3900_1_1760 P L r))) (ec47247_3900_1_1729 P L r ec47247_3900_1_104 (ec47247_3900_1_1695 P L r) (ec47247_3900_1_1680 P L) (ec47247_3900_1_1763 P L r)) (nat_lit 6399) (@Eq.refl.{1} Bool Bool.true) (ec47247_3900_1_1775 P L hL r)

omit hL in
theorem ec47247_3900_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_3900_1_1692 P L r) (ec47247_3900_1_1683 P L) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_3900_1_1692 P L r) (ec47247_3900_1_1683 P L)) (ec47247_3900_1_1695 P L r) (ec47247_3900_1_1682 P L) (ec47247_3900_1_50 (nat_lit 1) (ec47247_3900_1_1692 P L r) (ec47247_3900_1_1681 P L) (ec47247_3900_1_1704 P L hL r)) (ec47247_3900_1_1776 P L hL r)

omit hL in
theorem ec47247_3900_1_1778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LT.lt.{0} Real Real.instLT (ec47247_3900_1_1683 P L) (ec47247_3900_1_1692 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_3900_1_1692 P L r) (ec47247_3900_1_1683 P L) (ec47247_3900_1_1777 P L hL r)

omit hL in
theorem ec47247_3900_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) (Nat.add ec47247_3900_1_326 ec47247_3900_1_289) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1712 P L r (ec47247_3900_1_1683 P L) (ec47247_3900_1_1692 P L r) ec47247_3900_1_326 ec47247_3900_1_289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_1710 P L r) (ec47247_3900_1_1681 P L) ec47247_3900_1_312 (nat_lit 2) (ec47247_3900_1_1709 P L r ec47247_3900_1_118 (ec47247_3900_1_1681 P L) (ec47247_3900_1_1699 P L r) (ec47247_3900_1_1743 P L r))) (ec47247_3900_1_1707 P L r ec47247_3900_1_58 (ec47247_3900_1_1692 P L r) (ec47247_3900_1_1686 P L) (ec47247_3900_1_1745 P L r)) (ec47247_3900_1_1778 P L hL r)

omit hL in
theorem ec47247_3900_1_1780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) (Nat.add ec47247_3900_1_439 ec47247_3900_1_471) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1713 P L r ec47247_3900_1_439 ec47247_3900_1_471 Bool.false Bool.true (ec47247_3900_1_1714 P L r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_1681 P L)) (ec47247_3900_1_1684 P L) ec47247_3900_1_306 ec47247_3900_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_3900_1_1710 P L r) (ec47247_3900_1_1681 P L) ec47247_3900_1_306 (ec47247_3900_1_1744 P L r)) (ec47247_3900_1_1707 P L r ec47247_3900_1_10 (ec47247_3900_1_1684 P L) (ec47247_3900_1_529 P) (ec47247_3900_1_1746 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec47247_3900_1_480 P L))) (ec47247_3900_1_1779 P L hL r)

omit hL in
theorem ec47247_3900_1_1783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1708 P L r

omit hL in
theorem ec47247_3900_1_1785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_206 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1709 P L r

omit hL in
theorem ec47247_3900_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) ec47247_3900_1_10 (ec47247_3900_1_529 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1747 P L r

omit hL in
theorem ec47247_3900_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_206 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1707 P L r

omit hL in
theorem ec47247_3900_1_1790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1713 P L r

omit hL in
theorem ec47247_3900_1_1791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), Not (ec47247_3900_1_14 (ec47247_3900_1_481 P) (ec47247_3900_1_1696 P L r)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (h : Not (ec47247_3900_1_14 (ec47247_3900_1_481 P) (ec47247_3900_1_1696 P L r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) (Nat.add ec47247_3900_1_1106 ec47247_3900_1_1119) (ec47247_3900_1_1658 P L (ec47247_3900_1_1642 P L hL (ec47247_3900_1_1396 P L (ec47247_3900_1_1454 P L hL (ec47247_3900_1_1476 P L (ec47247_3900_1_1086 P L ec47247_3900_1_839 Bool.false (nat_lit 19660799) (ec47247_3900_1_1324 P L (ec47247_3900_1_50 (nat_lit 0) (ec47247_3900_1_1782 P L) (ec47247_3900_1_481 P) (ec47247_3900_1_1148 P L hL) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) (Nat.add ec47247_3900_1_747 ec47247_3900_1_713) (ec47247_3900_1_1782 P L) (ec47247_3900_1_481 P) ec47247_3900_1_306 (ec47247_3900_1_235 (nat_lit 1)) (ec47247_3900_1_1744 P L r) (ec47247_3900_1_1785 P L r (nat_lit 1) (ec47247_3900_1_481 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_3900_1_1787 P L r)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec47247_3900_1_1790 P L r ec47247_3900_1_747 ec47247_3900_1_713 Bool.true Bool.true (ec47247_3900_1_1790 P L r ec47247_3900_1_442 ec47247_3900_1_588 Bool.true Bool.false (ec47247_3900_1_1712 P L r (ec47247_3900_1_1789 P L r) (ec47247_3900_1_481 P) ec47247_3900_1_328 ec47247_3900_1_245 (ec47247_3900_1_1785 P L r ec47247_3900_1_168 (ec47247_3900_1_1789 P L r) (ec47247_3900_1_1784 P L r) (ec47247_3900_1_1783 P L r)) (ec47247_3900_1_1788 P L r (nat_lit 1) (ec47247_3900_1_481 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_3900_1_1787 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec47247_3900_1_481 P) (ec47247_3900_1_1789 P L r) h)) (ec47247_3900_1_1714 P L r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_1781 P L) (ec47247_3900_1_1786 P L r)) (ec47247_3900_1_1789 P L r) ec47247_3900_1_421 ec47247_3900_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_3900_1_1710 P L r) (ec47247_3900_1_1781 P L) (ec47247_3900_1_1786 P L r) ec47247_3900_1_275 ec47247_3900_1_288 (ec47247_3900_1_1785 P L r ec47247_3900_1_10 (ec47247_3900_1_1781 P L) (ec47247_3900_1_529 P) (ec47247_3900_1_1746 P L r)) (ec47247_3900_1_1785 P L r ec47247_3900_1_58 (ec47247_3900_1_1786 P L r) (ec47247_3900_1_1686 P L) (ec47247_3900_1_1745 P L r))) (ec47247_3900_1_1788 P L r ec47247_3900_1_168 (ec47247_3900_1_1789 P L r) (ec47247_3900_1_1784 P L r) (ec47247_3900_1_1783 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec47247_3900_1_1781 P L) (ec47247_3900_1_1786 P L r)))) (ec47247_3900_1_1780 P L hL r))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_3900_1_1792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), ec47247_3900_1_14 (ec47247_3900_1_481 P) (ec47247_3900_1_1696 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Classical.byContradiction (ec47247_3900_1_14 (ec47247_3900_1_481 P) (ec47247_3900_1_1696 P L r)) (ec47247_3900_1_1791 P L hL r)

omit hL in
theorem ec47247_3900_1_1793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), ec47247_3900_1_14 (ec47247_3900_1_334 P) (ec47247_3900_1_1698 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Iff.mpr (ec47247_3900_1_14 (ec47247_3900_1_334 P) (ec47247_3900_1_1698 P L r)) (ec47247_3900_1_14 (ec47247_3900_1_324 P) (ec47247_3900_1_1696 P L r)) (@Real.exp_le_exp (ec47247_3900_1_324 P) (ec47247_3900_1_1696 P L r)) (ec47247_3900_1_1792 P L hL r)

omit hL in
theorem ec47247_3900_1_1794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.LinearAlgebra.Unitriangular.toMatrix.{0} (ec47247_3900_1_269 P) Int Int.instCommRing z (ec47247_3900_1_1690 P r) (ec47247_3900_1_1691 P r)))) (ec47247_3900_1_1698 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hz : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @LE.le.trans.{0} Real Real.instPreorder (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.LinearAlgebra.Unitriangular.toMatrix.{0} (ec47247_3900_1_269 P) Int Int.instCommRing z (ec47247_3900_1_1690 P r) (ec47247_3900_1_1691 P r)))) (ec47247_3900_1_334 P) (ec47247_3900_1_1698 P L r) (hz (ec47247_3900_1_1690 P r) (ec47247_3900_1_1691 P r)) (ec47247_3900_1_1793 P L hL r)

omit hL in
theorem ec47247_3900_1_1795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → @OAI.NumberTheory.ABC.Transport.BoxAux.Bound (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@HSub.hSub.{0, 0, 0} (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@instHSub.{0} (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@Matrix.sub.{0, 0, 0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) Real Real.instSub)) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid.{0, 0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) Real (Fin.fintype (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (instDecidableEqFin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@MulOneClass.toMulOne.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real (@instMulZeroOneClassOfSemiring.{0} Real Real.semiring))) Real.instAddCommMonoid)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid.{0, 0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) Real (Fin.fintype (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (instDecidableEqFin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@MulOneClass.toMulOne.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real (@instMulZeroOneClassOfSemiring.{0} Real Real.semiring))) Real.instAddCommMonoid)) (@OAI.NumberTheory.ABC.Transport.BoxAux.dil (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) z) (@OfNat.ofNat.{0} (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (nat_lit 1) (@One.toOfNat1.{0} (OAI.NumberTheory.ABC.Transport.BoxAux.RM (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@Matrix.one.{0, 0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) Real (instDecidableEqFin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) Real.instZero Real.instOne)))) (ec47247_3900_1_508 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hz : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z) ↦ @OAI.NumberTheory.ABC.Transport.BoxAux.bound_dil_sub (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_3900_1_508 P L) z L (ec47247_3900_1_1794 P L hL z hz)

omit hL in
theorem ec47247_3900_1_1796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (fun (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L x) z) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (Real.exp (@Neg.neg.{0} Real Real.instNeg (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec47247_3900_1_480 P L) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hz : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z) ↦ @OAI.NumberTheory.ABC.Transport.Box.match_right (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L (ec47247_3900_1_480 P L) L (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scales P L hL) z (ec47247_3900_1_1795 P L hL z hz)

omit hL in
theorem ec47247_3900_1_1797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_3900_1_42 P L) (ec47247_3900_1_47 P L) (fun (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @ec47247_3900_1_93 P (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_3900_1_349 P) (ec47247_3900_1_47 P L x) z) (ec47247_3900_1_702 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hz : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z) ↦ @OAI.NumberTheory.ABC.Transport.Match.symm (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_3900_1_42 P L) (fun (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @ec47247_3900_1_93 P (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_3900_1_349 P) (ec47247_3900_1_47 P L x) z) (ec47247_3900_1_47 P L) (ec47247_3900_1_702 P L) (ec47247_3900_1_1796 P L hL z hz)

omit hL in
theorem ec47247_3900_1_1798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → @LE.le.{0} Real Real.instLE (ec47247_3900_1_702 P L) (ec47247_3900_1_561 P) → @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_3900_1_42 P L) (ec47247_3900_1_47 P L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @ec47247_3900_1_93 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_3900_1_349 P) (ec47247_3900_1_47 P L i) z) (ec47247_3900_1_561 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hz : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.match_mono (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (ec47247_3900_1_42 P L) (ec47247_3900_1_702 P L) (ec47247_3900_1_561 P) (ec47247_3900_1_47 P L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @ec47247_3900_1_93 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_3900_1_349 P) (ec47247_3900_1_47 P L i) z) (ec47247_3900_1_1797 P L hL z hz)

omit hL in
theorem ec47247_3900_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1072 ec47247_3900_1_1099) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1675 P L (ec47247_3900_1_1673 P L)

omit hL in
theorem ec47247_3900_1_1800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1097 ec47247_3900_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1671 P L hL (ec47247_3900_1_1679 P L hL)

omit hL in
theorem ec47247_3900_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1145 ec47247_3900_1_1146) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3900_1_1678 P L (ec47247_3900_1_1800 P L hL)

omit hL in
theorem ec47247_3900_1_1804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → Not (ec47247_3900_1_14 (ec47247_3900_1_702 P L) (ec47247_3900_1_561 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (h : Not (ec47247_3900_1_14 (ec47247_3900_1_702 P L) (ec47247_3900_1_561 P))) ↦ ec47247_3900_1_1159 P L (ec47247_3900_1_1162 P L (ec47247_3900_1_1802 P L ec47247_3900_1_1109 ec47247_3900_1_1125 Bool.true Bool.false (ec47247_3900_1_1802 P L ec47247_3900_1_1055 ec47247_3900_1_1068 Bool.true Bool.false (ec47247_3900_1_1802 P L ec47247_3900_1_992 ec47247_3900_1_1013 Bool.true Bool.true (ec47247_3900_1_1802 P L ec47247_3900_1_933 ec47247_3900_1_717 Bool.true Bool.true (ec47247_3900_1_1135 P L ec47247_3900_1_931 Bool.true (nat_lit 49) (ec47247_3900_1_1594 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec47247_3900_1_561 P) (ec47247_3900_1_1803 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec47247_3900_1_1803 P L) (ec47247_3900_1_561 P) h) ((ec47247_3900_1_513 P).1 (ec47247_3900_1_427 P).1)))) (ec47247_3900_1_1546 P L)) (ec47247_3900_1_1668 P L)) (ec47247_3900_1_1676 P L)) (ec47247_3900_1_1799 P L)) (ec47247_3900_1_1801 P L hL)) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_3900_1_1805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ec47247_3900_1_14 (ec47247_3900_1_702 P L) (ec47247_3900_1_561 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ @Classical.byContradiction (ec47247_3900_1_14 (ec47247_3900_1_702 P L) (ec47247_3900_1_561 P)) (ec47247_3900_1_1804 P L hL)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma stable {z : Mask P} (hz : _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat Real (nat_lit 360) (@instOfNatAtLeastTwo Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z) :
    Match Box.val (fun i : Box P.s L => i.val * z) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) := by
  exact (ec47247_3900_1_1798 P L hL z hz (ec47247_3900_1_1805 P L hL))

omit hL in
theorem ec47247_4351_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_89 ec47247_4351_1_93) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_346 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hL in
theorem ec47247_4351_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 78335999)) ec47247_4351_1_142) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_142 Bool.true (nat_lit 78335999) (ec47247_4351_1_347 P)

omit hL in
theorem ec47247_4351_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_144 ec47247_4351_1_152) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_144 ec47247_4351_1_152 Bool.true Bool.false (ec47247_4351_1_348 P)

omit hL in
theorem ec47247_4351_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_144 ec47247_4351_1_152) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_349 P (ec47247_4351_1_331 P)

omit hL in
theorem ec47247_4351_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_184 ec47247_4351_1_181) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_354 P (ec47247_4351_1_365 P)

omit hL in
theorem ec47247_4351_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_196 ec47247_4351_1_202) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_196 ec47247_4351_1_202 Bool.true Bool.false (ec47247_4351_1_370 P)

omit hL in
theorem ec47247_4351_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_196 ec47247_4351_1_202) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_371 P (ec47247_4351_1_369 P)

omit hL in
theorem ec47247_4351_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_223 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_221 ec47247_4351_1_223) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_221 ec47247_4351_1_223 Bool.true Bool.true (ec47247_4351_1_374 P)

omit hL in
theorem ec47247_4351_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec47247_4351_1_82 P) (ec47247_4351_1_78 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec47247_4351_1_82 P) (ec47247_4351_1_78 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) (Nat.add ec47247_4351_1_221 ec47247_4351_1_223) (ec47247_4351_1_375 P (ec47247_4351_1_373 P (ec47247_4351_1_363 P (ec47247_4351_1_290 P (ec47247_4351_1_211 P ec47247_4351_1_162 ec47247_4351_1_179 Bool.true Bool.false (ec47247_4351_1_304 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec47247_4351_1_78 P) (ec47247_4351_1_82 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec47247_4351_1_82 P) (ec47247_4351_1_78 P) h) (ec47247_4351_1_164 P))) (ec47247_4351_1_334 P)))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma initial_match {x : Mask P} (hx : _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 380) x) :
    Match (fun b : (Prod (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) A)) => b.1.val) (fun b => b.1.val * x) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) :=
  match_batch fun _ => stable hL (hx.mono (by 
                                                first
                                                | exact
                                                    (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec47247_4351_1_82 P) (ec47247_4351_1_78 P)) (ec47247_4351_1_376 P)))
                                                | exact
                                                    (NESTED_SKIPPED)))

omit hL in
theorem ec47247_4868_1_28 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ {z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P}, @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L i) z) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.stable P L hL

omit hL in
@[reducible] noncomputable def ec47247_4868_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4868_1_40

omit hL in
@[reducible] noncomputable def ec47247_4868_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4868_1_40

omit hL in
@[reducible] noncomputable def ec47247_4868_1_50 :
    Nat :=
  ec47247_4868_1_43 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_52 :
    Nat :=
  ec47247_4868_1_46 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_55 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_4868_1_52

omit hL in
@[reducible] noncomputable def ec47247_4868_1_57 :
    Nat :=
  ec47247_4868_1_46 ec47247_4868_1_5

omit hL in
@[reducible] noncomputable def ec47247_4868_1_58 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec47247_4868_1_50

omit hL in
@[reducible] noncomputable def ec47247_4868_1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec47247_4868_1_55

omit hL in
@[reducible] noncomputable def ec47247_4868_1_73 :
    Nat :=
  Nat.add ec47247_4868_1_58 ec47247_4868_1_57

omit hL in
theorem ec47247_4868_1_138 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124 ec47247_4868_1_40 ec47247_4868_1_124 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124

omit hL in
theorem ec47247_4868_1_139 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4868_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124

omit hL in
@[reducible] noncomputable def ec47247_4868_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4868_1_137

omit hL in
@[reducible] noncomputable def ec47247_4868_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4868_1_137

omit hL in
theorem ec47247_4868_1_145 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4868_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124

omit hL in
@[reducible] noncomputable def ec47247_4868_1_146 :
    Nat :=
  ec47247_4868_1_144 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_147 :
    Nat :=
  ec47247_4868_1_140 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_149 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_4868_1_146

omit hL in
@[reducible] noncomputable def ec47247_4868_1_150 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_4868_1_147

omit hL in
@[reducible] noncomputable def ec47247_4868_1_151 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_7

omit hL in
@[reducible] noncomputable def ec47247_4868_1_152 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_7

omit hL in
@[reducible] noncomputable def ec47247_4868_1_154 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_4868_1_147

omit hL in
@[reducible] noncomputable def ec47247_4868_1_155 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_4868_1_152

omit hL in
@[reducible] noncomputable def ec47247_4868_1_156 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_4868_1_151

omit hL in
@[reducible] noncomputable def ec47247_4868_1_157 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_33

omit hL in
@[reducible] noncomputable def ec47247_4868_1_158 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_33

omit hL in
@[reducible] noncomputable def ec47247_4868_1_159 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 170078398252352511)) ec47247_4868_1_154

omit hL in
@[reducible] noncomputable def ec47247_4868_1_160 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_49

omit hL in
@[reducible] noncomputable def ec47247_4868_1_161 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_49

omit hL in
@[reducible] noncomputable def ec47247_4868_1_162 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_59

omit hL in
@[reducible] noncomputable def ec47247_4868_1_163 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_59

omit hL in
@[reducible] noncomputable def ec47247_4868_1_164 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_64

omit hL in
@[reducible] noncomputable def ec47247_4868_1_165 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_64

omit hL in
@[reducible] noncomputable def ec47247_4868_1_166 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_4868_1_163

omit hL in
@[reducible] noncomputable def ec47247_4868_1_167 :
    Nat :=
  Nat.mul (nat_lit 3) ec47247_4868_1_165

omit hL in
@[reducible] noncomputable def ec47247_4868_1_168 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_68

omit hL in
@[reducible] noncomputable def ec47247_4868_1_169 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_4868_1_164

omit hL in
@[reducible] noncomputable def ec47247_4868_1_170 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_68

omit hL in
@[reducible] noncomputable def ec47247_4868_1_171 :
    Nat :=
  Nat.mul (nat_lit 360) ec47247_4868_1_165

omit hL in
@[reducible] noncomputable def ec47247_4868_1_172 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_70

omit hL in
@[reducible] noncomputable def ec47247_4868_1_173 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_70

omit hL in
@[reducible] noncomputable def ec47247_4868_1_174 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_4868_1_173

omit hL in
@[reducible] noncomputable def ec47247_4868_1_175 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_71

omit hL in
@[reducible] noncomputable def ec47247_4868_1_176 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_71

omit hL in
@[reducible] noncomputable def ec47247_4868_1_177 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_4868_1_172

omit hL in
@[reducible] noncomputable def ec47247_4868_1_178 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_4868_1_176

omit hL in
@[reducible] noncomputable def ec47247_4868_1_179 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_77

omit hL in
@[reducible] noncomputable def ec47247_4868_1_180 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_77

omit hL in
@[reducible] noncomputable def ec47247_4868_1_181 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_83

omit hL in
@[reducible] noncomputable def ec47247_4868_1_182 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_4868_1_180

omit hL in
@[reducible] noncomputable def ec47247_4868_1_183 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_83

omit hL in
@[reducible] noncomputable def ec47247_4868_1_184 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_88

omit hL in
@[reducible] noncomputable def ec47247_4868_1_185 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_88

omit hL in
@[reducible] noncomputable def ec47247_4868_1_186 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_91

omit hL in
@[reducible] noncomputable def ec47247_4868_1_187 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_91

omit hL in
@[reducible] noncomputable def ec47247_4868_1_188 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_92

omit hL in
@[reducible] noncomputable def ec47247_4868_1_189 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_92

omit hL in
@[reducible] noncomputable def ec47247_4868_1_190 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_100

omit hL in
@[reducible] noncomputable def ec47247_4868_1_192 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_100

omit hL in
@[reducible] noncomputable def ec47247_4868_1_194 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_103

omit hL in
@[reducible] noncomputable def ec47247_4868_1_195 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_103

omit hL in
@[reducible] noncomputable def ec47247_4868_1_199 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_110

omit hL in
@[reducible] noncomputable def ec47247_4868_1_200 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_110

omit hL in
@[reducible] noncomputable def ec47247_4868_1_201 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_113

omit hL in
@[reducible] noncomputable def ec47247_4868_1_203 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_113

omit hL in
@[reducible] noncomputable def ec47247_4868_1_204 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_4868_1_203

omit hL in
@[reducible] noncomputable def ec47247_4868_1_205 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_115

omit hL in
@[reducible] noncomputable def ec47247_4868_1_207 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_115

omit hL in
@[reducible] noncomputable def ec47247_4868_1_208 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_122

omit hL in
@[reducible] noncomputable def ec47247_4868_1_209 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_122

omit hL in
@[reducible] noncomputable def ec47247_4868_1_210 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_123

omit hL in
@[reducible] noncomputable def ec47247_4868_1_211 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_123

omit hL in
@[reducible] noncomputable def ec47247_4868_1_212 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_133

omit hL in
@[reducible] noncomputable def ec47247_4868_1_213 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_133

omit hL in
@[reducible] noncomputable def ec47247_4868_1_216 :
    Nat :=
  ec47247_4868_1_140 ec47247_4868_1_135

omit hL in
@[reducible] noncomputable def ec47247_4868_1_217 :
    Nat :=
  ec47247_4868_1_144 ec47247_4868_1_135

omit hL in
@[reducible] noncomputable def ec47247_4868_1_218 :
    Nat :=
  Nat.add ec47247_4868_1_149 ec47247_4868_1_155

omit hL in
@[reducible] noncomputable def ec47247_4868_1_219 :
    Nat :=
  Nat.add ec47247_4868_1_161 ec47247_4868_1_150

omit hL in
@[reducible] noncomputable def ec47247_4868_1_221 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2474505130521599)) ec47247_4868_1_218

omit hL in
@[reducible] noncomputable def ec47247_4868_1_222 :
    Nat :=
  Nat.add ec47247_4868_1_151 ec47247_4868_1_162

omit hL in
@[reducible] noncomputable def ec47247_4868_1_223 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74526272166297599)) ec47247_4868_1_222

omit hL in
@[reducible] noncomputable def ec47247_4868_1_224 :
    Nat :=
  Nat.add ec47247_4868_1_160 ec47247_4868_1_165

omit hL in
@[reducible] noncomputable def ec47247_4868_1_225 :
    Nat :=
  ec47247_4868_1_3 ec47247_4868_1_224

omit hL in
@[reducible] noncomputable def ec47247_4868_1_226 :
    Nat :=
  Nat.add ec47247_4868_1_156 ec47247_4868_1_177

omit hL in
@[reducible] noncomputable def ec47247_4868_1_227 :
    Nat :=
  Nat.add ec47247_4868_1_166 ec47247_4868_1_168

omit hL in
@[reducible] noncomputable def ec47247_4868_1_228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 291118250649599)) ec47247_4868_1_226

omit hL in
@[reducible] noncomputable def ec47247_4868_1_230 :
    Nat :=
  Nat.add ec47247_4868_1_174 ec47247_4868_1_170

omit hL in
@[reducible] noncomputable def ec47247_4868_1_231 :
    Nat :=
  ec47247_4868_1_6 ec47247_4868_1_230

omit hL in
@[reducible] noncomputable def ec47247_4868_1_232 :
    Nat :=
  Nat.add ec47247_4868_1_169 ec47247_4868_1_184

omit hL in
@[reducible] noncomputable def ec47247_4868_1_233 :
    Nat :=
  Nat.add ec47247_4868_1_199 ec47247_4868_1_150

omit hL in
@[reducible] noncomputable def ec47247_4868_1_235 :
    Nat :=
  Nat.add ec47247_4868_1_182 ec47247_4868_1_175

omit hL in
theorem ec47247_4868_1_236 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124 ec47247_4868_1_5 ec47247_4868_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124 ec47247_4868_1_5 ec47247_4868_1_90 ec47247_4868_1_63 ec47247_4868_1_138

omit hL in
@[reducible] noncomputable def ec47247_4868_1_238 :
    Nat :=
  ec47247_4868_1_4 ec47247_4868_1_232

omit hL in
@[reducible] noncomputable def ec47247_4868_1_239 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41403484536831)) ec47247_4868_1_235

omit hL in
@[reducible] noncomputable def ec47247_4868_1_240 :
    Nat :=
  Nat.add ec47247_4868_1_190 ec47247_4868_1_167

omit hL in
@[reducible] noncomputable def ec47247_4868_1_241 :
    Nat :=
  Nat.add ec47247_4868_1_185 ec47247_4868_1_181

omit hL in
@[reducible] noncomputable def ec47247_4868_1_242 :
    Nat :=
  ec47247_4868_1_4 ec47247_4868_1_241

omit hL in
@[reducible] noncomputable def ec47247_4868_1_243 :
    Nat :=
  Nat.add ec47247_4868_1_158 ec47247_4868_1_213

omit hL in
@[reducible] noncomputable def ec47247_4868_1_245 :
    Nat :=
  ec47247_4868_1_6 ec47247_4868_1_243

omit hL in
@[reducible] noncomputable def ec47247_4868_1_246 :
    Nat :=
  Nat.add ec47247_4868_1_187 ec47247_4868_1_188

omit hL in
@[reducible] noncomputable def ec47247_4868_1_247 :
    Nat :=
  Nat.add ec47247_4868_1_171 ec47247_4868_1_210

omit hL in
@[reducible] noncomputable def ec47247_4868_1_248 :
    Nat :=
  Nat.add ec47247_4868_1_194 ec47247_4868_1_186

omit hL in
@[reducible] noncomputable def ec47247_4868_1_249 :
    Nat :=
  Nat.add ec47247_4868_1_189 ec47247_4868_1_192

omit hL in
@[reducible] noncomputable def ec47247_4868_1_250 :
    Nat :=
  ec47247_4868_1_4 ec47247_4868_1_247

omit hL in
@[reducible] noncomputable def ec47247_4868_1_251 :
    Nat :=
  Nat.add ec47247_4868_1_183 ec47247_4868_1_208

omit hL in
@[reducible] noncomputable def ec47247_4868_1_252 :
    Nat :=
  ec47247_4868_1_4 ec47247_4868_1_251

omit hL in
@[reducible] noncomputable def ec47247_4868_1_253 :
    Nat :=
  Nat.add ec47247_4868_1_200 ec47247_4868_1_195

omit hL in
@[reducible] noncomputable def ec47247_4868_1_254 :
    Nat :=
  Nat.add ec47247_4868_1_217 ec47247_4868_1_179

omit hL in
@[reducible] noncomputable def ec47247_4868_1_255 :
    Nat :=
  Nat.add ec47247_4868_1_159 ec47247_4868_1_221

omit hL in
@[reducible] noncomputable def ec47247_4868_1_256 :
    Nat :=
  ec47247_4868_1_6 ec47247_4868_1_254

omit hL in
@[reducible] noncomputable def ec47247_4868_1_257 :
    Nat :=
  Nat.add ec47247_4868_1_205 ec47247_4868_1_209

omit hL in
@[reducible] noncomputable def ec47247_4868_1_258 :
    Nat :=
  Nat.add ec47247_4868_1_211 ec47247_4868_1_207

omit hL in
@[reducible] noncomputable def ec47247_4868_1_259 :
    Nat :=
  Nat.add ec47247_4868_1_227 ec47247_4868_1_157

omit hL in
@[reducible] noncomputable def ec47247_4868_1_260 :
    Nat :=
  Nat.add ec47247_4868_1_178 ec47247_4868_1_219

omit hL in
@[reducible] noncomputable def ec47247_4868_1_261 :
    Nat :=
  ec47247_4868_1_3 ec47247_4868_1_260

omit hL in
@[reducible] noncomputable def ec47247_4868_1_262 :
    Nat :=
  ec47247_4868_1_6 ec47247_4868_1_259

omit hL in
@[reducible] noncomputable def ec47247_4868_1_263 :
    Nat :=
  ec47247_4868_1_4 ec47247_4868_1_258

omit hL in
@[reducible] noncomputable def ec47247_4868_1_264 :
    Nat :=
  Nat.add ec47247_4868_1_212 ec47247_4868_1_216

omit hL in
@[reducible] noncomputable def ec47247_4868_1_265 :
    Nat :=
  ec47247_4868_1_6 ec47247_4868_1_264

omit hL in
@[reducible] noncomputable def ec47247_4868_1_268 :
    Nat :=
  Nat.add ec47247_4868_1_204 ec47247_4868_1_233

omit hL in
@[reducible] noncomputable def ec47247_4868_1_273 :
    Nat :=
  Nat.add ec47247_4868_1_257 ec47247_4868_1_201

omit hL in
@[reducible] noncomputable def ec47247_4868_1_274 :
    Nat :=
  ec47247_4868_1_4 ec47247_4868_1_273

omit hL in
@[reducible] noncomputable def ec47247_4868_1_276 :
    Nat :=
  Nat.add ec47247_4868_1_239 ec47247_4868_1_242

omit hL in
@[reducible] noncomputable def ec47247_4868_1_277 :
    Nat :=
  Nat.add ec47247_4868_1_262 ec47247_4868_1_223

omit hL in
@[reducible] noncomputable def ec47247_4868_1_278 :
    Nat :=
  Nat.add ec47247_4868_1_253 ec47247_4868_1_238

omit hL in
@[reducible] noncomputable def ec47247_4868_1_279 :
    Nat :=
  Nat.add ec47247_4868_1_228 ec47247_4868_1_265

omit hL in
@[reducible] noncomputable def ec47247_4868_1_280 :
    Nat :=
  Nat.add ec47247_4868_1_246 ec47247_4868_1_255

omit hL in
@[reducible] noncomputable def ec47247_4868_1_284 :
    Nat :=
  Nat.add ec47247_4868_1_248 ec47247_4868_1_261

omit hL in
@[reducible] noncomputable def ec47247_4868_1_285 :
    Nat :=
  Nat.add ec47247_4868_1_263 ec47247_4868_1_250

omit hL in
@[reducible] noncomputable def ec47247_4868_1_286 :
    Nat :=
  Nat.add ec47247_4868_1_225 ec47247_4868_1_276

omit hL in
@[reducible] noncomputable def ec47247_4868_1_287 :
    Nat :=
  Nat.add ec47247_4868_1_245 ec47247_4868_1_277

omit hL in
@[reducible] noncomputable def ec47247_4868_1_288 :
    Nat :=
  Nat.add ec47247_4868_1_231 ec47247_4868_1_279

omit hL in
@[reducible] noncomputable def ec47247_4868_1_289 :
    Nat :=
  Nat.add ec47247_4868_1_249 ec47247_4868_1_278

omit hL in
@[reducible] noncomputable def ec47247_4868_1_290 :
    Nat :=
  Nat.add ec47247_4868_1_240 ec47247_4868_1_285

omit hL in
@[reducible] noncomputable def ec47247_4868_1_291 :
    Nat :=
  Nat.add ec47247_4868_1_274 ec47247_4868_1_268

omit hL in
@[reducible] noncomputable def ec47247_4868_1_292 :
    Nat :=
  Nat.add ec47247_4868_1_252 ec47247_4868_1_284

omit hL in
@[reducible] noncomputable def ec47247_4868_1_293 :
    Nat :=
  Nat.add ec47247_4868_1_256 ec47247_4868_1_291

omit hL in
@[reducible] noncomputable def ec47247_4868_1_294 :
    Nat :=
  Nat.add ec47247_4868_1_280 ec47247_4868_1_286

omit hL in
@[reducible] noncomputable def ec47247_4868_1_295 :
    Nat :=
  Nat.add ec47247_4868_1_287 ec47247_4868_1_288

omit hL in
@[reducible] noncomputable def ec47247_4868_1_296 :
    Nat :=
  Nat.add ec47247_4868_1_289 ec47247_4868_1_290

omit hL in
@[reducible] noncomputable def ec47247_4868_1_297 :
    Nat :=
  Nat.add ec47247_4868_1_292 ec47247_4868_1_293

omit hL in
theorem ec47247_4868_1_298 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4868_1_90 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec47247_4868_1_40 ec47247_4868_1_124 (Nat.add ec47247_4868_1_66 ec47247_4868_1_73) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4868_1_90 (nat_lit 0) (ec47247_4868_1_43 ec47247_4868_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec47247_4868_1_141) (ec47247_4868_1_145 ec47247_4868_1_5 ec47247_4868_1_90 ec47247_4868_1_63 ec47247_4868_1_138) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_4868_1_141 ec47247_4868_1_66 ec47247_4868_1_73 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_4868_1_141 ec47247_4868_1_55 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_4868_1_141 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4868_1_44 (nat_lit 0) ec47247_4868_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec47247_4868_1_141) (ec47247_4868_1_139 (nat_lit 1) ec47247_4868_1_44 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_4868_1_236) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_4868_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec47247_4868_1_44) ec47247_4868_1_90 ec47247_4868_1_58 ec47247_4868_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_4868_1_141 ec47247_4868_1_44 ec47247_4868_1_50 (nat_lit 1000000) (ec47247_4868_1_145 (nat_lit 1) ec47247_4868_1_44 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_4868_1_236)) (ec47247_4868_1_139 ec47247_4868_1_5 ec47247_4868_1_90 ec47247_4868_1_63 ec47247_4868_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec47247_4868_1_90 ec47247_4868_1_44 Bool.false (nat_lit 1000000) (nat_lit 0) ec47247_4868_1_89)))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_299 :
    Nat :=
  Nat.add ec47247_4868_1_294 ec47247_4868_1_296

omit hL in
@[reducible] noncomputable def ec47247_4868_1_300 :
    Nat :=
  Nat.add ec47247_4868_1_295 ec47247_4868_1_297

omit hL in
theorem ec47247_4868_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ {z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P}, @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L i) z) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ @ec47247_4868_1_28 P L hL

omit hL in
theorem ec47247_4868_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ {z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P}, @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))) z → @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L i) z) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ @ec47247_4868_1_307 P L hL

omit hL in
theorem ec47247_4868_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) {y : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing}, (∀ (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_23 P L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ ec47247_4868_1_214 P C L A (@Prod.mk.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) i j)) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ y (@Prod.mk.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) i j)) (ec47247_4868_1_153 P)) → @OAI.NumberTheory.ABC.Transport.Match (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instFintypeProd.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_23 P L) (ec47247_4868_1_118 P C A)) (ec47247_4868_1_214 P C L A) y (ec47247_4868_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @ec47247_4868_1_318 P C L A

omit hL in
theorem ec47247_4868_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) {z : Int}, @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_81 P) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast z)) (Real.exp (ec47247_4868_1_81 P)) → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_4868_1_81 P) (@OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny.simple (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_4868_1_81 P) i

omit hL in
theorem ec47247_4868_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4868_1_137 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)

omit hL in
theorem ec47247_4868_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)

omit hL in
theorem ec47247_4868_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k)

omit hL in
theorem ec47247_4868_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_4868_1_375 P C A k)

omit hL in
theorem ec47247_4868_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4868_1_375 P C A k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_4868_1_375 P C A k)

omit hL in
theorem ec47247_4868_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_135 (ec47247_4868_1_373 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_135 (ec47247_4868_1_47 P) (ec47247_4868_1_373 P C A k) (ec47247_4868_1_378 P C A k)

omit hL in
theorem ec47247_4868_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_133 (ec47247_4868_1_372 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_133 ec47247_4868_1_93 (ec47247_4868_1_372 P C A k) (ec47247_4868_1_391 P C A k)

omit hL in
theorem ec47247_4868_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_123 (ec47247_4868_1_371 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_123 (ec47247_4868_1_106 P) (ec47247_4868_1_371 P C A k) (ec47247_4868_1_392 P C A k)

omit hL in
theorem ec47247_4868_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_122 (ec47247_4868_1_370 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_122 (ec47247_4868_1_27 P) (ec47247_4868_1_370 P C A k) (ec47247_4868_1_393 P C A k)

omit hL in
theorem ec47247_4868_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_115 (ec47247_4868_1_369 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_115 (ec47247_4868_1_112 P) (ec47247_4868_1_369 P C A k) (ec47247_4868_1_394 P C A k)

omit hL in
theorem ec47247_4868_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_113 (ec47247_4868_1_368 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_113 (ec47247_4868_1_132 P) (ec47247_4868_1_368 P C A k) (ec47247_4868_1_395 P C A k)

omit hL in
theorem ec47247_4868_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_110 (ec47247_4868_1_367 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_110 (ec47247_4868_1_125 P) (ec47247_4868_1_367 P C A k) (ec47247_4868_1_396 P C A k)

omit hL in
theorem ec47247_4868_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_103 (ec47247_4868_1_366 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_103 (ec47247_4868_1_134 P) (ec47247_4868_1_366 P C A k) (ec47247_4868_1_397 P C A k)

omit hL in
theorem ec47247_4868_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_100 (ec47247_4868_1_365 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_100 (ec47247_4868_1_95 P) (ec47247_4868_1_365 P C A k) (ec47247_4868_1_398 P C A k)

omit hL in
theorem ec47247_4868_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_92 (ec47247_4868_1_364 P C A k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_92 (ec47247_4868_1_104 P) (ec47247_4868_1_364 P C A k) (ec47247_4868_1_399 P C A k)

omit hL in
theorem ec47247_4868_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_91 (ec47247_4868_1_281 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_91 (ec47247_4868_1_363 P C A k) (ec47247_4868_1_281 P) (ec47247_4868_1_400 P C A k)

omit hL in
theorem ec47247_4868_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_88 (ec47247_4868_1_275 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_88 (ec47247_4868_1_96 P) (ec47247_4868_1_275 P) (ec47247_4868_1_401 P C A k)

omit hL in
theorem ec47247_4868_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517562171872202760) ec47247_4868_1_137 (ec47247_4868_1_374 P C A k) ec47247_4868_1_83 (ec47247_4868_1_267 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) ↦ ec47247_4868_1_377 P C A k ec47247_4868_1_83 (ec47247_4868_1_105 P) (ec47247_4868_1_267 P) (ec47247_4868_1_402 P C A k)

omit hL in
theorem ec47247_6126_1_8 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hL in
theorem ec47247_6126_1_19 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
theorem ec47247_6126_1_67 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hL in
theorem ec47247_6126_1_72 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hL in
theorem ec47247_6126_1_88 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_67 P).2

omit hL in
theorem ec47247_6126_1_89 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_8 P).1

omit hL in
theorem ec47247_6126_1_90 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_67 P).1

omit hL in
theorem ec47247_6126_1_93 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec47247_6126_1_9 P))) (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec47247_6126_1_9 P)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast (ec47247_6126_1_9 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec47247_6126_1_9 P)

omit hL in
theorem ec47247_6126_1_104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec47247_6126_1_9 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_93 P).1

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


