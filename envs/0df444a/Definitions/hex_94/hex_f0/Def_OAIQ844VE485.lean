-- Prove2me | Definitions.hex_94.hex_f0.Def_OAIQ844VE485
-- name    : OAIQ844VE485
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:01:27.105404+00:00
-- url     : https://prove2.me/theorems/94f02bf5-97e4-5040-84eb-d709203bcdfa
-- title:
--   Definitions bundle OAIQ844VE485 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 86 declarations of OpenAI's Lean: 38 definitions and 48 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_330`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_361`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_365`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_301`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_308`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_315`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_335`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_342`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_348`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_371`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_372`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_374`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_376`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_392`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_397`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_450`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_475`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_499`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_501`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_513`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_518`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_541`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_553`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_623`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_624`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_757`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_775`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_800`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE479`, `OAIQ844VE480`, `OAIQ844VE481` and `OAIQ844VE482` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE487`, `OAIQ844VE488` and `OAIQ844VE489`.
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
import Definitions.hex_7a.hex_eb.Def_OAIQ844VE479
import Definitions.hex_cf.hex_2c.Def_OAIQ844VE480
import Definitions.hex_89.hex_bf.Def_OAIQ844VE481
import Definitions.hex_d6.hex_f6.Def_OAIQ844VE482

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_4058_1_330 :
    Nat :=
  Nat.add ec85815_4058_1_277 ec85815_4058_1_320

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_361 :
    Nat :=
  Nat.add ec85815_4058_1_330 ec85815_4058_1_334

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_365 :
    Nat :=
  Nat.add ec85815_4058_1_362 ec85815_4058_1_361

omit hf hc in
theorem ec85815_4058_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_320 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_277 ec85815_4058_1_320) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_277 ec85815_4058_1_320 Bool.false Bool.true (ec85815_4058_1_511 P f m)

omit hf hc in
theorem ec85815_4058_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_361 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_362 ec85815_4058_1_361) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_362 ec85815_4058_1_361 Bool.false Bool.true (ec85815_4058_1_559 P f m)

omit hf hc in
theorem ec85815_4058_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_365 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_364 ec85815_4058_1_365) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_364 ec85815_4058_1_365 Bool.true Bool.true (ec85815_4058_1_564 P f m hf)

omit hf hc in
theorem ec85815_4058_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → Not (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 51007404630972) ec85815_4058_1_166 (ec85815_4058_1_346 P f m) (Nat.add ec85815_4058_1_364 ec85815_4058_1_365) (ec85815_4058_1_565 P f m hf (ec85815_4058_1_560 P f m (ec85815_4058_1_567 P f m ec85815_4058_1_330 ec85815_4058_1_334 Bool.true Bool.false (ec85815_4058_1_512 P f m (ec85815_4058_1_567 P f m ec85815_4058_1_267 ec85815_4058_1_304 Bool.true Bool.true (ec85815_4058_1_566 P f m ec85815_4058_1_263 Bool.true (nat_lit 12799) (ec85815_4058_1_518 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_4058_1_135 P) (ec85815_4058_1_24 m) (ec85815_4058_1_568 P m h) (ec85815_4058_1_138 P)))) (ec85815_4058_1_546 P f m))) (ec85815_4058_1_497 P f m (ec85815_4058_1_567 P f m ec85815_4058_1_286 ec85815_4058_1_307 Bool.false Bool.false (ec85815_4058_1_566 P f m ec85815_4058_1_283 Bool.false (nat_lit 12799) (ec85815_4058_1_495 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4058_1_24 m) (ec85815_4058_1_163 f) hc.2.1 (ec85815_4058_1_569 P m h)))) (ec85815_4058_1_566 P f m ec85815_4058_1_305 Bool.false (nat_lit 12799) (ec85815_4058_1_535 P f m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_4058_1_163 f) (ec85815_4058_1_117 f) Bool.false (nat_lit 20) (nat_lit 1) (ec85815_4058_1_162 f) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f) (Nat.add ec85815_4058_1_87 ec85815_4058_1_108) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_117 f) (nat_lit 0) (ec85815_4058_1_54 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4058_1_234 f)) (ec85815_4058_1_232 f (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec85815_4058_1_309 f)) (nat_lit 19) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4058_1_234 f) ec85815_4058_1_87 ec85815_4058_1_108 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4058_1_234 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_163 f) (nat_lit 0) ec85815_4058_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4058_1_234 f)) (ec85815_4058_1_233 f ec85815_4058_1_10 (ec85815_4058_1_163 f) (ec85815_4058_1_130 f) (ec85815_4058_1_230 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_24 m) (ec85815_4058_1_163 f) (ec85815_4058_1_569 P m h) hc.2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4058_1_234 f) (ec85815_4058_1_163 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec85815_4058_1_117 f)) ec85815_4058_1_75 ec85815_4058_1_79 (ec85815_4058_1_232 f ec85815_4058_1_10 (ec85815_4058_1_163 f) (ec85815_4058_1_130 f) (ec85815_4058_1_230 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4058_1_234 f) (ec85815_4058_1_117 f) ec85815_4058_1_63 (nat_lit 20) (ec85815_4058_1_233 f (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec85815_4058_1_309 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4058_1_163 f) (ec85815_4058_1_117 f) Bool.false (nat_lit 20) (nat_lit 0) (ec85815_4058_1_162 f))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4058_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P)) (ec85815_4058_1_570 P C f m ν hf hc)

omit hf hc in
theorem ec85815_4058_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → And (@LT.lt.{0} Nat instLTNat ec85815_4058_1_42 ν) (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @And.intro (@LT.lt.{0} Nat instLTNat ec85815_4058_1_42 ν) (@LE.le.{0} Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P)) (@Classical.byContradiction (@LT.lt.{0} Nat instLTNat ec85815_4058_1_42 ν) fun (h : Not (@LT.lt.{0} Nat instLTNat ec85815_4058_1_42 ν)) ↦ ec85815_4058_1_37 (ec85815_4058_1_583 P C f) ec85815_4058_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4058_1_579 P C f) ec85815_4058_1_65 ec85815_4058_1_64 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4058_1_579 P C f) (ec85815_4058_1_577 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_28 (nat_lit 0) (ec85815_4058_1_33 (ec85815_4058_1_583 P C f) (nat_lit 1) (ec85815_4058_1_577 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec85815_4058_1_574 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4058_1_579 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) (Nat.add ec85815_4058_1_93 ec85815_4058_1_103) (ec85815_4058_1_577 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_46 ec85815_4058_1_11) (nat_lit 0) (ec85815_4058_1_576 P C f ec85815_4058_1_11 (ec85815_4058_1_577 P C f) (ec85815_4058_1_581 P C f) (ec85815_4058_1_578 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4058_1_575 P C f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4058_1_575 P C f) ec85815_4058_1_93 ec85815_4058_1_103 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4058_1_575 P C f) ec85815_4058_1_80 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4058_1_575 P C f) (ec85815_4058_1_582 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_60 (nat_lit 0) (ec85815_4058_1_580 P C f (nat_lit 1) (ec85815_4058_1_582 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4058_1_573 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4058_1_575 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec85815_4058_1_582 P C f) (ec85815_4058_1_22 ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero hc.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec85815_4058_1_22 ν) ec85815_4058_1_70 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_58 ν h) ec85815_4058_1_145)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4058_1_575 P C f) (ec85815_4058_1_577 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4058_1_582 P C f)) ec85815_4058_1_72 ec85815_4058_1_78 (ec85815_4058_1_580 P C f ec85815_4058_1_11 (ec85815_4058_1_577 P C f) (ec85815_4058_1_581 P C f) (ec85815_4058_1_578 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4058_1_575 P C f) (ec85815_4058_1_582 P C f) ec85815_4058_1_69 (nat_lit 2) (ec85815_4058_1_576 P C f (nat_lit 1) (ec85815_4058_1_582 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4058_1_573 P C f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4058_1_582 P C f) (ec85815_4058_1_577 P C f) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_4058_1_577 P C f) ec85815_4058_1_118 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_4058_1_104 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4058_1_579 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_577 P C f) (nat_lit 0) ec85815_4058_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4058_1_579 P C f)) (ec85815_4058_1_29 (ec85815_4058_1_583 P C f) (nat_lit 1) (ec85815_4058_1_577 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec85815_4058_1_574 P C f)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4058_1_100 f) (ec85815_4058_1_572 P C)).1 ((ec85815_4058_1_6 f ec85815_4058_1_43 (@Eq.refl.{1} Bool Bool.true)).2.1 (ec85815_4058_1_274 P f hf)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_70 (ec85815_4058_1_572 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec85815_4058_1_70 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec85815_4058_1_42 (ec85815_4058_1_4 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q_pos P C)).1)))) (@Eq.refl.{1} Bool Bool.true)) (ec85815_4058_1_571 P C f m ν hf hc)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma size : 0 < m ∧ 0 < ν ∧ (m : ℝ) ≤ exp (3 * P.X) := by
  exact (@And.intro (@LT.lt Nat instLTNat ec85815_4058_1_42 m) (And (@LT.lt Nat instLTNat ec85815_4058_1_42 ν) (@LE.le Real Real.instLE (ec85815_4058_1_24 m) (ec85815_4058_1_135 P))) (@Classical.byContradiction (@LT.lt Nat instLTNat ec85815_4058_1_42 m) fun (h : Not (@LT.lt Nat instLTNat ec85815_4058_1_42 m)) ↦ ec85815_4058_1_37 (ec85815_4058_1_128 f) ec85815_4058_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4058_1_139 f) ec85815_4058_1_65 ec85815_4058_1_64 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4058_1_139 f) (ec85815_4058_1_117 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_28 (nat_lit 0) (ec85815_4058_1_33 (ec85815_4058_1_128 f) (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec85815_4058_1_142 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4058_1_139 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f) (Nat.add ec85815_4058_1_85 ec85815_4058_1_109) (ec85815_4058_1_117 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_50 (nat_lit 1)) (nat_lit 0) (ec85815_4058_1_235 f (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_4058_1_308 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4058_1_229 f)) (nat_lit 9) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4058_1_229 f) ec85815_4058_1_85 ec85815_4058_1_109 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4058_1_229 f) (ec85815_4058_1_165 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_84 (nat_lit 0) (ec85815_4058_1_227 f ec85815_4058_1_0 (ec85815_4058_1_165 f) (ec85815_4058_1_129 f) (ec85815_4058_1_228 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4058_1_229 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec85815_4058_1_165 f) (ec85815_4058_1_24 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero hc.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec85815_4058_1_24 m) ec85815_4058_1_70 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_58 m h) ec85815_4058_1_145))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4058_1_229 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4058_1_117 f)) (ec85815_4058_1_165 f) ec85815_4058_1_81 ec85815_4058_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4058_1_229 f) (ec85815_4058_1_117 f) ec85815_4058_1_66 (nat_lit 10) (ec85815_4058_1_227 f (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_4058_1_308 f))) (ec85815_4058_1_235 f ec85815_4058_1_0 (ec85815_4058_1_165 f) (ec85815_4058_1_129 f) (ec85815_4058_1_228 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4058_1_165 f) (ec85815_4058_1_117 f) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4058_1_111 (ec85815_4058_1_117 f) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4058_1_139 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4058_1_117 f) (nat_lit 0) ec85815_4058_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4058_1_139 f)) (ec85815_4058_1_29 (ec85815_4058_1_128 f) (nat_lit 1) (ec85815_4058_1_117 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec85815_4058_1_142 f)) ((ec85815_4058_1_114 f).2.1 ((ec85815_4058_1_90 f).1 (ec85815_4058_1_274 P f hf))))) (@Eq.refl Bool Bool.true)) (ec85815_4058_1_584 P C f m ν hf hc))

omit hf hc in
theorem ec85815_4185_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_255 ec85815_4185_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_481 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_4185_1_67 m ν) (ec85815_4185_1_76 m ν) (ec85815_4185_1_1 m ν))

omit hf hc in
theorem ec85815_4185_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_321 Bool.false (nat_lit 12799) (ec85815_4185_1_482 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 4516604784883466201842)) ec85815_4185_1_172) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_172 Bool.true (nat_lit 4516604784883466201842) (ec85815_4185_1_601 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_320 ec85815_4185_1_325) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_510 P C f m ν (ec85815_4185_1_488 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_179 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_267 ec85815_4185_1_179) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_267 ec85815_4185_1_179 Bool.true Bool.true (ec85815_4185_1_687 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_297 ec85815_4185_1_356) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_635 P C f m ν (ec85815_4185_1_621 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_267 ec85815_4185_1_179) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_689 P C f m ν (ec85815_4185_1_604 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_311 ec85815_4185_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_311 ec85815_4185_1_341 Bool.true Bool.false (ec85815_4185_1_714 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_344 ec85815_4185_1_369) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_719 P C f m ν (ec85815_4185_1_704 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_311 ec85815_4185_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_715 P C f m ν (ec85815_4185_1_720 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_360 ec85815_4185_1_380) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_360 ec85815_4185_1_380 Bool.true Bool.false (ec85815_4185_1_732 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_360 ec85815_4185_1_380) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_733 P C f m ν (ec85815_4185_1_730 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_392 ec85815_4185_1_411) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_392 ec85815_4185_1_411 Bool.true Bool.false (ec85815_4185_1_737 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_392 ec85815_4185_1_411) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_738 P C f m ν (ec85815_4185_1_736 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_414 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_413 ec85815_4185_1_414) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_420 P C f m ν (ec85815_4185_1_741 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → Not (@LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (h : Not (@LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C))) ↦ ec85815_4185_1_418 P C f m ν (ec85815_4185_1_742 P C f m ν (ec85815_4185_1_740 P C f m ν hf (ec85815_4185_1_750 P C f m ν ec85815_4185_1_381 ec85815_4185_1_389 Bool.true Bool.true (ec85815_4185_1_726 P C f m ν (ec85815_4185_1_620 P C f m ν (ec85815_4185_1_749 P C f m ν ec85815_4185_1_342 Bool.false (nat_lit 12799) (ec85815_4185_1_607 P C f m ν ((ec85815_4185_1_746 m ν).2.2.2.2.1 (ec85815_4185_1_752 P C m ν h)))))) (ec85815_4185_1_750 P C f m ν ec85815_4185_1_354 ec85815_4185_1_376 Bool.false Bool.true (ec85815_4185_1_750 P C f m ν ec85815_4185_1_323 ec85815_4185_1_306 Bool.false Bool.false (ec85815_4185_1_749 P C f m ν ec85815_4185_1_319 Bool.false (nat_lit 12799) (ec85815_4185_1_490 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4185_1_21 m) (ec85815_4185_1_143 f) hc.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_4185_1_21 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4185_1_21 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_4185_1_744 m ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4185_1_21 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_22 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4185_1_744 m ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_4185_1_746 m ν).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules ν).1) (ec85815_4185_1_752 P C m ν h)))))) (ec85815_4185_1_749 P C f m ν ec85815_4185_1_303 Bool.false (nat_lit 12799) (ec85815_4185_1_603 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4185_1_22 ν) (ec85815_4185_1_127 P C f) hc.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_4185_1_22 ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4185_1_22 ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_4185_1_744 m ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec85815_4185_1_70 m ν).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1) (ec85815_4185_1_752 P C m ν h))))))) (ec85815_4185_1_750 P C f m ν ec85815_4185_1_329 ec85815_4185_1_366 Bool.true Bool.false (ec85815_4185_1_749 P C f m ν ec85815_4185_1_328 Bool.true (nat_lit 12799) (ec85815_4185_1_445 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_4185_1_747 P C) (ec85815_4185_1_745 m ν) (ec85815_4185_1_751 P C m ν h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_748 P C) (ec85815_4185_1_747 P C) ((ec85815_4185_1_79 P C).1 (ec85815_4185_1_152 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec85815_4185_1_747 P C) (ec85815_4185_1_748 P C) (ec85815_4185_1_55 P C)))))) (ec85815_4185_1_712 P C f m ν hf)))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4185_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @Classical.byContradiction (@LE.le.{0} Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C)) (ec85815_4185_1_753 P C f m ν hf hc)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma card_p1 : Fintype.card (_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ≤ C.q ^ 2 := by
  exact (@Eq.mpr (@LE.le Nat instLENat (ec85815_4185_1_73 m ν) (ec85815_4185_1_93 P C)) (@LE.le Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C)) (@id (@Eq Prop (@LE.le Nat instLENat (ec85815_4185_1_73 m ν) (ec85815_4185_1_93 P C)) (@LE.le Nat instLENat (ec85815_4185_1_58 m ν) (ec85815_4185_1_93 P C))) (@congrFun' Nat Prop (@LE.le Nat instLENat (ec85815_4185_1_73 m ν)) (@LE.le Nat instLENat (ec85815_4185_1_58 m ν)) (@congrArg Nat (Nat → Prop) (ec85815_4185_1_73 m ν) (ec85815_4185_1_58 m ν) (@LE.le Nat instLENat) (@Eq.trans Nat (@Fintype.card (Prod (Fin m) (Fin ν)) (ec85815_4185_1_56 m ν)) (ec85815_4185_1_69 m (ec85815_4185_1_25 ν)) (ec85815_4185_1_58 m ν) (@Fintype.card_prod (Fin m) (Fin ν) (Fin.fintype m) (Fin.fintype ν)) (@congr Nat Nat (ec85815_4185_1_69 m) (ec85815_4185_1_51 m) (ec85815_4185_1_25 ν) ν (@congrArg Nat (Nat → Nat) (ec85815_4185_1_26 m) m ec85815_4185_1_45 (Fintype.card_fin m)) (Fintype.card_fin ν)))) (ec85815_4185_1_93 P C))) (ec85815_4185_1_754 P C f m ν hf hc))

omit hf hc in
theorem ec85815_4452_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) ec85815_4452_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec85815_4452_1_69

omit hf hc in
theorem ec85815_4452_1_176 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec85815_4452_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4452_1_76 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec85815_4452_1_76

omit hf hc in
theorem ec85815_4452_1_177 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec85815_4452_1_76), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 s ec85815_4452_1_76 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec85815_4452_1_76

omit hf hc in
theorem ec85815_4452_1_178 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) ec85815_4452_1_69), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 s ec85815_4452_1_69 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec85815_4452_1_69

omit hf hc in
theorem ec85815_4452_1_180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) c) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec85815_4452_1_119 P C)

omit hf hc in
theorem ec85815_4452_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec85815_4452_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec85815_4452_1_76

omit hf hc in
theorem ec85815_4452_1_184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_119 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_119 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4452_1_119 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_137

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_137

omit hf hc in
theorem ec85815_4452_1_210 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_137), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 s ec85815_4452_1_137 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec85815_4452_1_137

omit hf hc in
theorem ec85815_4452_1_212 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_4452_1_140) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec85815_4452_1_140 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec85815_4452_1_140

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_217 :
    Nat :=
  ec85815_4452_1_187 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_223 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_4452_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec85815_4452_1_140

omit hf hc in
theorem ec85815_4452_1_228 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_4452_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec85815_4452_1_140

omit hf hc in
theorem ec85815_4452_1_233 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_4452_1_140), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 s ec85815_4452_1_140 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec85815_4452_1_140

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_241 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_144

omit hf hc in
theorem ec85815_4452_1_250 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_137) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec85815_4452_1_137

omit hf hc in
theorem ec85815_4452_1_253 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_137) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec85815_4452_1_137 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec85815_4452_1_137

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_254 :
    Nat :=
  ec85815_4452_1_192 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_260 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_137) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_137 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec85815_4452_1_137

omit hf hc in
theorem ec85815_4452_1_262 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_4452_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec85815_4452_1_140

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_265 :
    Nat :=
  ec85815_4452_1_182 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_273 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_137) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_137 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec85815_4452_1_137

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_287 :
    Nat :=
  Nat.mul (nat_lit 3519) ec85815_4452_1_265

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_296 :
    Nat :=
  ec85815_4452_1_192 ec85815_4452_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_301 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_217

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_308 :
    Nat :=
  ec85815_4452_1_187 ec85815_4452_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_310 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_235

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_315 :
    Nat :=
  ec85815_4452_1_182 ec85815_4452_1_39

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_335 :
    Nat :=
  ec85815_4452_1_5 ec85815_4452_1_241

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_342 :
    Nat :=
  ec85815_4452_1_182 ec85815_4452_1_65

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_343 :
    Nat :=
  ec85815_4452_1_192 ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_348 :
    Nat :=
  ec85815_4452_1_187 ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_371 :
    Nat :=
  Nat.mul (nat_lit 3519) ec85815_4452_1_315

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_372 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_308

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_374 :
    Nat → Nat :=
  Nat.add ec85815_4452_1_372

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_376 :
    Nat :=
  ec85815_4452_1_30 ec85815_4452_1_310

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_392 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_348

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_397 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4452_1_342

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_450 :
    Nat :=
  Nat.add ec85815_4452_1_296 ec85815_4452_1_254

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_475 :
    Nat :=
  Nat.add ec85815_4452_1_342 ec85815_4452_1_246

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_499 :
    Nat :=
  Nat.add ec85815_4452_1_315 ec85815_4452_1_365

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_501 :
    Nat :=
  Nat.add ec85815_4452_1_343 ec85815_4452_1_296

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_513 :
    Nat :=
  Nat.add ec85815_4452_1_287 ec85815_4452_1_347

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_518 :
    Nat :=
  ec85815_4452_1_21 ec85815_4452_1_475

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_541 :
    Nat :=
  ec85815_4452_1_21 ec85815_4452_1_499

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_553 :
    Nat :=
  Nat.add ec85815_4452_1_371 ec85815_4452_1_386

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_623 :
    Nat :=
  Nat.add ec85815_4452_1_501 ec85815_4452_1_217

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_624 :
    Nat :=
  Nat.add ec85815_4452_1_450 ec85815_4452_1_348

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_757 :
    Nat :=
  Nat.add ec85815_4452_1_301 ec85815_4452_1_624

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_775 :
    Nat :=
  ec85815_4452_1_374 ec85815_4452_1_623

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_800 :
    Nat :=
  Nat.add ec85815_4452_1_513 ec85815_4452_1_541

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
theorem ec27420_2864_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_418 P).1 (ec27420_2864_1_391 P).1 (ec27420_2864_1_586 P)

omit hy in
theorem ec27420_2864_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_278 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_278 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_311 P).2.2.2.2.2.2.2.2.2.2.1 (ec27420_2864_1_673 P)

omit hy in
theorem ec27420_2864_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) ec27420_2864_1_55 (ec27420_2864_1_437 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_563 P ec27420_2864_1_55 (ec27420_2864_1_59 P) (ec27420_2864_1_437 P) (ec27420_2864_1_564 P)

omit hy in
theorem ec27420_2864_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_2864_1_388 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_388 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_418 P).2.2.2.2.2.2.2.2.2.2.1 (ec27420_2864_1_688 P)

omit hy in
theorem ec27420_2864_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_409 P) ec27420_2864_1_14 ec27420_2864_1_179 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_484 P ec27420_2864_1_14 (ec27420_2864_1_93 P) ec27420_2864_1_179 (ec27420_2864_1_679 P)

omit hy in
theorem ec27420_2864_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P) ec27420_2864_1_50 ec27420_2864_1_476 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_585 P ec27420_2864_1_50 (ec27420_2864_1_93 P) ec27420_2864_1_476 (ec27420_2864_1_588 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


