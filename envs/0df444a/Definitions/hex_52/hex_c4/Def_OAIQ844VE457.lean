-- Prove2me | Definitions.hex_52.hex_c4.Def_OAIQ844VE457
-- name    : OAIQ844VE457
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:10:06.037816+00:00
-- url     : https://prove2.me/theorems/52c4e494-23c2-54da-a7fc-a3ea87697802
-- title:
--   Definitions bundle OAIQ844VE457 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 147 declarations of OpenAI's Lean: 38 definitions and 109 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_360`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_363`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_365`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_369`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_372`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_376`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_379`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_389`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_400`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_410`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_412`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_424`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_427`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_439`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_448`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_459`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_463`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_468`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_479`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_482`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_508`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_509`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_516`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_522`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_534`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_540`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_551`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_557`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_563`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_588`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_622`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_678`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_684`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE448` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE466`, `OAIQ844VE467` and `OAIQ844VE468`.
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
import Definitions.hex_3a.hex_01.Def_OAIQ844VE448

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec85815_3236_1_349 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_354 :
    Nat :=
  ec85815_3236_1_349 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_360 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_3236_1_354

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_363 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_1

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_365 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_3236_1_354

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_369 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_3236_1_363

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_372 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_376 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 90332095697669314242)) ec85815_3236_1_360

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_379 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_100

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_389 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_400 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_133

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_410 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_149

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_412 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_424 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_427 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_186

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_439 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_448 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_459 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_228

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_463 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_3236_1_448

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_468 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_479 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_482 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_251

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_498 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_260

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_508 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_3236_1_498

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_509 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_516 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_522 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_285

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_530 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_534 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_296

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_540 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_547 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_304

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_551 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_557 :
    Nat :=
  ec85815_3236_1_349 ec85815_3236_1_337

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_563 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_3236_1_557

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_588 :
    Nat :=
  Nat.add ec85815_3236_1_372 ec85815_3236_1_365

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_622 :
    Nat :=
  Nat.add ec85815_3236_1_427 ec85815_3236_1_365

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_678 :
    Nat :=
  Nat.add ec85815_3236_1_379 ec85815_3236_1_522

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_684 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_678

omit hf hc in
theorem ec85815_3236_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_237 P C f (ec85815_3236_1_139 f (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_263 P) f (ec85815_3236_1_266 P) (ec85815_3236_1_411 P f hf))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_194 P) (ec85815_3236_1_73 P C) (ec85815_3236_1_196 P) (ec85815_3236_1_27 P C))

omit hf hc in
theorem ec85815_3236_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)

omit hf hc in
theorem ec85815_3236_1_956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)

omit hf hc in
theorem ec85815_3236_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)

omit hf hc in
theorem ec85815_3236_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)

omit hf hc in
theorem ec85815_3236_1_960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_3236_1_957 P C f)

omit hf hc in
theorem ec85815_3236_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_337 (ec85815_3236_1_934 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_337 ec85815_3236_1_31 (ec85815_3236_1_934 P C f) (ec85815_3236_1_955 P C f)

omit hf hc in
theorem ec85815_3236_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_318 (ec85815_3236_1_928 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_318 ec85815_3236_1_35 (ec85815_3236_1_928 P C f) (ec85815_3236_1_1025 P C f)

omit hf hc in
theorem ec85815_3236_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_304 (ec85815_3236_1_926 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_304 ec85815_3236_1_36 (ec85815_3236_1_926 P C f) (ec85815_3236_1_1031 P C f)

omit hf hc in
theorem ec85815_3236_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_300 ec85815_3236_1_33 (ec85815_3236_1_922 P C f) (ec85815_3236_1_1035 P C f)

omit hf hc in
theorem ec85815_3236_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_300 (ec85815_3236_1_922 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_300 ec85815_3236_1_33 (ec85815_3236_1_922 P C f) (ec85815_3236_1_1035 P C f)

omit hf hc in
theorem ec85815_3236_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) ec85815_3236_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_300 ec85815_3236_1_33 (ec85815_3236_1_922 P C f) (ec85815_3236_1_1035 P C f)

omit hf hc in
theorem ec85815_3236_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_296) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_296 ec85815_3236_1_240 (ec85815_3236_1_918 P C f) (ec85815_3236_1_1039 P C f)

omit hf hc in
theorem ec85815_3236_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_296 (ec85815_3236_1_918 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_296 ec85815_3236_1_240 (ec85815_3236_1_918 P C f) (ec85815_3236_1_1039 P C f)

omit hf hc in
theorem ec85815_3236_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) ec85815_3236_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_296) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_296 ec85815_3236_1_240 (ec85815_3236_1_918 P C f) (ec85815_3236_1_1039 P C f)

omit hf hc in
theorem ec85815_3236_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_7 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_291 (ec85815_3236_1_7 f) (ec85815_3236_1_914 P C f) (ec85815_3236_1_1057 P C f)

omit hf hc in
theorem ec85815_3236_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_291 (ec85815_3236_1_914 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_291 (ec85815_3236_1_7 f) (ec85815_3236_1_914 P C f) (ec85815_3236_1_1057 P C f)

omit hf hc in
theorem ec85815_3236_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_7 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_291 (ec85815_3236_1_7 f) (ec85815_3236_1_914 P C f) (ec85815_3236_1_1057 P C f)

omit hf hc in
theorem ec85815_3236_1_1079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_59 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_285 (ec85815_3236_1_59 P) (ec85815_3236_1_908 P C f) (ec85815_3236_1_1067 P C f)

omit hf hc in
theorem ec85815_3236_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_285 (ec85815_3236_1_59 P) (ec85815_3236_1_908 P C f) (ec85815_3236_1_1067 P C f)

omit hf hc in
theorem ec85815_3236_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_285 (ec85815_3236_1_908 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_285 (ec85815_3236_1_59 P) (ec85815_3236_1_908 P C f) (ec85815_3236_1_1067 P C f)

omit hf hc in
theorem ec85815_3236_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_32 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_275 (ec85815_3236_1_32 P) (ec85815_3236_1_904 P C f) (ec85815_3236_1_1081 P C f)

omit hf hc in
theorem ec85815_3236_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_32 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_275 (ec85815_3236_1_32 P) (ec85815_3236_1_904 P C f) (ec85815_3236_1_1081 P C f)

omit hf hc in
theorem ec85815_3236_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_275 (ec85815_3236_1_904 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_275 (ec85815_3236_1_32 P) (ec85815_3236_1_904 P C f) (ec85815_3236_1_1081 P C f)

omit hf hc in
theorem ec85815_3236_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_202 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_269) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_269 (ec85815_3236_1_202 P) (ec85815_3236_1_899 P C f) (ec85815_3236_1_1094 P C f)

omit hf hc in
theorem ec85815_3236_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_202 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_269) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_269 (ec85815_3236_1_202 P) (ec85815_3236_1_899 P C f) (ec85815_3236_1_1094 P C f)

omit hf hc in
theorem ec85815_3236_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_269 (ec85815_3236_1_899 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_269 (ec85815_3236_1_202 P) (ec85815_3236_1_899 P C f) (ec85815_3236_1_1094 P C f)

omit hf hc in
theorem ec85815_3236_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_260) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_260 (ec85815_3236_1_94 P) (ec85815_3236_1_894 P C f) (ec85815_3236_1_1109 P C f)

omit hf hc in
theorem ec85815_3236_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_260 (ec85815_3236_1_894 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_260 (ec85815_3236_1_94 P) (ec85815_3236_1_894 P C f) (ec85815_3236_1_1109 P C f)

omit hf hc in
theorem ec85815_3236_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_94 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_260) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_260 (ec85815_3236_1_94 P) (ec85815_3236_1_894 P C f) (ec85815_3236_1_1109 P C f)

omit hf hc in
theorem ec85815_3236_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_3236_1_94 P)) (Nat.mul (nat_lit 3) ec85815_3236_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_961 P C f (ec85815_3236_1_94 P) ec85815_3236_1_498 (nat_lit 3) (ec85815_3236_1_1125 P C f)

omit hf hc in
theorem ec85815_3236_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_224 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_251) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_251 (ec85815_3236_1_224 P) (ec85815_3236_1_892 P C f) (ec85815_3236_1_1124 P C f)

omit hf hc in
theorem ec85815_3236_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_251 (ec85815_3236_1_892 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_251 (ec85815_3236_1_224 P) (ec85815_3236_1_892 P C f) (ec85815_3236_1_1124 P C f)

omit hf hc in
theorem ec85815_3236_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_251) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_251 (ec85815_3236_1_224 P) (ec85815_3236_1_892 P C f) (ec85815_3236_1_1124 P C f)

omit hf hc in
theorem ec85815_3236_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_101 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_247 (ec85815_3236_1_101 P C) (ec85815_3236_1_886 P C f) (ec85815_3236_1_1140 P C f)

omit hf hc in
theorem ec85815_3236_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_247 (ec85815_3236_1_886 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_247 (ec85815_3236_1_101 P C) (ec85815_3236_1_886 P C f) (ec85815_3236_1_1140 P C f)

omit hf hc in
theorem ec85815_3236_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_101 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_247 (ec85815_3236_1_101 P C) (ec85815_3236_1_886 P C f) (ec85815_3236_1_1140 P C f)

omit hf hc in
theorem ec85815_3236_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_239 (ec85815_3236_1_873 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_239 (ec85815_3236_1_187 f) (ec85815_3236_1_873 P C f) (ec85815_3236_1_1159 P C f)

omit hf hc in
theorem ec85815_3236_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_187 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_239 (ec85815_3236_1_187 f) (ec85815_3236_1_873 P C f) (ec85815_3236_1_1159 P C f)

omit hf hc in
theorem ec85815_3236_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_187 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_239 (ec85815_3236_1_187 f) (ec85815_3236_1_873 P C f) (ec85815_3236_1_1159 P C f)

omit hf hc in
theorem ec85815_3236_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_262 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_228) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_228 (ec85815_3236_1_262 P C f) (ec85815_3236_1_864 P) (ec85815_3236_1_1170 P C f)

omit hf hc in
theorem ec85815_3236_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_262 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_228) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_228 (ec85815_3236_1_262 P C f) (ec85815_3236_1_864 P) (ec85815_3236_1_1170 P C f)

omit hf hc in
theorem ec85815_3236_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_228 (ec85815_3236_1_864 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_228 (ec85815_3236_1_262 P C f) (ec85815_3236_1_864 P) (ec85815_3236_1_1170 P C f)

omit hf hc in
theorem ec85815_3236_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_221 (ec85815_3236_1_264 P) (ec85815_3236_1_845 P) (ec85815_3236_1_1195 P C f)

omit hf hc in
theorem ec85815_3236_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_221 (ec85815_3236_1_845 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_221 (ec85815_3236_1_264 P) (ec85815_3236_1_845 P) (ec85815_3236_1_1195 P C f)

omit hf hc in
theorem ec85815_3236_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_264 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_221 (ec85815_3236_1_264 P) (ec85815_3236_1_845 P) (ec85815_3236_1_1195 P C f)

omit hf hc in
theorem ec85815_3236_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_264 P)) (Nat.mul (nat_lit 5) ec85815_3236_1_448) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_961 P C f (ec85815_3236_1_264 P) ec85815_3236_1_448 (nat_lit 5) (ec85815_3236_1_1209 P C f)

omit hf hc in
theorem ec85815_3236_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_272 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_201) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_201 (ec85815_3236_1_272 P) (ec85815_3236_1_817 P) (ec85815_3236_1_1208 P C f)

omit hf hc in
theorem ec85815_3236_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_201 (ec85815_3236_1_817 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_201 (ec85815_3236_1_272 P) (ec85815_3236_1_817 P) (ec85815_3236_1_1208 P C f)

omit hf hc in
theorem ec85815_3236_1_1222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_272 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_201) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_201 (ec85815_3236_1_272 P) (ec85815_3236_1_817 P) (ec85815_3236_1_1208 P C f)

omit hf hc in
theorem ec85815_3236_1_1232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_173 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_186) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_186 (ec85815_3236_1_173 P) (ec85815_3236_1_793 P) (ec85815_3236_1_1221 P C f)

omit hf hc in
theorem ec85815_3236_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_186 (ec85815_3236_1_793 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_186 (ec85815_3236_1_173 P) (ec85815_3236_1_793 P) (ec85815_3236_1_1221 P C f)

omit hf hc in
theorem ec85815_3236_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_186) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_186 (ec85815_3236_1_173 P) (ec85815_3236_1_793 P) (ec85815_3236_1_1221 P C f)

omit hf hc in
theorem ec85815_3236_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) ec85815_3236_1_103 ec85815_3236_1_365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_173 P) ec85815_3236_1_103) (Nat.add ec85815_3236_1_427 ec85815_3236_1_365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_965 P C f (ec85815_3236_1_173 P) ec85815_3236_1_103 ec85815_3236_1_427 ec85815_3236_1_365 (ec85815_3236_1_1234 P C f)

omit hf hc in
theorem ec85815_3236_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_206 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_163 (ec85815_3236_1_206 P) (ec85815_3236_1_757 P) (ec85815_3236_1_1233 P C f)

omit hf hc in
theorem ec85815_3236_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_206 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_163 (ec85815_3236_1_206 P) (ec85815_3236_1_757 P) (ec85815_3236_1_1233 P C f)

omit hf hc in
theorem ec85815_3236_1_1253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_163 (ec85815_3236_1_757 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_163 (ec85815_3236_1_206 P) (ec85815_3236_1_757 P) (ec85815_3236_1_1233 P C f)

omit hf hc in
theorem ec85815_3236_1_1262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_243 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_159 (ec85815_3236_1_243 P) (ec85815_3236_1_709 P) (ec85815_3236_1_1253 P C f)

omit hf hc in
theorem ec85815_3236_1_1264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_159 (ec85815_3236_1_709 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_159 (ec85815_3236_1_243 P) (ec85815_3236_1_709 P) (ec85815_3236_1_1253 P C f)

omit hf hc in
theorem ec85815_3236_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_255 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_149 (ec85815_3236_1_255 P) (ec85815_3236_1_610 P) (ec85815_3236_1_1264 P C f)

omit hf hc in
theorem ec85815_3236_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_149 (ec85815_3236_1_610 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_149 (ec85815_3236_1_255 P) (ec85815_3236_1_610 P) (ec85815_3236_1_1264 P C f)

omit hf hc in
theorem ec85815_3236_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_133 (ec85815_3236_1_569 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_133 (ec85815_3236_1_42 P) (ec85815_3236_1_569 P) (ec85815_3236_1_1275 P C f)

omit hf hc in
theorem ec85815_3236_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_42 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_133 (ec85815_3236_1_42 P) (ec85815_3236_1_569 P) (ec85815_3236_1_1275 P C f)

omit hf hc in
theorem ec85815_3236_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_113 (ec85815_3236_1_435 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_113 (ec85815_3236_1_205 P) (ec85815_3236_1_435 P) (ec85815_3236_1_1282 P C f)

omit hf hc in
theorem ec85815_3236_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_205 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_113 (ec85815_3236_1_205 P) (ec85815_3236_1_435 P) (ec85815_3236_1_1282 P C f)

omit hf hc in
theorem ec85815_3236_1_1301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_100 (ec85815_3236_1_397 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_100 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_3236_1_397 P) (ec85815_3236_1_1291 P C f)

omit hf hc in
theorem ec85815_3236_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_100 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_3236_1_397 P) (ec85815_3236_1_1291 P C f)

omit hf hc in
theorem ec85815_3236_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_100 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_3236_1_397 P) (ec85815_3236_1_1291 P C f)

omit hf hc in
theorem ec85815_3236_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (ec85815_3236_1_188 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_47 (ec85815_3236_1_188 P) ec85815_3236_1_277 (ec85815_3236_1_1301 P C f)

omit hf hc in
theorem ec85815_3236_1_1311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_47 ec85815_3236_1_277 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_47 (ec85815_3236_1_188 P) ec85815_3236_1_277 (ec85815_3236_1_1301 P C f)

omit hf hc in
theorem ec85815_3236_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_3236_1_379 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_3236_1_957 P C f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_3236_1_379 (ec85815_3236_1_1303 P C f)

omit hf hc in
theorem ec85815_3236_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) ec85815_3236_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 ec85815_3236_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f ec85815_3236_1_1 ec85815_3236_1_199 ec85815_3236_1_132 (ec85815_3236_1_1311 P C f)

omit hf hc in
theorem ec85815_3236_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) ec85815_3236_1_1 ec85815_3236_1_132 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_958 P C f ec85815_3236_1_1 ec85815_3236_1_199 ec85815_3236_1_132 (ec85815_3236_1_1311 P C f)

omit hf hc in
theorem ec85815_3236_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 ec85815_3236_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f ec85815_3236_1_1 ec85815_3236_1_199 ec85815_3236_1_132 (ec85815_3236_1_1311 P C f)

omit hf hc in
theorem ec85815_3236_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) ec85815_3236_1_103 ec85815_3236_1_365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_188 P) ec85815_3236_1_103) (Nat.add ec85815_3236_1_372 ec85815_3236_1_365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_965 P C f (ec85815_3236_1_188 P) ec85815_3236_1_103 ec85815_3236_1_372 ec85815_3236_1_365 (ec85815_3236_1_1309 P C f)

omit hf hc in
theorem ec85815_3236_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_59 P) ec85815_3236_1_522 → @Eq.{1} Real (ec85815_3236_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_379 ec85815_3236_1_522) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_3236_1_59 P) ec85815_3236_1_379 ec85815_3236_1_522 (ec85815_3236_1_1312 P C f)

omit hf hc in
theorem ec85815_3236_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) ec85815_3236_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_341 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_959 P C f (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1337128461708882217980)) (ec85815_3236_1_1322 P C f)

omit hf hc in
theorem ec85815_3236_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_956 P C f (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1337128461708882217980)) (ec85815_3236_1_1322 P C f)

omit hf hc in
theorem ec85815_3236_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_3236_1_199) (Nat.mul (nat_lit 100) ec85815_3236_1_363) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_961 P C f ec85815_3236_1_199 ec85815_3236_1_363 (nat_lit 100) (ec85815_3236_1_1321 P C f)

omit hf hc in
theorem ec85815_3236_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_3236_1_62) (Nat.mul (nat_lit 1048576) ec85815_3236_1_354) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_961 P C f ec85815_3236_1_62 ec85815_3236_1_354 (nat_lit 1048576) (ec85815_3236_1_1334 P C f)

omit hf hc in
theorem ec85815_3236_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add (nat_lit 0) ec85815_3236_1_354) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_960 P C f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_62 (nat_lit 0) ec85815_3236_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_3236_1_957 P C f)) (ec85815_3236_1_1334 P C f)

omit hf hc in
theorem ec85815_3236_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add (nat_lit 0) ec85815_3236_1_354) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1348 P C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_3236_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 90332095697669314242)) ec85815_3236_1_360) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_360 Bool.true (nat_lit 90332095697669314242) (ec85815_3236_1_1349 P C f)

omit hf hc in
theorem ec85815_3236_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_379 ec85815_3236_1_522) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1327 P C f (ec85815_3236_1_1080 P C f)

omit hf hc in
theorem ec85815_3236_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_379 ec85815_3236_1_522) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1427 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit hf hc in
theorem ec85815_3236_1_1430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_678) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_678 Bool.false (nat_lit 255) (ec85815_3236_1_1428 P C f)

omit hf hc in
theorem ec85815_3236_1_1514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_173 P) ec85815_3236_1_103) (Nat.add ec85815_3236_1_427 ec85815_3236_1_365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1245 P C f (ec85815_3236_1_1345 P C f)

omit hf hc in
theorem ec85815_3236_1_1542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_188 P) ec85815_3236_1_103) (Nat.add ec85815_3236_1_372 ec85815_3236_1_365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1326 P C f (ec85815_3236_1_1345 P C f)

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
theorem ec27420_2864_1_548 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512

omit hy in
theorem ec27420_2864_1_550 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513

omit hy in
theorem ec27420_2864_1_558 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_547 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_547 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27420_2864_1_547

omit hy in
theorem ec27420_2864_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_78 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P)

omit hy in
theorem ec27420_2864_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_78 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P)

omit hy in
theorem ec27420_2864_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_566 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_566 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_2864_1_566 P)

omit hy in
theorem ec27420_2864_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_566 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_566 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_2864_1_566 P)

omit hy in
theorem ec27420_2864_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_566 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_566 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_566 P)

omit hy in
theorem ec27420_2864_1_580 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_575 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27420_2864_1_575

omit hy in
theorem ec27420_2864_1_581 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_2864_1_575

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


