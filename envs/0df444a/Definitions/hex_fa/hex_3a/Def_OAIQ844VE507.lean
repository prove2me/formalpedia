-- Prove2me | Definitions.hex_fa.hex_3a.Def_OAIQ844VE507
-- name    : OAIQ844VE507
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:20:22.541594+00:00
-- url     : https://prove2.me/theorems/fa3aefdf-3a79-5e82-84f4-800ddfc62a9e
-- title:
--   Definitions bundle OAIQ844VE507 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 149 declarations of OpenAI's Lean: 24 definitions and 125 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_272`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_279`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_282`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_309`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_321`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_324`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_396`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_408`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_440`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_447`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_463`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_465`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_467`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_483`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_486`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_491`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_581`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_614`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_649`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE497`, `OAIQ844VE499`, `OAIQ844VE500` and `OAIQ844VE501` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE512`, `OAIQ844VE513`, `OAIQ844VE515` and `OAIQ844VE516`.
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
import Definitions.hex_c5.hex_4c.Def_OAIQ844VE497
import Definitions.hex_92.hex_c6.Def_OAIQ844VE499
import Definitions.hex_91.hex_41.Def_OAIQ844VE500
import Definitions.hex_d1.hex_ea.Def_OAIQ844VE501

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_4825_1_266 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_272 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_279 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_282 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_4825_1_272

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_287 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_309 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_311 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_321 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4825_1_311

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_324 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4825_1_309

omit hf hc in
theorem ec85815_4825_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4825_1_93 P).1 (ec85815_4825_1_71 P).1 (ec85815_4825_1_326 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_396 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_233

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_408 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_243

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_440 :
    Nat :=
  Nat.add ec85815_4825_1_272 ec85815_4825_1_279

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_447 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 77154780708863999)) ec85815_4825_1_440

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_460 :
    Nat :=
  Nat.add ec85815_4825_1_282 ec85815_4825_1_324

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_463 :
    Nat :=
  Nat.add ec85815_4825_1_321 ec85815_4825_1_287

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_465 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 301385862143999)) ec85815_4825_1_460

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_467 :
    Nat :=
  ec85815_4825_1_7 ec85815_4825_1_463

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_483 :
    Nat :=
  Nat.add ec85815_4825_1_266 ec85815_4825_1_408

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_486 :
    Nat :=
  ec85815_4825_1_7 ec85815_4825_1_483

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_491 :
    Nat :=
  Nat.add ec85815_4825_1_300 ec85815_4825_1_396

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_493 :
    Nat :=
  ec85815_4825_1_21 ec85815_4825_1_491

omit hf hc in
theorem ec85815_4825_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec85815_4825_1_169 P C).1 (ec85815_4825_1_391 P) (ec85815_4825_1_305 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_581 :
    Nat :=
  Nat.add ec85815_4825_1_467 ec85815_4825_1_465

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_614 :
    Nat :=
  Nat.add ec85815_4825_1_447 ec85815_4825_1_581

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_649 :
    Nat :=
  Nat.add ec85815_4825_1_608 ec85815_4825_1_620

omit hf hc in
theorem ec85815_4825_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_14 f)) ec85815_4825_1_423 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec85815_4825_1_14 f))) (Nat.mul n ec85815_4825_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_702 P C f (ec85815_4825_1_14 f) ec85815_4825_1_423

omit hf hc in
theorem ec85815_4825_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_137 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_275 (ec85815_4825_1_137 f) (ec85815_4825_1_684 P C f) (ec85815_4825_1_729 P C f)

omit hf hc in
theorem ec85815_4825_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) ec85815_4825_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_267 ec85815_4825_1_27 (ec85815_4825_1_683 P C f) (ec85815_4825_1_735 P C f)

omit hf hc in
theorem ec85815_4825_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_161 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_264 (ec85815_4825_1_161 f) (ec85815_4825_1_680 P C f) (ec85815_4825_1_751 P C f)

omit hf hc in
theorem ec85815_4825_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) ec85815_4825_1_27 ec85815_4825_1_445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_161 f) ec85815_4825_1_27) (Nat.add ec85815_4825_1_439 ec85815_4825_1_445) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_701 P C f (ec85815_4825_1_161 f) ec85815_4825_1_27 ec85815_4825_1_439 ec85815_4825_1_445 (ec85815_4825_1_762 P C f)

omit hf hc in
theorem ec85815_4825_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_163 (ec85815_4825_1_48 P) (ec85815_4825_1_595 P f) (ec85815_4825_1_783 P f)

omit hf hc in
theorem ec85815_4825_1_796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4825_1_48 P))) (Nat.mul (nat_lit 300) ec85815_4825_1_346) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f (ec85815_4825_1_48 P) ec85815_4825_1_346 (nat_lit 300) (ec85815_4825_1_787 P f)

omit hf hc in
theorem ec85815_4825_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_156 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_148 (ec85815_4825_1_156 P) (ec85815_4825_1_563 P f) (ec85815_4825_1_788 P f)

omit hf hc in
theorem ec85815_4825_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_156 P) ec85815_4825_1_340 → @Eq.{1} Real (ec85815_4825_1_156 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4825_1_48 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_357 ec85815_4825_1_340) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4825_1_48 P)) (ec85815_4825_1_156 P) ec85815_4825_1_357 ec85815_4825_1_340 (ec85815_4825_1_796 P f)

omit hf hc in
theorem ec85815_4825_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (ec85815_4825_1_192 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_129 (ec85815_4825_1_192 P) (ec85815_4825_1_542 P f) (ec85815_4825_1_799 P f)

omit hf hc in
theorem ec85815_4825_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_261 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_244 (ec85815_4825_1_261 f) (ec85815_4825_1_659 P C f) (ec85815_4825_1_794 P C f)

omit hf hc in
theorem ec85815_4825_1_816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_186 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_121 (ec85815_4825_1_186 P f) (ec85815_4825_1_488 P) (ec85815_4825_1_805 P f)

omit hf hc in
theorem ec85815_4825_1_822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) ec85815_4825_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_115 ec85815_4825_1_32 (ec85815_4825_1_466 P) (ec85815_4825_1_815 P f)

omit hf hc in
theorem ec85815_4825_1_823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_115 ec85815_4825_1_32 (ec85815_4825_1_466 P) (ec85815_4825_1_815 P f)

omit hf hc in
theorem ec85815_4825_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_192 P) ec85815_4825_1_329 → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_186 P f) (ec85815_4825_1_192 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_325 ec85815_4825_1_329) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_671 P f (ec85815_4825_1_186 P f) (ec85815_4825_1_192 P) ec85815_4825_1_325 ec85815_4825_1_329 (ec85815_4825_1_816 P f)

omit hf hc in
theorem ec85815_4825_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_161 f) ec85815_4825_1_27) ec85815_4825_1_556 → @Eq.{1} Real (ec85815_4825_1_261 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_161 f) ec85815_4825_1_27) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_431 ec85815_4825_1_556) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_700 P C f (ec85815_4825_1_261 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_161 f) ec85815_4825_1_27) ec85815_4825_1_431 ec85815_4825_1_556 (ec85815_4825_1_809 P C f)

omit hf hc in
theorem ec85815_4825_1_834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_14 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_237 (ec85815_4825_1_14 f) (ec85815_4825_1_656 P C f) (ec85815_4825_1_810 P C f)

omit hf hc in
theorem ec85815_4825_1_835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4825_1_32)) (Nat.mul (nat_lit 6) ec85815_4825_1_311) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f ec85815_4825_1_32 ec85815_4825_1_311 (nat_lit 6) (ec85815_4825_1_823 P f)

omit hf hc in
theorem ec85815_4825_1_836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4825_1_32) (Nat.mul (nat_lit 256) ec85815_4825_1_309) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_676 P f ec85815_4825_1_32 ec85815_4825_1_309 (nat_lit 256) (ec85815_4825_1_822 P f)

omit hf hc in
theorem ec85815_4825_1_843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_4825_1_300 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_4825_1_668 P f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4825_1_300 (ec85815_4825_1_838 P f)

omit hf hc in
theorem ec85815_4825_1_846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_31 ec85815_4825_1_287 → @Eq.{1} Real ec85815_4825_1_31 ec85815_4825_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_321 ec85815_4825_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f ec85815_4825_1_51 ec85815_4825_1_31 ec85815_4825_1_321 ec85815_4825_1_287 (ec85815_4825_1_835 P f)

omit hf hc in
theorem ec85815_4825_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4825_1_14 f))) (Nat.mul (nat_lit 5) ec85815_4825_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_710 P C f (nat_lit 5) (ec85815_4825_1_834 P C f)

omit hf hc in
theorem ec85815_4825_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) ec85815_4825_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_83 ec85815_4825_1_31 ec85815_4825_1_303 (ec85815_4825_1_847 P f)

omit hf hc in
theorem ec85815_4825_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (ec85815_4825_1_43 P) ec85815_4825_1_396 → @Eq.{1} Real (ec85815_4825_1_43 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_300 ec85815_4825_1_396) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_4825_1_43 P) ec85815_4825_1_300 ec85815_4825_1_396 (ec85815_4825_1_843 P f)

omit hf hc in
theorem ec85815_4825_1_869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_137 f) ec85815_4825_1_448 → @Eq.{1} Real (ec85815_4825_1_137 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4825_1_14 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_430 ec85815_4825_1_448) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_707 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4825_1_14 f)) (ec85815_4825_1_137 f) ec85815_4825_1_430 ec85815_4825_1_448 (ec85815_4825_1_852 P C f)

omit hf hc in
theorem ec85815_4825_1_871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) ec85815_4825_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_69 ec85815_4825_1_26 ec85815_4825_1_255 (ec85815_4825_1_857 P f)

omit hf hc in
theorem ec85815_4825_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_36 ec85815_4825_1_149 ec85815_4825_1_136 (ec85815_4825_1_872 P f)

omit hf hc in
theorem ec85815_4825_1_882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_161 f) ec85815_4825_1_27) (Nat.add ec85815_4825_1_439 ec85815_4825_1_445) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_771 P C f (ec85815_4825_1_750 P C f)

omit hf hc in
theorem ec85815_4825_1_887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) ec85815_4825_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_13 ec85815_4825_1_28 ec85815_4825_1_98 (ec85815_4825_1_878 P f)

omit hf hc in
theorem ec85815_4825_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_13 ec85815_4825_1_28 ec85815_4825_1_98 (ec85815_4825_1_878 P f)

omit hf hc in
theorem ec85815_4825_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4825_1_149)) (Nat.mul (nat_lit 594) ec85815_4825_1_272) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f ec85815_4825_1_149 ec85815_4825_1_272 (nat_lit 594) (ec85815_4825_1_880 P f)

omit hf hc in
theorem ec85815_4825_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_26 ec85815_4825_1_279 → @Eq.{1} Real ec85815_4825_1_26 ec85815_4825_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_272 ec85815_4825_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f ec85815_4825_1_149 ec85815_4825_1_26 ec85815_4825_1_272 ec85815_4825_1_279 (ec85815_4825_1_880 P f)

omit hf hc in
theorem ec85815_4825_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_181 ec85815_4825_1_408 → @Eq.{1} Real ec85815_4825_1_181 ec85815_4825_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_266 ec85815_4825_1_408) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f ec85815_4825_1_28 ec85815_4825_1_181 ec85815_4825_1_266 ec85815_4825_1_408 (ec85815_4825_1_888 P f)

omit hf hc in
theorem ec85815_4825_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_60 ec85815_4825_1_324 → @LE.le.{0} Real Real.instLE ec85815_4825_1_164 ec85815_4825_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_282 ec85815_4825_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_675 P f ec85815_4825_1_164 ec85815_4825_1_60 ec85815_4825_1_282 ec85815_4825_1_324 (ec85815_4825_1_891 P f)

omit hf hc in
theorem ec85815_4825_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_197 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_218 (ec85815_4825_1_197 P f) (ec85815_4825_1_643 P C f) (ec85815_4825_1_908 P C f)

omit hf hc in
theorem ec85815_4825_1_919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_197 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_218 (ec85815_4825_1_197 P f) (ec85815_4825_1_643 P C f) (ec85815_4825_1_908 P C f)

omit hf hc in
theorem ec85815_4825_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_43 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_300 ec85815_4825_1_396) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_860 P f (ec85815_4825_1_667 P f ec85815_4825_1_233 (ec85815_4825_1_43 P) (ec85815_4825_1_646 P f) (ec85815_4825_1_728 P f))

omit hf hc in
theorem ec85815_4825_1_923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_300 ec85815_4825_1_396) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_922 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit hf hc in
theorem ec85815_4825_1_924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_174 P f) ec85815_4825_1_549 → @Eq.{1} Real (ec85815_4825_1_197 P f) (ec85815_4825_1_174 P f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_411 ec85815_4825_1_549) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_700 P C f (ec85815_4825_1_197 P f) (ec85815_4825_1_174 P f) ec85815_4825_1_411 ec85815_4825_1_549 (ec85815_4825_1_917 P C f)

omit hf hc in
theorem ec85815_4825_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_4825_1_181 ec85815_4825_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_266 ec85815_4825_1_408) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_902 P f (ec85815_4825_1_667 P f ec85815_4825_1_243 ec85815_4825_1_181 (ec85815_4825_1_653 P f) (ec85815_4825_1_720 P f))

omit hf hc in
theorem ec85815_4825_1_927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_266 ec85815_4825_1_408) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_925 P f ec85815_4825_1_274

omit hf hc in
theorem ec85815_4825_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_301 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_211 (ec85815_4825_1_301 P C f) (ec85815_4825_1_638 P C f) (ec85815_4825_1_918 P C f)

omit hf hc in
theorem ec85815_4825_1_932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 1310719)) ec85815_4825_1_491) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_491 Bool.false (nat_lit 1310719) (ec85815_4825_1_923 P f)

omit hf hc in
theorem ec85815_4825_1_935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 12859130118143999)) ec85815_4825_1_483) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_483 Bool.false (nat_lit 12859130118143999) (ec85815_4825_1_927 P f)

omit hf hc in
theorem ec85815_4825_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_197 P f) ec85815_4825_1_413 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_301 P C f) (ec85815_4825_1_197 P f)) (Nat.add ec85815_4825_1_406 ec85815_4825_1_413) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_701 P C f (ec85815_4825_1_301 P C f) (ec85815_4825_1_197 P f) ec85815_4825_1_406 ec85815_4825_1_413 (ec85815_4825_1_929 P C f)

omit hf hc in
theorem ec85815_4825_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_417 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_196 (ec85815_4825_1_417 P C f) (ec85815_4825_1_625 P C f) (ec85815_4825_1_930 P C f)

omit hf hc in
theorem ec85815_4825_1_944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_137 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4825_1_14 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_430 ec85815_4825_1_448) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_869 P C f (ec85815_4825_1_737 P C f)

omit hf hc in
theorem ec85815_4825_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_430 ec85815_4825_1_448) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_944 P C f (ec85815_4825_1_101 f).2.1

omit hf hc in
theorem ec85815_4825_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_554) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_554 Bool.false (nat_lit 25599) (ec85815_4825_1_945 P C f)

omit hf hc in
theorem ec85815_4825_1_950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_61 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_182 (ec85815_4825_1_61 P C) (ec85815_4825_1_621 P C f) (ec85815_4825_1_942 P C f)

omit hf hc in
theorem ec85815_4825_1_952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_61 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_182 (ec85815_4825_1_61 P C) (ec85815_4825_1_621 P C f) (ec85815_4825_1_942 P C f)

omit hf hc in
theorem ec85815_4825_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_301 P C f) (ec85815_4825_1_197 P f)) ec85815_4825_1_533 → @Eq.{1} Real (ec85815_4825_1_417 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_301 P C f) (ec85815_4825_1_197 P f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_401 ec85815_4825_1_533) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_700 P C f (ec85815_4825_1_417 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_301 P C f) (ec85815_4825_1_197 P f)) ec85815_4825_1_401 ec85815_4825_1_533 (ec85815_4825_1_941 P C f)

omit hf hc in
theorem ec85815_4825_1_955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_138 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_175) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_175 (ec85815_4825_1_138 f) (ec85815_4825_1_616 P C f) (ec85815_4825_1_951 P C f)

omit hf hc in
theorem ec85815_4825_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_555 ec85815_4825_1_615) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_555 ec85815_4825_1_615 Bool.false Bool.false (ec85815_4825_1_949 P C f)

omit hf hc in
theorem ec85815_4825_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_4825_1_156 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4825_1_48 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_357 ec85815_4825_1_340) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_801 P f (ec85815_4825_1_797 P f)

omit hf hc in
theorem ec85815_4825_1_960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_357 ec85815_4825_1_340) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_959 P f (ec85815_4825_1_47 P ec85815_4825_1_37 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_4825_1_961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_61 P C)) ec85815_4825_1_398 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_138 f) (ec85815_4825_1_61 P C))) (Nat.add ec85815_4825_1_388 ec85815_4825_1_398) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_703 P C f (ec85815_4825_1_138 f) (ec85815_4825_1_61 P C) ec85815_4825_1_388 ec85815_4825_1_398 (ec85815_4825_1_955 P C f)

omit hf hc in
theorem ec85815_4825_1_962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 42863767060479)) ec85815_4825_1_484) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_484 Bool.false (nat_lit 42863767060479) (ec85815_4825_1_960 P f)

omit hf hc in
theorem ec85815_4825_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_213 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_167 (ec85815_4825_1_213 P C f) (ec85815_4825_1_601 P C) (ec85815_4825_1_956 P C f)

omit hf hc in
theorem ec85815_4825_1_971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_77 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_146 (ec85815_4825_1_77 P C) (ec85815_4825_1_593 P C) (ec85815_4825_1_964 P C f)

omit hf hc in
theorem ec85815_4825_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_4825_1_186 P f) (ec85815_4825_1_192 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_325 ec85815_4825_1_329) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_825 P f (ec85815_4825_1_807 P f)

omit hf hc in
theorem ec85815_4825_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_123 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_135 (ec85815_4825_1_123 P) (ec85815_4825_1_565 P C) (ec85815_4825_1_970 P C f)

omit hf hc in
theorem ec85815_4825_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_77 P C)) ec85815_4825_1_373 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_123 P) (ec85815_4825_1_77 P C))) (Nat.add ec85815_4825_1_372 ec85815_4825_1_373) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_703 P C f (ec85815_4825_1_123 P) (ec85815_4825_1_77 P C) ec85815_4825_1_372 ec85815_4825_1_373 (ec85815_4825_1_976 P C f)

omit hf hc in
theorem ec85815_4825_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_210 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_120 (ec85815_4825_1_210 P C) (ec85815_4825_1_543 P) (ec85815_4825_1_975 P C f)

omit hf hc in
theorem ec85815_4825_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_210 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_120 (ec85815_4825_1_210 P C) (ec85815_4825_1_543 P) (ec85815_4825_1_975 P C f)

omit hf hc in
theorem ec85815_4825_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_61 P C) ec85815_4825_1_397 → @LE.le.{0} Real Real.instLE (ec85815_4825_1_210 P C) (ec85815_4825_1_61 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_365 ec85815_4825_1_397) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_704 P C f (ec85815_4825_1_210 P C) (ec85815_4825_1_61 P C) ec85815_4825_1_365 ec85815_4825_1_397 (ec85815_4825_1_983 P C f)

omit hf hc in
theorem ec85815_4825_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_4825_1_31 ec85815_4825_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_321 ec85815_4825_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_846 P f (ec85815_4825_1_859 P f)

omit hf hc in
theorem ec85815_4825_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_321 ec85815_4825_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1003 P f ec85815_4825_1_76

omit hf hc in
theorem ec85815_4825_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_94 (ec85815_4825_1_420 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_94 (ec85815_4825_1_6 P) (ec85815_4825_1_420 P) (ec85815_4825_1_999 P C f)

omit hf hc in
theorem ec85815_4825_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_261 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_161 f) ec85815_4825_1_27) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_431 ec85815_4825_1_556) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_830 P C f (ec85815_4825_1_882 P C f)

omit hf hc in
theorem ec85815_4825_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 12859130118143999)) ec85815_4825_1_463) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_463 Bool.false (nat_lit 12859130118143999) (ec85815_4825_1_1004 P f)

omit hf hc in
theorem ec85815_4825_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_78 ec85815_4825_1_378 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_78 (ec85815_4825_1_34 P) ec85815_4825_1_378 (ec85815_4825_1_1008 P C f)

omit hf hc in
theorem ec85815_4825_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_467 ec85815_4825_1_465) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_467 ec85815_4825_1_465 Bool.false Bool.false (ec85815_4825_1_1012 P f)

omit hf hc in
theorem ec85815_4825_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE ec85815_4825_1_164 ec85815_4825_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_282 ec85815_4825_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_903 P f (ec85815_4825_1_836 P f)

omit hf hc in
theorem ec85815_4825_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_282 ec85815_4825_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1021 P f ec85815_4825_1_107

omit hf hc in
theorem ec85815_4825_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_64 ec85815_4825_1_256 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_64 ec85815_4825_1_177 ec85815_4825_1_256 (ec85815_4825_1_1017 P C f)

omit hf hc in
theorem ec85815_4825_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 301385862143999)) ec85815_4825_1_460) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_460 Bool.false (nat_lit 301385862143999) (ec85815_4825_1_1022 P f)

omit hf hc in
theorem ec85815_4825_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) ec85815_4825_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_42 ec85815_4825_1_149 ec85815_4825_1_140 (ec85815_4825_1_1023 P C f)

omit hf hc in
theorem ec85815_4825_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_42 ec85815_4825_1_140 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_42 ec85815_4825_1_149 ec85815_4825_1_140 (ec85815_4825_1_1023 P C f)

omit hf hc in
theorem ec85815_4825_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_4825_1_26 ec85815_4825_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_272 ec85815_4825_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_892 P f (ec85815_4825_1_871 P f)

omit hf hc in
theorem ec85815_4825_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_272 ec85815_4825_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1035 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_4825_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 77154780708863999)) ec85815_4825_1_440) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_440 Bool.false (nat_lit 77154780708863999) (ec85815_4825_1_1036 P f)

omit hf hc in
theorem ec85815_4825_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) ec85815_4825_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_8 ec85815_4825_1_32 ec85815_4825_1_92 (ec85815_4825_1_1032 P C f)

omit hf hc in
theorem ec85815_4825_1_1046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_581 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_447 ec85815_4825_1_581) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_447 ec85815_4825_1_581 Bool.false Bool.false (ec85815_4825_1_1039 P f)

omit hf hc in
theorem ec85815_4825_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4825_1_32) (Nat.mul (nat_lit 3) ec85815_4825_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_706 P C f ec85815_4825_1_32 ec85815_4825_1_306 (nat_lit 3) (ec85815_4825_1_1040 P C f)

omit hf hc in
theorem ec85815_4825_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_4825_1_26 ec85815_4825_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_453 ec85815_4825_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_700 P C f ec85815_4825_1_26 ec85815_4825_1_149 ec85815_4825_1_453 ec85815_4825_1_318 (ec85815_4825_1_695 P C f ec85815_4825_1_280 ec85815_4825_1_26 (ec85815_4825_1_686 P C f) (ec85815_4825_1_726 P C f)) (ec85815_4825_1_1030 P C f)

omit hf hc in
theorem ec85815_4825_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_453 ec85815_4825_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1063 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_4825_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_4825_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4825_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_456 ec85815_4825_1_319) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_700 P C f ec85815_4825_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4825_1_32) ec85815_4825_1_456 ec85815_4825_1_319 (ec85815_4825_1_695 P C f ec85815_4825_1_286 ec85815_4825_1_30 (ec85815_4825_1_690 P C f) (ec85815_4825_1_693 P C f)) (ec85815_4825_1_1049 P C f)

omit hf hc in
theorem ec85815_4825_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_456 ec85815_4825_1_319) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1065 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4825_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 76799)) ec85815_4825_1_528) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_528 Bool.false (nat_lit 76799) (ec85815_4825_1_1064 P C f)

omit hf hc in
theorem ec85815_4825_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_531) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_531 Bool.false (nat_lit 25599) (ec85815_4825_1_1066 P C f)

omit hf hc in
theorem ec85815_4825_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_536 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_532 ec85815_4825_1_536) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_532 ec85815_4825_1_536 Bool.false Bool.false (ec85815_4825_1_1068 P C f)

omit hf hc in
theorem ec85815_4825_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_301 P C f) (ec85815_4825_1_197 P f)) (Nat.add ec85815_4825_1_406 ec85815_4825_1_413) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_938 P C f (ec85815_4825_1_919 P C f)

omit hf hc in
theorem ec85815_4825_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_138 f) (ec85815_4825_1_61 P C))) (Nat.add ec85815_4825_1_388 ec85815_4825_1_398) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_961 P C f (ec85815_4825_1_950 P C f)

omit hf hc in
theorem ec85815_4825_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_213 P C f) ec85815_4825_1_382 → @Eq.{1} Real (ec85815_4825_1_213 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_138 f) (ec85815_4825_1_61 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_517 ec85815_4825_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_707 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_138 f) (ec85815_4825_1_61 P C)) (ec85815_4825_1_213 P C f) ec85815_4825_1_517 ec85815_4825_1_382 (ec85815_4825_1_1088 P C f)

omit hf hc in
theorem ec85815_4825_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_4825_1_210 P C) (ec85815_4825_1_61 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_365 ec85815_4825_1_397) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_994 P C f (ec85815_4825_1_952 P C f)

omit hf hc in
theorem ec85815_4825_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_365 ec85815_4825_1_397) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1102 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4825_1_194 P C) (ec85815_4825_1_49 P C) (ec85815_4825_1_15 P C) (ec85815_4825_1_514 P C))

omit hf hc in
theorem ec85815_4825_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_502) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_502 Bool.false (nat_lit 25599) (ec85815_4825_1_1103 P C f)

omit hf hc in
theorem ec85815_4825_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_123 P) (ec85815_4825_1_77 P C))) (Nat.add ec85815_4825_1_372 ec85815_4825_1_373) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_981 P C f (ec85815_4825_1_971 P C f)

omit hf hc in
theorem ec85815_4825_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_635 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_508 ec85815_4825_1_635) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_508 ec85815_4825_1_635 Bool.false Bool.false (ec85815_4825_1_1104 P C f)

omit hf hc in
theorem ec85815_4825_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_210 P C) ec85815_4825_1_366 → @Eq.{1} Real (ec85815_4825_1_210 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_123 P) (ec85815_4825_1_77 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_500 ec85815_4825_1_366) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_707 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_123 P) (ec85815_4825_1_77 P C)) (ec85815_4825_1_210 P C) ec85815_4825_1_500 ec85815_4825_1_366 (ec85815_4825_1_1109 P C f)

omit hf hc in
theorem ec85815_4825_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_417 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_301 P C f) (ec85815_4825_1_197 P f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_401 ec85815_4825_1_533) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_953 P C f (ec85815_4825_1_1077 P C f)

omit hf hc in
theorem ec85815_4825_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_467 ec85815_4825_1_465) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1018 P f (ec85815_4825_1_1028 P f)

omit hf hc in
theorem ec85815_4825_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_213 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_138 f) (ec85815_4825_1_61 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_517 ec85815_4825_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1095 P C f (ec85815_4825_1_963 P C f)

omit hf hc in
theorem ec85815_4825_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_532 ec85815_4825_1_536) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1073 P C f (ec85815_4825_1_1069 P C f)

omit hf hc in
theorem ec85815_4825_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_210 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_123 P) (ec85815_4825_1_77 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_500 ec85815_4825_1_366) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1112 P C f (ec85815_4825_1_984 P C f)

omit hf hc in
theorem ec85815_4825_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_500 ec85815_4825_1_366) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1166 P C f ((ec85815_4825_1_169 P C).2.2.2.2.2.2.2.2.2.2.1 (ec85815_4825_1_514 P C))

omit hf hc in
theorem ec85815_4825_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_561) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_561 Bool.false (nat_lit 25599) (ec85815_4825_1_1167 P C f)

omit hf hc in
theorem ec85815_4825_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_562 ec85815_4825_1_607) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_562 ec85815_4825_1_607 Bool.false Bool.false (ec85815_4825_1_1168 P C f)

omit hf hc in
theorem ec85815_4825_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_447 ec85815_4825_1_581) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1046 P f (ec85815_4825_1_1129 P f)

omit hf hc in
theorem ec85815_4825_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_555 ec85815_4825_1_615) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_958 P C f (ec85815_4825_1_1165 P C f)

omit hf hc in
theorem ec85815_4825_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_658 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_640 ec85815_4825_1_658) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_640 ec85815_4825_1_658 Bool.false Bool.false (ec85815_4825_1_1173 P C f)

omit hf hc in
theorem ec85815_4825_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f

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
theorem ec27420_3653_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (ec27420_3653_1_60 P) ec27420_3653_1_134 → @Eq.{1} Real (ec27420_3653_1_60 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec27420_3653_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_143 ec27420_3653_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec27420_3653_1_14 P)) (ec27420_3653_1_60 P) ec27420_3653_1_143 ec27420_3653_1_134 (ec27420_3653_1_272 P)

omit hy in
theorem ec27420_3653_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) ec27420_3653_1_12 ec27420_3653_1_122 → @Eq.{1} Real ec27420_3653_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec27420_3653_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_132 ec27420_3653_1_122) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec27420_3653_1_10) ec27420_3653_1_12 ec27420_3653_1_132 ec27420_3653_1_122 (ec27420_3653_1_290 P)

omit hy in
theorem ec27420_3653_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_3653_1_86 P) (ec27420_3653_1_77 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_154 ec27420_3653_1_145) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P (ec27420_3653_1_77 P) (ec27420_3653_1_86 P) ec27420_3653_1_154 ec27420_3653_1_145 (ec27420_3653_1_234 P ec27420_3653_1_76 (ec27420_3653_1_77 P) (ec27420_3653_1_222 P) (ec27420_3653_1_250 P)) (ec27420_3653_1_261 P)

omit hy in
theorem ec27420_3653_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_154 ec27420_3653_1_145) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_306 P (ec27420_3653_1_81 P).2

omit hy in
theorem ec27420_3653_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_3653_1_10) ec27420_3653_1_131 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27420_3653_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_3653_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_115 ec27420_3653_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_236 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27420_3653_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_3653_1_10) ec27420_3653_1_115 ec27420_3653_1_131 (ec27420_3653_1_318 P)

omit hy in
theorem ec27420_3653_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_3653_1_60 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec27420_3653_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_143 ec27420_3653_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_276 P (ec27420_3653_1_275 P)

omit hy in
theorem ec27420_3653_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec27420_3653_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec27420_3653_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_132 ec27420_3653_1_122) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_296 P (ec27420_3653_1_298 P)

omit hy in
theorem ec27420_3653_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_132 ec27420_3653_1_122) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_354 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hy in
theorem ec27420_3653_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ (nat_lit 98303999)) ec27420_3653_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_235 P ec27420_3653_1_172 Bool.false (nat_lit 98303999) (ec27420_3653_1_355 P)

omit hy in
theorem ec27420_3653_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_173 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_175 ec27420_3653_1_173) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_175 ec27420_3653_1_173 Bool.false Bool.false (ec27420_3653_1_358 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


