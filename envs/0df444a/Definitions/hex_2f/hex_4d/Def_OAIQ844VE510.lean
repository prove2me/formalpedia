-- Prove2me | Definitions.hex_2f.hex_4d.Def_OAIQ844VE510
-- name    : OAIQ844VE510
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:08:30.30494+00:00
-- url     : https://prove2.me/theorems/2f4da153-cc3f-563b-8047-67c6a03c2d65
-- title:
--   Definitions bundle OAIQ844VE510 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 133 declarations of OpenAI's Lean: 2 definitions and 131 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_271`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE502`, `OAIQ844VE503`, `OAIQ844VE504` and `OAIQ844VE506` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE517` and `OAIQ844VE518`.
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
import Definitions.hex_19.hex_fd.Def_OAIQ844VE502
import Definitions.hex_8f.hex_4f.Def_OAIQ844VE503
import Definitions.hex_46.hex_78.Def_OAIQ844VE504
import Definitions.hex_a0.hex_09.Def_OAIQ844VE506

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_5068_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_144 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_141 (ec85815_5068_1_144 f) (ec85815_5068_1_354 P f) (ec85815_5068_1_383 P f)

omit hf hc in
theorem ec85815_5068_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_133 ec85815_5068_1_109 (ec85815_5068_1_353 P f) (ec85815_5068_1_385 P f)

omit hf hc in
theorem ec85815_5068_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) ec85815_5068_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_133 ec85815_5068_1_109 (ec85815_5068_1_353 P f) (ec85815_5068_1_385 P f)

omit hf hc in
theorem ec85815_5068_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_40 P) ec85815_5068_1_215 → @LE.le.{0} Real Real.instLE ec85815_5068_1_109 (ec85815_5068_1_40 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_229 ec85815_5068_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_374 P f ec85815_5068_1_109 (ec85815_5068_1_40 P) ec85815_5068_1_229 ec85815_5068_1_215 (ec85815_5068_1_388 P f)

omit hf hc in
theorem ec85815_5068_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_95 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_129 (ec85815_5068_1_95 P) (ec85815_5068_1_352 P f) (ec85815_5068_1_389 P f)

omit hf hc in
theorem ec85815_5068_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_5068_1_19 P)) ec85815_5068_1_171 → @Eq.{1} Real (ec85815_5068_1_95 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_5068_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_225 ec85815_5068_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_375 P f (ec85815_5068_1_95 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_5068_1_19 P)) ec85815_5068_1_225 ec85815_5068_1_171 (ec85815_5068_1_392 P f)

omit hf hc in
theorem ec85815_5068_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_128 ec85815_5068_1_17 (ec85815_5068_1_351 P f) (ec85815_5068_1_394 P f)

omit hf hc in
theorem ec85815_5068_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) ec85815_5068_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_128 ec85815_5068_1_17 (ec85815_5068_1_351 P f) (ec85815_5068_1_394 P f)

omit hf hc in
theorem ec85815_5068_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5068_1_17) (Nat.mul (nat_lit 256) ec85815_5068_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_368 P f ec85815_5068_1_17 ec85815_5068_1_223 (nat_lit 256) (ec85815_5068_1_399 P f)

omit hf hc in
theorem ec85815_5068_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5068_1_17)) (Nat.mul (nat_lit 6) ec85815_5068_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_371 P f ec85815_5068_1_17 ec85815_5068_1_222 (nat_lit 6) (ec85815_5068_1_398 P f)

omit hf hc in
theorem ec85815_5068_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_126 ec85815_5068_1_13 (ec85815_5068_1_349 P f) (ec85815_5068_1_397 P f)

omit hf hc in
theorem ec85815_5068_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) ec85815_5068_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_126 ec85815_5068_1_13 (ec85815_5068_1_349 P f) (ec85815_5068_1_397 P f)

omit hf hc in
theorem ec85815_5068_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) ec85815_5068_1_14 ec85815_5068_1_156 → @Eq.{1} Real ec85815_5068_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5068_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_227 ec85815_5068_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5068_1_17) ec85815_5068_1_14 ec85815_5068_1_227 ec85815_5068_1_156 (ec85815_5068_1_402 P f)

omit hf hc in
theorem ec85815_5068_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_5068_1_109 ec85815_5068_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_233 ec85815_5068_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f ec85815_5068_1_12 ec85815_5068_1_109 ec85815_5068_1_233 ec85815_5068_1_230 (ec85815_5068_1_364 P f ec85815_5068_1_146 ec85815_5068_1_12 (ec85815_5068_1_356 P f) (ec85815_5068_1_382 P f)) (ec85815_5068_1_390 P f)

omit hf hc in
theorem ec85815_5068_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_233 ec85815_5068_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_407 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_5068_1_106 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_5068_1_96)

omit hf hc in
theorem ec85815_5068_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_13)) ec85815_5068_1_219 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_378 P f ec85815_5068_1_13 ec85815_5068_1_219 (ec85815_5068_1_405 P f)

omit hf hc in
theorem ec85815_5068_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5068_1_13)) (Nat.mul (nat_lit 6) ec85815_5068_1_217) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_371 P f ec85815_5068_1_13 ec85815_5068_1_217 (nat_lit 6) (ec85815_5068_1_403 P f)

omit hf hc in
theorem ec85815_5068_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_124 (ec85815_5068_1_40 P) (ec85815_5068_1_347 P f) (ec85815_5068_1_404 P f)

omit hf hc in
theorem ec85815_5068_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 192937855999)) ec85815_5068_1_296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_296 Bool.false (nat_lit 192937855999) (ec85815_5068_1_408 P f)

omit hf hc in
theorem ec85815_5068_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_14) ec85815_5068_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_35 ec85815_5068_1_14)) (Nat.add ec85815_5068_1_221 ec85815_5068_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_376 P f ec85815_5068_1_35 ec85815_5068_1_14 ec85815_5068_1_221 ec85815_5068_1_157 (ec85815_5068_1_410 P f)

omit hf hc in
theorem ec85815_5068_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) ec85815_5068_1_16 ec85815_5068_1_236 → @Eq.{1} Real ec85815_5068_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_219 ec85815_5068_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_13) ec85815_5068_1_16 ec85815_5068_1_219 ec85815_5068_1_236 (ec85815_5068_1_409 P f)

omit hf hc in
theorem ec85815_5068_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_121 (ec85815_5068_1_105 P) (ec85815_5068_1_345 P f) (ec85815_5068_1_414 P f)

omit hf hc in
theorem ec85815_5068_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_5068_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_219 ec85815_5068_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_418 P f (ec85815_5068_1_367 P f ec85815_5068_1_148 ec85815_5068_1_16 (ec85815_5068_1_360 P f) (ec85815_5068_1_365 P f))

omit hf hc in
theorem ec85815_5068_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_219 ec85815_5068_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_428 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2))

omit hf hc in
theorem ec85815_5068_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_294 Bool.false (nat_lit 12799) (ec85815_5068_1_429 P f)

omit hf hc in
theorem ec85815_5068_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_122 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_113 (ec85815_5068_1_122 P) (ec85815_5068_1_340 P f) (ec85815_5068_1_433 P f)

omit hf hc in
theorem ec85815_5068_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE ec85815_5068_1_109 (ec85815_5068_1_40 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_229 ec85815_5068_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_391 P f (ec85815_5068_1_412 P f)

omit hf hc in
theorem ec85815_5068_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_229 ec85815_5068_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_447 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_5068_1_106 (ec85815_5068_1_24 P) (ec85815_5068_1_110 P) ec85815_5068_1_355)

omit hf hc in
theorem ec85815_5068_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5068_1_5 f))) (Nat.mul (nat_lit 4) ec85815_5068_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_371 P f (ec85815_5068_1_5 f) ec85815_5068_1_192 (nat_lit 4) (ec85815_5068_1_450 P f)

omit hf hc in
theorem ec85815_5068_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_107 P) ec85815_5068_1_172 → @LE.le.{0} Real Real.instLE (ec85815_5068_1_5 f) (ec85815_5068_1_107 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_192 ec85815_5068_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_374 P f (ec85815_5068_1_5 f) (ec85815_5068_1_107 P) ec85815_5068_1_192 ec85815_5068_1_172 (ec85815_5068_1_450 P f)

omit hf hc in
theorem ec85815_5068_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 192937855999)) ec85815_5068_1_291) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_291 Bool.false (nat_lit 192937855999) (ec85815_5068_1_453 P f)

omit hf hc in
theorem ec85815_5068_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_87 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_99 (ec85815_5068_1_87 f) (ec85815_5068_1_331 P f) (ec85815_5068_1_451 P f)

omit hf hc in
theorem ec85815_5068_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_87 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_99 (ec85815_5068_1_87 f) (ec85815_5068_1_331 P f) (ec85815_5068_1_451 P f)

omit hf hc in
theorem ec85815_5068_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_87 f) ec85815_5068_1_189 → @Eq.{1} Real (ec85815_5068_1_87 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5068_1_5 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_202 ec85815_5068_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5068_1_5 f)) (ec85815_5068_1_87 f) ec85815_5068_1_202 ec85815_5068_1_189 (ec85815_5068_1_455 P f)

omit hf hc in
theorem ec85815_5068_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_16) ec85815_5068_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_87 f) ec85815_5068_1_16)) (Nat.add ec85815_5068_1_191 ec85815_5068_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_376 P f (ec85815_5068_1_87 f) ec85815_5068_1_16 ec85815_5068_1_191 ec85815_5068_1_235 (ec85815_5068_1_458 P f)

omit hf hc in
theorem ec85815_5068_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_92 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_89 (ec85815_5068_1_92 P) (ec85815_5068_1_327 P f) (ec85815_5068_1_460 P f)

omit hf hc in
theorem ec85815_5068_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_89 (ec85815_5068_1_92 P) (ec85815_5068_1_327 P f) (ec85815_5068_1_460 P f)

omit hf hc in
theorem ec85815_5068_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5068_1_92 P))) (Nat.mul (nat_lit 65536) ec85815_5068_1_187) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_371 P f (ec85815_5068_1_92 P) ec85815_5068_1_187 (nat_lit 65536) (ec85815_5068_1_465 P f)

omit hf hc in
theorem ec85815_5068_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_80 (ec85815_5068_1_86 P) (ec85815_5068_1_326 P f) (ec85815_5068_1_464 P f)

omit hf hc in
theorem ec85815_5068_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_80 (ec85815_5068_1_86 P) (ec85815_5068_1_326 P f) (ec85815_5068_1_464 P f)

omit hf hc in
theorem ec85815_5068_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_86 P) ec85815_5068_1_48) ec85815_5068_1_247 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5068_1_92 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_86 P) ec85815_5068_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_190 ec85815_5068_1_247) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_369 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5068_1_92 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_86 P) ec85815_5068_1_48) ec85815_5068_1_190 ec85815_5068_1_247 (ec85815_5068_1_469 P f)

omit hf hc in
theorem ec85815_5068_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) ec85815_5068_1_48 ec85815_5068_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_86 P) ec85815_5068_1_48) (Nat.add ec85815_5068_1_186 ec85815_5068_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_373 P f (ec85815_5068_1_86 P) ec85815_5068_1_48 ec85815_5068_1_186 ec85815_5068_1_155 (ec85815_5068_1_470 P f)

omit hf hc in
theorem ec85815_5068_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_125 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_74 (ec85815_5068_1_125 P) (ec85815_5068_1_320 P f) (ec85815_5068_1_472 P f)

omit hf hc in
theorem ec85815_5068_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_87 f) ec85815_5068_1_16)) (Nat.add ec85815_5068_1_191 ec85815_5068_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_463 P f (ec85815_5068_1_364 P f ec85815_5068_1_148 ec85815_5068_1_16 (ec85815_5068_1_360 P f) (ec85815_5068_1_365 P f))

omit hf hc in
theorem ec85815_5068_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_122 P)) ec85815_5068_1_208 → @Eq.{1} Real (ec85815_5068_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_122 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_182 ec85815_5068_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_375 P f (ec85815_5068_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_122 P)) ec85815_5068_1_182 ec85815_5068_1_208 (ec85815_5068_1_477 P f)

omit hf hc in
theorem ec85815_5068_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_144 f) ec85815_5068_1_232 → @Eq.{1} Real (ec85815_5068_1_144 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_87 f) ec85815_5068_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_286 ec85815_5068_1_232) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_87 f) ec85815_5068_1_16) (ec85815_5068_1_144 f) ec85815_5068_1_286 ec85815_5068_1_232 (ec85815_5068_1_479 P f)

omit hf hc in
theorem ec85815_5068_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_97 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_61 (ec85815_5068_1_97 P) (ec85815_5068_1_220 P) (ec85815_5068_1_487 P f)

omit hf hc in
theorem ec85815_5068_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_61 (ec85815_5068_1_97 P) (ec85815_5068_1_220 P) (ec85815_5068_1_487 P f)

omit hf hc in
theorem ec85815_5068_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_107 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_55 (ec85815_5068_1_107 P) (ec85815_5068_1_164 P) (ec85815_5068_1_491 P f)

omit hf hc in
theorem ec85815_5068_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_107 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_55 (ec85815_5068_1_107 P) (ec85815_5068_1_164 P) (ec85815_5068_1_491 P f)

omit hf hc in
theorem ec85815_5068_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_86 P)) ec85815_5068_1_184 → @Eq.{1} Real (ec85815_5068_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_86 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_174 ec85815_5068_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_375 P f (ec85815_5068_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_86 P)) ec85815_5068_1_174 ec85815_5068_1_184 (ec85815_5068_1_492 P f)

omit hf hc in
theorem ec85815_5068_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_42 (ec85815_5068_1_19 P) ec85815_5068_1_137 (ec85815_5068_1_497 P f)

omit hf hc in
theorem ec85815_5068_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_97 P) ec85815_5068_1_173 → @Eq.{1} Real (ec85815_5068_1_107 P) (ec85815_5068_1_97 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_170 ec85815_5068_1_173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_375 P f (ec85815_5068_1_107 P) (ec85815_5068_1_97 P) ec85815_5068_1_170 ec85815_5068_1_173 (ec85815_5068_1_496 P f)

omit hf hc in
theorem ec85815_5068_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_26 ec85815_5068_1_90 ec85815_5068_1_88 (ec85815_5068_1_501 P f)

omit hf hc in
theorem ec85815_5068_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_5068_1_19 P))) (Nat.mul (nat_lit 230) ec85815_5068_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_371 P f (ec85815_5068_1_19 P) ec85815_5068_1_165 (nat_lit 230) (ec85815_5068_1_499 P f)

omit hf hc in
theorem ec85815_5068_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_5068_1_19 P)) (Nat.mul (nat_lit 7) ec85815_5068_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_368 P f (ec85815_5068_1_19 P) ec85815_5068_1_167 (nat_lit 7) (ec85815_5068_1_500 P f)

omit hf hc in
theorem ec85815_5068_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) ec85815_5068_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_3 ec85815_5068_1_14 ec85815_5068_1_62 (ec85815_5068_1_507 P f)

omit hf hc in
theorem ec85815_5068_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_3 ec85815_5068_1_14 ec85815_5068_1_62 (ec85815_5068_1_507 P f)

omit hf hc in
theorem ec85815_5068_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5068_1_90)) (Nat.mul (nat_lit 594) ec85815_5068_1_160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_371 P f ec85815_5068_1_90 ec85815_5068_1_160 (nat_lit 594) (ec85815_5068_1_505 P f)

omit hf hc in
theorem ec85815_5068_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_92 P) ec85815_5068_1_188 → @Eq.{1} Real (ec85815_5068_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_5068_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_169 ec85815_5068_1_188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_5068_1_19 P)) (ec85815_5068_1_92 P) ec85815_5068_1_169 ec85815_5068_1_188 (ec85815_5068_1_508 P f)

omit hf hc in
theorem ec85815_5068_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_144 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_87 f) ec85815_5068_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_286 ec85815_5068_1_232) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_485 P f (ec85815_5068_1_386 P f)

omit hf hc in
theorem ec85815_5068_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_286 ec85815_5068_1_232) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_518 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_5068_1_132 f) (ec85815_5068_1_75 f) Bool.false (nat_lit 1) (nat_lit 2) (ec85815_5068_1_177 f) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_5068_1_261 P f hf))

omit hf hc in
theorem ec85815_5068_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5068_1_17) ec85815_5068_1_228 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5068_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5068_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_168 ec85815_5068_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_374 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5068_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5068_1_17) ec85815_5068_1_168 ec85815_5068_1_228 (ec85815_5068_1_514 P f)

omit hf hc in
theorem ec85815_5068_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_314) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_377 P f ec85815_5068_1_314 Bool.false (nat_lit 12799) (ec85815_5068_1_519 P f hf)

omit hf hc in
theorem ec85815_5068_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5068_1_38) (Nat.mul (nat_lit 1048576) ec85815_5068_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_368 P f ec85815_5068_1_38 ec85815_5068_1_153 (nat_lit 1048576) (ec85815_5068_1_522 P f)

omit hf hc in
theorem ec85815_5068_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_95 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_5068_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_225 ec85815_5068_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_396 P f (ec85815_5068_1_509 P f)

omit hf hc in
theorem ec85815_5068_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_225 ec85815_5068_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_541 P f (ec85815_5068_1_28 P ec85815_5068_1_23 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_5068_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_274) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_274 Bool.false (nat_lit 12799) (ec85815_5068_1_542 P f)

omit hf hc in
theorem ec85815_5068_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_278 ec85815_5068_1_297) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_278 ec85815_5068_1_297 Bool.false Bool.false (ec85815_5068_1_543 P f)

omit hf hc in
theorem ec85815_5068_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_5068_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5068_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_227 ec85815_5068_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_406 P f (ec85815_5068_1_510 P f)

omit hf hc in
theorem ec85815_5068_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_227 ec85815_5068_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_550 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_5068_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5068_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5068_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_168 ec85815_5068_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_525 P f (ec85815_5068_1_401 P f)

omit hf hc in
theorem ec85815_5068_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_168 ec85815_5068_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_552 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hf hc in
theorem ec85815_5068_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_122 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_182 ec85815_5068_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_481 P f (ec85815_5068_1_437 P f)

omit hf hc in
theorem ec85815_5068_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_182 ec85815_5068_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_557 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_5068_1_119 P)).1

omit hf hc in
theorem ec85815_5068_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 192937855999)) ec85815_5068_1_265) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_265 Bool.false (nat_lit 192937855999) (ec85815_5068_1_551 P f)

omit hf hc in
theorem ec85815_5068_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 4521980949)) ec85815_5068_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_272 Bool.false (nat_lit 4521980949) (ec85815_5068_1_553 P f)

omit hf hc in
theorem ec85815_5068_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_35 ec85815_5068_1_14)) (Nat.add ec85815_5068_1_221 ec85815_5068_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_416 P f (ec85815_5068_1_512 P f)

omit hf hc in
theorem ec85815_5068_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_266 Bool.false (nat_lit 12799) (ec85815_5068_1_558 P f)

omit hf hc in
theorem ec85815_5068_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_87 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5068_1_5 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_202 ec85815_5068_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_462 P f (ec85815_5068_1_459 P f)

omit hf hc in
theorem ec85815_5068_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_271 ec85815_5068_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_271 ec85815_5068_1_293 Bool.false Bool.false (ec85815_5068_1_559 P f)

omit hf hc in
theorem ec85815_5068_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_202 ec85815_5068_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_565 P f (ec85815_5068_1_64 f).2.1

omit hf hc in
theorem ec85815_5068_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_275 ec85815_5068_1_324) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_275 ec85815_5068_1_324 Bool.false Bool.false (ec85815_5068_1_561 P f)

omit hf hc in
theorem ec85815_5068_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) ec85815_5068_1_12 ec85815_5068_1_234 → @Eq.{1} Real ec85815_5068_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_35 ec85815_5068_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_263 ec85815_5068_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_35 ec85815_5068_1_14) ec85815_5068_1_12 ec85815_5068_1_263 ec85815_5068_1_234 (ec85815_5068_1_562 P f)

omit hf hc in
theorem ec85815_5068_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_269) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_269 Bool.false (nat_lit 12799) (ec85815_5068_1_567 P f)

omit hf hc in
theorem ec85815_5068_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_273 ec85815_5068_1_270) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_273 ec85815_5068_1_270 Bool.false Bool.false (ec85815_5068_1_570 P f)

omit hf hc in
theorem ec85815_5068_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_5068_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_35 ec85815_5068_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_263 ec85815_5068_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_569 P f (ec85815_5068_1_367 P f ec85815_5068_1_146 ec85815_5068_1_12 (ec85815_5068_1_356 P f) (ec85815_5068_1_382 P f))

omit hf hc in
theorem ec85815_5068_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_263 ec85815_5068_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_573 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_5068_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 192937855999)) ec85815_5068_1_307) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_307 Bool.false (nat_lit 192937855999) (ec85815_5068_1_574 P f)

omit hf hc in
theorem ec85815_5068_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_5068_1_5 f) (ec85815_5068_1_107 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_192 ec85815_5068_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_456 P f (ec85815_5068_1_495 P f)

omit hf hc in
theorem ec85815_5068_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_192 ec85815_5068_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_576 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false f (ec85815_5068_1_102 P) (@And.right (@LE.le.{0} Real Real.instLE (ec85815_5068_1_117 P) f) (@LE.le.{0} Real Real.instLE f (ec85815_5068_1_102 P)) hf) (ec85815_5068_1_258 P f hf))

omit hf hc in
theorem ec85815_5068_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_310 ec85815_5068_1_295) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_310 ec85815_5068_1_295 Bool.false Bool.false (ec85815_5068_1_575 P f)

omit hf hc in
theorem ec85815_5068_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_259) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_377 P f ec85815_5068_1_259 Bool.false (nat_lit 12799) (ec85815_5068_1_577 P f hf)

omit hf hc in
theorem ec85815_5068_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_333 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_260 ec85815_5068_1_333) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_370 P f ec85815_5068_1_260 ec85815_5068_1_333 Bool.false Bool.true (ec85815_5068_1_579 P f hf)

omit hf hc in
theorem ec85815_5068_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_86 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_174 ec85815_5068_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_498 P f (ec85815_5068_1_471 P f)

omit hf hc in
theorem ec85815_5068_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_174 ec85815_5068_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_583 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec85815_5068_1_86 P))

omit hf hc in
theorem ec85815_5068_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_254) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_254 Bool.false (nat_lit 12799) (ec85815_5068_1_584 P f)

omit hf hc in
theorem ec85815_5068_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_278 ec85815_5068_1_297) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_546 P f (ec85815_5068_1_415 P f)

omit hf hc in
theorem ec85815_5068_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_5068_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_169 ec85815_5068_1_188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_517 P f (ec85815_5068_1_466 P f)

omit hf hc in
theorem ec85815_5068_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_169 ec85815_5068_1_188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_588 P f (ec85815_5068_1_28 P ec85815_5068_1_21 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_5068_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 838860799)) ec85815_5068_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_253 Bool.false (nat_lit 838860799) (ec85815_5068_1_589 P f)

omit hf hc in
theorem ec85815_5068_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_318 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_256 ec85815_5068_1_318) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_256 ec85815_5068_1_318 Bool.false Bool.false (ec85815_5068_1_591 P f)

omit hf hc in
theorem ec85815_5068_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_107 P) (ec85815_5068_1_97 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_170 ec85815_5068_1_173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_502 P f (ec85815_5068_1_493 P f)

omit hf hc in
theorem ec85815_5068_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_170 ec85815_5068_1_173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_594 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_5068_1_97 P)).2

omit hf hc in
theorem ec85815_5068_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_86 P) ec85815_5068_1_48) (Nat.add ec85815_5068_1_186 ec85815_5068_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_475 P f (ec85815_5068_1_529 P f)

omit hf hc in
theorem ec85815_5068_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_244 Bool.false (nat_lit 12799) (ec85815_5068_1_595 P f)

omit hf hc in
theorem ec85815_5068_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_248 ec85815_5068_1_257) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_248 ec85815_5068_1_257 Bool.false Bool.false (ec85815_5068_1_597 P f)

omit hf hc in
theorem ec85815_5068_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_271 ec85815_5068_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_566 P f (ec85815_5068_1_457 P f)

omit hf hc in
theorem ec85815_5068_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_310 ec85815_5068_1_295) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_578 P f (ec85815_5068_1_431 P f)

omit hf hc in
theorem ec85815_5068_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_321 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_328 ec85815_5068_1_321) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_328 ec85815_5068_1_321 Bool.false Bool.false (ec85815_5068_1_604 P f)

omit hf hc in
theorem ec85815_5068_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_179 ec85815_5068_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_602 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5068_1_140 P) (ec85815_5068_1_76 f)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f) (Nat.add ec85815_5068_1_66 ec85815_5068_1_79) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_181 P f) (nat_lit 0) (ec85815_5068_1_36 ec85815_5068_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_5068_1_251 P f)) (ec85815_5068_1_252 P f ec85815_5068_1_8 (ec85815_5068_1_181 P f) (ec85815_5068_1_147 P f) (ec85815_5068_1_250 P f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5068_1_251 P f) ec85815_5068_1_66 ec85815_5068_1_79 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5068_1_251 P f) ec85815_5068_1_53 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5068_1_251 P f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_131 P f) (nat_lit 0) ec85815_5068_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5068_1_251 P f)) (ec85815_5068_1_249 P f (nat_lit 1) (ec85815_5068_1_131 P f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_5068_1_325 P f)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5068_1_76 f) (ec85815_5068_1_91 P)).1 ((ec85815_5068_1_65 f).1 (ec85815_5068_1_258 P f hf)) (ec85815_5068_1_359 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5068_1_251 P f) (ec85815_5068_1_143 P f) (ec85815_5068_1_181 P f) ec85815_5068_1_57 ec85815_5068_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5068_1_251 P f) (ec85815_5068_1_131 P f) ec85815_5068_1_47 (nat_lit 10) (ec85815_5068_1_252 P f (nat_lit 1) (ec85815_5068_1_131 P f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_5068_1_325 P f))) (ec85815_5068_1_249 P f ec85815_5068_1_8 (ec85815_5068_1_181 P f) (ec85815_5068_1_147 P f) (ec85815_5068_1_250 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec85815_5068_1_76 f) (ec85815_5068_1_140 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_5068_1_91 P)) (ec85815_5068_1_181 P f) (ec85815_5068_1_143 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec85815_5068_1_104 f (ec85815_5068_1_140 P)) (ec85815_5068_1_181 P f) (ec85815_5068_1_206 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_5068_1_76 f) (ec85815_5068_1_140 P) (ec85815_5068_1_114 f) (ec85815_5068_1_162 P) (ec85815_5068_1_206 P f) (ec85815_5068_1_77 f) (ec85815_5068_1_142 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec85815_5068_1_140 P) (ec85815_5068_1_114 f) ec85815_5068_1_38 (ec85815_5068_1_114 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec85815_5068_1_114 f)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_5068_1_140 P) (ec85815_5068_1_76 f) (ec85815_5068_1_162 P) (ec85815_5068_1_114 f) (ec85815_5068_1_206 P f) (ec85815_5068_1_142 P) (ec85815_5068_1_77 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec85815_5068_1_140 P) ec85815_5068_1_38 (ec85815_5068_1_114 f) (ec85815_5068_1_114 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec85815_5068_1_114 f))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec85815_5068_1_76 f) (nat_lit 10) (ec85815_5068_1_91 P) (ec85815_5068_1_131 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec85815_5068_1_131 P f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5068_1_140 P) (ec85815_5068_1_91 P) Bool.false (nat_lit 10) (nat_lit 0) (ec85815_5068_1_134 P)))))))

omit hf hc in
theorem ec85815_5068_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_304) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_377 P f ec85815_5068_1_304 Bool.false (nat_lit 12799) (ec85815_5068_1_607 P f hf)

omit hf hc in
theorem ec85815_5068_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5068_1_92 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_86 P) ec85815_5068_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_190 ec85815_5068_1_247) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_474 P f (ec85815_5068_1_596 P f)

omit hf hc in
theorem ec85815_5068_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_190 ec85815_5068_1_247) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_613 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_5068_1_86 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_5068_1_4 P) ec85815_5068_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1)

omit hf hc in
theorem ec85815_5068_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_299) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_299 Bool.true (nat_lit 12799) (ec85815_5068_1_614 P f)

omit hf hc in
theorem ec85815_5068_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_300 ec85815_5068_1_315) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_300 ec85815_5068_1_315 Bool.true Bool.false (ec85815_5068_1_615 P f)

omit hf hc in
theorem ec85815_5068_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_273 ec85815_5068_1_270) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_572 P f (ec85815_5068_1_563 P f)

omit hf hc in
theorem ec85815_5068_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_275 ec85815_5068_1_324) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_568 P f (ec85815_5068_1_587 P f)

omit hf hc in
theorem ec85815_5068_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_335 ec85815_5068_1_344) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_335 ec85815_5068_1_344 Bool.false Bool.false (ec85815_5068_1_618 P f)

omit hf hc in
theorem ec85815_5068_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_248 ec85815_5068_1_257) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_598 P f (ec85815_5068_1_586 P f)

omit hf hc in
theorem ec85815_5068_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_311 ec85815_5068_1_316) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_311 ec85815_5068_1_316 Bool.false Bool.false (ec85815_5068_1_621 P f)

omit hf hc in
theorem ec85815_5068_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_300 ec85815_5068_1_315) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_616 P f (ec85815_5068_1_527 P f hf)

omit hf hc in
theorem ec85815_5068_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_308 ec85815_5068_1_305) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_592 P f (ec85815_5068_1_608 P f hf)

omit hf hc in
theorem ec85815_5068_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_328 ec85815_5068_1_321) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_605 P f (ec85815_5068_1_603 P f)

omit hf hc in
theorem ec85815_5068_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_260 ec85815_5068_1_333) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_581 P f hf (ec85815_5068_1_623 P f hf)

omit hf hc in
theorem ec85815_5068_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_339 ec85815_5068_1_346) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5068_1_370 P f ec85815_5068_1_339 ec85815_5068_1_346 Bool.true Bool.false (ec85815_5068_1_629 P f hf)

omit hf hc in
theorem ec85815_5068_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_311 ec85815_5068_1_316) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_622 P f (ec85815_5068_1_617 P f)

omit hf hc in
theorem ec85815_5068_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_335 ec85815_5068_1_344) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_619 P f (ec85815_5068_1_627 P f)

omit hf hc in
theorem ec85815_5068_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_379 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_361 ec85815_5068_1_379) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_361 ec85815_5068_1_379 Bool.false Bool.true (ec85815_5068_1_632 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_271 :
    Nat :=
  ec85815_5526_1_130 ec85815_5526_1_24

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
theorem ec27420_3653_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_201 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_200 ec27420_3653_1_201) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_200 ec27420_3653_1_201 Bool.false Bool.true (ec27420_3653_1_235 P ec27420_3653_1_198 Bool.false (nat_lit 98303999) (ec27420_3653_1_236 P ec27420_3653_1_71 (ec27420_3653_1_27 P) ec27420_3653_1_159 ec27420_3653_1_161 (ec27420_3653_1_234 P ec27420_3653_1_87 ec27420_3653_1_71 (ec27420_3653_1_225 P) (ec27420_3653_1_248 P)) (ec27420_3653_1_231 P ec27420_3653_1_91 (ec27420_3653_1_27 P) (ec27420_3653_1_227 P) (ec27420_3653_1_233 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec27420_3653_1_69 (ec27420_3653_1_17 P) (ec27420_3653_1_73 P) ec27420_3653_1_246)))

omit hy in
theorem ec27420_3653_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) ec27420_3653_1_32 ec27420_3653_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_3653_1_56 P) ec27420_3653_1_32) (Nat.add ec27420_3653_1_124 ec27420_3653_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_241 P (ec27420_3653_1_56 P) ec27420_3653_1_32 ec27420_3653_1_124 ec27420_3653_1_101 (ec27420_3653_1_294 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


