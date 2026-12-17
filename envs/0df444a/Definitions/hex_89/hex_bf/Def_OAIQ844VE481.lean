-- Prove2me | Definitions.hex_89.hex_bf.Def_OAIQ844VE481
-- name    : OAIQ844VE481
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:43:33.066718+00:00
-- url     : https://prove2.me/theorems/89bfe543-c853-5cd3-85c2-e08433d7211e
-- title:
--   Definitions bundle OAIQ844VE481 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 209 declarations of OpenAI's Lean: 109 definitions and 100 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_232`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_239` and 69 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE472`, `OAIQ844VE473`, `OAIQ844VE474`, `OAIQ844VE475` and `OAIQ844VE476` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE485`.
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
import Definitions.hex_40.hex_2d.Def_OAIQ844VE472
import Definitions.hex_dd.hex_09.Def_OAIQ844VE473
import Definitions.hex_74.hex_0b.Def_OAIQ844VE474
import Definitions.hex_41.hex_c1.Def_OAIQ844VE475
import Definitions.hex_a8.hex_c6.Def_OAIQ844VE476

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_4058_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_14 f) ec85815_4058_1_195 → @LE.le.{0} Real Real.instLE (ec85815_4058_1_153 P) (ec85815_4058_1_14 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_231 ec85815_4058_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_358 P f m (ec85815_4058_1_153 P) (ec85815_4058_1_14 f) ec85815_4058_1_231 ec85815_4058_1_195 (ec85815_4058_1_375 P f m)

omit hf hc in
theorem ec85815_4058_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 3) ec85815_4058_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_357 P f m (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4058_1_202 (nat_lit 3) (ec85815_4058_1_422 P f m)

omit hf hc in
theorem ec85815_4058_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_134 P) ec85815_4058_1_181 → @Eq.{1} Real (ec85815_4058_1_134 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_206 ec85815_4058_1_181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_4058_1_134 P) ec85815_4058_1_206 ec85815_4058_1_181 (ec85815_4058_1_424 P f m)

omit hf hc in
theorem ec85815_4058_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4058_1_14 f))) (Nat.mul (nat_lit 10) ec85815_4058_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_357 P f m (ec85815_4058_1_14 f) ec85815_4058_1_196 (nat_lit 10) (ec85815_4058_1_436 P f m)

omit hf hc in
theorem ec85815_4058_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_113 f) ec85815_4058_1_194 → @Eq.{1} Real (ec85815_4058_1_113 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4058_1_14 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_198 ec85815_4058_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4058_1_14 f)) (ec85815_4058_1_113 f) ec85815_4058_1_198 ec85815_4058_1_194 (ec85815_4058_1_438 P f m)

omit hf hc in
theorem ec85815_4058_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_113 f)) ec85815_4058_1_193 → @Eq.{1} Real (ec85815_4058_1_124 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_113 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_190 ec85815_4058_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_360 P f m (ec85815_4058_1_124 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_113 f)) ec85815_4058_1_190 ec85815_4058_1_193 (ec85815_4058_1_443 P f m)

omit hf hc in
theorem ec85815_4058_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4058_1_148 P)) ec85815_4058_1_239 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4058_1_148 P)) (ec85815_4058_1_40 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_189 ec85815_4058_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (ec85815_4058_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4058_1_148 P)) ec85815_4058_1_189 ec85815_4058_1_239 (ec85815_4058_1_447 P f m)

omit hf hc in
theorem ec85815_4058_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 838860799)) ec85815_4058_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_292 Bool.false (nat_lit 838860799) (ec85815_4058_1_456 P f m)

omit hf hc in
theorem ec85815_4058_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_141 P) ec85815_4058_1_178 → @Eq.{1} Real (ec85815_4058_1_141 P) (ec85815_4058_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_182 ec85815_4058_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (ec85815_4058_1_134 P) (ec85815_4058_1_141 P) ec85815_4058_1_182 ec85815_4058_1_178 (ec85815_4058_1_459 P f m)

omit hf hc in
theorem ec85815_4058_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_294 ec85815_4058_1_297) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_294 ec85815_4058_1_297 Bool.false Bool.false (ec85815_4058_1_465 P f m)

omit hf hc in
theorem ec85815_4058_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_53 m) ec85815_4058_1_209 → @LT.lt.{0} Real Real.instLT (ec85815_4058_1_141 P) (ec85815_4058_1_53 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_180 ec85815_4058_1_209) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_355 P f m (ec85815_4058_1_141 P) (ec85815_4058_1_53 m) ec85815_4058_1_180 ec85815_4058_1_209 (ec85815_4058_1_467 P f m)

omit hf hc in
theorem ec85815_4058_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4058_1_57)) (Nat.mul (nat_lit 69) ec85815_4058_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_357 P f m ec85815_4058_1_57 ec85815_4058_1_173 (nat_lit 69) (ec85815_4058_1_473 P f m)

omit hf hc in
theorem ec85815_4058_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4058_1_116) ec85815_4058_1_187 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4058_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4058_1_116) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_177 ec85815_4058_1_187) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_355 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4058_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4058_1_116) ec85815_4058_1_177 ec85815_4058_1_187 (ec85815_4058_1_477 P f m)

omit hf hc in
theorem ec85815_4058_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LE.le.{0} Real Real.instLE (ec85815_4058_1_153 P) (ec85815_4058_1_14 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_231 ec85815_4058_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_378 P f m (ec85815_4058_1_434 P f m)

omit hf hc in
theorem ec85815_4058_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_231 ec85815_4058_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_487 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4058_1_147 P) f (ec85815_4058_1_203 P f hf) (ec85815_4058_1_150 P))

omit hf hc in
theorem ec85815_4058_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_257 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_183 ec85815_4058_1_257) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_183 ec85815_4058_1_257 Bool.true Bool.true (ec85815_4058_1_483 P f m)

omit hf hc in
theorem ec85815_4058_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 127999)) ec85815_4058_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_282 Bool.false (nat_lit 127999) (ec85815_4058_1_488 P f m hf)

omit hf hc in
theorem ec85815_4058_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_295 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_287 ec85815_4058_1_295) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_287 ec85815_4058_1_295 Bool.false Bool.true (ec85815_4058_1_494 P f m hf)

omit hf hc in
theorem ec85815_4058_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4058_1_148 P)) (ec85815_4058_1_40 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_189 ec85815_4058_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_454 P f m (ec85815_4058_1_352 P f m (ec85815_4058_1_148 P) ec85815_4058_1_237 (nat_lit 5) (ec85815_4058_1_351 P f m ec85815_4058_1_155 (ec85815_4058_1_148 P) (ec85815_4058_1_340 P f m) (ec85815_4058_1_369 P f m)))

omit hf hc in
theorem ec85815_4058_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_189 ec85815_4058_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_501 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4058_1_148 P) (ec85815_4058_1_40 P) Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_4058_1_40 P) ec85815_4058_1_119 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_4058_1_110 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))))

omit hf hc in
theorem ec85815_4058_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4058_1_280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_280 Bool.false (nat_lit 25599) (ec85815_4058_1_502 P f m)

omit hf hc in
theorem ec85815_4058_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_284 ec85815_4058_1_262) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_284 ec85815_4058_1_262 Bool.false Bool.false (ec85815_4058_1_506 P f m)

omit hf hc in
theorem ec85815_4058_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LT.lt.{0} Real Real.instLT (ec85815_4058_1_141 P) (ec85815_4058_1_53 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_180 ec85815_4058_1_209) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_475 P f m (ec85815_4058_1_405 P f m)

omit hf hc in
theorem ec85815_4058_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_294 ec85815_4058_1_297) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_472 P f m (ec85815_4058_1_414 P f m)

omit hf hc in
theorem ec85815_4058_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_113 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4058_1_14 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_198 ec85815_4058_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_442 P f m (ec85815_4058_1_440 P f m)

omit hf hc in
theorem ec85815_4058_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_198 ec85815_4058_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_522 P f m (ec85815_4058_1_90 f).2.1

omit hf hc in
theorem ec85815_4058_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4058_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_266 Bool.false (nat_lit 12799) (ec85815_4058_1_523 P f m)

omit hf hc in
theorem ec85815_4058_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_124 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4058_1_113 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_190 ec85815_4058_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_449 P f m (ec85815_4058_1_439 P f m)

omit hf hc in
theorem ec85815_4058_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_190 ec85815_4058_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_526 P f m (ec85815_4058_1_114 f).1

omit hf hc in
theorem ec85815_4058_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_134 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_206 ec85815_4058_1_181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_431 P f m (ec85815_4058_1_460 P f m)

omit hf hc in
theorem ec85815_4058_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_206 ec85815_4058_1_181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_528 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4058_1_134 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4058_1_107 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))))

omit hf hc in
theorem ec85815_4058_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_268 ec85815_4058_1_270) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_268 ec85815_4058_1_270 Bool.false Bool.false (ec85815_4058_1_524 P f m)

omit hf hc in
theorem ec85815_4058_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4058_1_260) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_260 Bool.false (nat_lit 12799) (ec85815_4058_1_527 P f m)

omit hf hc in
theorem ec85815_4058_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4058_1_261) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_261 Bool.false (nat_lit 12799) (ec85815_4058_1_529 P f m)

omit hf hc in
theorem ec85815_4058_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_265 ec85815_4058_1_311) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_265 ec85815_4058_1_311 Bool.false Bool.false (ec85815_4058_1_532 P f m)

omit hf hc in
theorem ec85815_4058_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_141 P) (ec85815_4058_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_182 ec85815_4058_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_469 P f m (ec85815_4058_1_468 P f m)

omit hf hc in
theorem ec85815_4058_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_182 ec85815_4058_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_537 P f m (ec85815_4058_1_137 P).2

omit hf hc in
theorem ec85815_4058_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4058_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_250 Bool.false (nat_lit 12799) (ec85815_4058_1_538 P f m)

omit hf hc in
theorem ec85815_4058_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4058_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4058_1_116) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_177 ec85815_4058_1_187) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_482 P f m (ec85815_4058_1_458 P f m)

omit hf hc in
theorem ec85815_4058_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_177 ec85815_4058_1_187) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_540 P f m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_4058_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_251 ec85815_4058_1_316) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_251 ec85815_4058_1_316 Bool.false Bool.false (ec85815_4058_1_539 P f m)

omit hf hc in
theorem ec85815_4058_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 50135039446)) ec85815_4058_1_256) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_256 Bool.true (nat_lit 50135039446) (ec85815_4058_1_541 P f m)

omit hf hc in
theorem ec85815_4058_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_284 ec85815_4058_1_262) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_507 P f m (ec85815_4058_1_531 P f m)

omit hf hc in
theorem ec85815_4058_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_273 ec85815_4058_1_322) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_517 P f m (ec85815_4058_1_519 P f m)

omit hf hc in
theorem ec85815_4058_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_183 ec85815_4058_1_257) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_489 P f m (ec85815_4058_1_543 P f m)

omit hf hc in
theorem ec85815_4058_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_268 ec85815_4058_1_270) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_530 P f m (ec85815_4058_1_525 P f m)

omit hf hc in
theorem ec85815_4058_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_287 ec85815_4058_1_295) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_499 P f m hf (ec85815_4058_1_552 P f m)

omit hf hc in
theorem ec85815_4058_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_319 ec85815_4058_1_331) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_319 ec85815_4058_1_331 Bool.true Bool.false (ec85815_4058_1_554 P f m hf)

omit hf hc in
theorem ec85815_4058_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_251 ec85815_4058_1_316) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_542 P f m (ec85815_4058_1_548 P f m)

omit hf hc in
theorem ec85815_4058_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_326 ec85815_4058_1_327) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_326 ec85815_4058_1_327 Bool.false Bool.false (ec85815_4058_1_556 P f m)

omit hf hc in
theorem ec85815_4058_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_265 ec85815_4058_1_311) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_533 P f m (ec85815_4058_1_553 P f m)

omit hf hc in
theorem ec85815_4058_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_319 ec85815_4058_1_331) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_555 P f m hf (ec85815_4058_1_551 P f m)

omit hf hc in
theorem ec85815_4058_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_343 ec85815_4058_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_343 ec85815_4058_1_341 Bool.true Bool.false (ec85815_4058_1_561 P f m hf)

omit hf hc in
theorem ec85815_4058_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_326 ec85815_4058_1_327) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_557 P f m (ec85815_4058_1_558 P f m)

omit hf hc in
theorem ec85815_4058_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_343 ec85815_4058_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4058_1_562 P f m hf (ec85815_4058_1_563 P f m)

omit hf hc in
theorem ec85815_4185_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_115 P C) ec85815_4185_1_253 → @Eq.{1} Real (ec85815_4185_1_115 P C) (ec85815_4185_1_114 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_237 ec85815_4185_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (ec85815_4185_1_114 P C) (ec85815_4185_1_115 P C) ec85815_4185_1_237 ec85815_4185_1_253 (ec85815_4185_1_458 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_115 P C) (ec85815_4185_1_114 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_237 ec85815_4185_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_462 P C f m ν (ec85815_4185_1_428 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_237 ec85815_4185_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_497 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_4185_1_109 P C) (ec85815_4185_1_108 P C) (ec85815_4185_1_55 P C))

omit hf hc in
theorem ec85815_4185_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_318 Bool.false (nat_lit 12799) (ec85815_4185_1_498 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_104 P) ec85815_4185_1_214 → @Eq.{1} Real (ec85815_4185_1_104 P) (ec85815_4185_1_86 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_217 ec85815_4185_1_214) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (ec85815_4185_1_86 P) (ec85815_4185_1_104 P) ec85815_4185_1_217 ec85815_4185_1_214 (ec85815_4185_1_502 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_325 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_320 ec85815_4185_1_325) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_320 ec85815_4185_1_325 Bool.false Bool.false (ec85815_4185_1_503 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_136 P) ec85815_4185_1_203 → @Eq.{1} Real (ec85815_4185_1_136 P) (ec85815_4185_1_132 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_205 ec85815_4185_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (ec85815_4185_1_132 P) (ec85815_4185_1_136 P) ec85815_4185_1_205 ec85815_4185_1_203 (ec85815_4185_1_527 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_125 P) ec85815_4185_1_199 → @Eq.{1} Real (ec85815_4185_1_125 P) (ec85815_4185_1_120 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_201 ec85815_4185_1_199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (ec85815_4185_1_120 P) (ec85815_4185_1_125 P) ec85815_4185_1_201 ec85815_4185_1_199 (ec85815_4185_1_537 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_105 P) ec85815_4185_1_194 → @Eq.{1} Real (ec85815_4185_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4185_1_27 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_198 ec85815_4185_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4185_1_27 P)) (ec85815_4185_1_105 P) ec85815_4185_1_198 ec85815_4185_1_194 (ec85815_4185_1_547 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4185_1_190 → @LE.le.{0} Real Real.instLE (ec85815_4185_1_95 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_189 ec85815_4185_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (ec85815_4185_1_95 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4185_1_189 ec85815_4185_1_190 (ec85815_4185_1_560 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4185_1_102) (Nat.mul (nat_lit 100) ec85815_4185_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_407 P C f m ν ec85815_4185_1_102 ec85815_4185_1_181 (nat_lit 100) (ec85815_4185_1_572 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4185_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add (nat_lit 0) ec85815_4185_1_167) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_404 P C f m ν OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4185_1_38 (nat_lit 0) ec85815_4185_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4185_1_397 P C f m ν)) (ec85815_4185_1_591 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add (nat_lit 0) ec85815_4185_1_167) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_600 P C f m ν OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_4185_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4185_1_102) ec85815_4185_1_182 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4185_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4185_1_102) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_170 ec85815_4185_1_182) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_404 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4185_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4185_1_102) ec85815_4185_1_170 ec85815_4185_1_182 (ec85815_4185_1_597 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_104 P) (ec85815_4185_1_86 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_217 ec85815_4185_1_214) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_505 P C f m ν (ec85815_4185_1_508 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_217 ec85815_4185_1_214) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_627 P C f m ν (ec85815_4185_1_91 P).2

omit hf hc in
theorem ec85815_4185_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_294 Bool.false (nat_lit 12799) (ec85815_4185_1_628 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_356 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_297 ec85815_4185_1_356) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_297 ec85815_4185_1_356 Bool.false Bool.false (ec85815_4185_1_632 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_136 P) (ec85815_4185_1_132 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_205 ec85815_4185_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_531 P C f m ν (ec85815_4185_1_532 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_205 ec85815_4185_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_647 P C f m ν (ec85815_4185_1_133 P).2

omit hf hc in
theorem ec85815_4185_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 63999)) ec85815_4185_1_283) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_283 Bool.false (nat_lit 63999) (ec85815_4185_1_648 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_125 P) (ec85815_4185_1_120 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_201 ec85815_4185_1_199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_542 P C f m ν (ec85815_4185_1_540 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_201 ec85815_4185_1_199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_652 P C f m ν (ec85815_4185_1_123 P).2

omit hf hc in
theorem ec85815_4185_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 1677721599)) ec85815_4185_1_280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_280 Bool.false (nat_lit 1677721599) (ec85815_4185_1_653 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_281 ec85815_4185_1_285) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_281 ec85815_4185_1_285 Bool.false Bool.false (ec85815_4185_1_654 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4185_1_27 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_198 ec85815_4185_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_556 P C f m ν (ec85815_4185_1_549 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_198 ec85815_4185_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_660 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_4185_1_5 P) ec85815_4185_1_33 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_4185_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 1099511626937139199)) ec85815_4185_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_275 Bool.false (nat_lit 1099511626937139199) (ec85815_4185_1_661 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_4185_1_95 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_189 ec85815_4185_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_570 P C f m ν (ec85815_4185_1_554 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_189 ec85815_4185_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_664 P C f m ν (ec85815_4185_1_4 P).1

omit hf hc in
theorem ec85815_4185_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 16777215987199)) ec85815_4185_1_273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_273 Bool.false (nat_lit 16777215987199) (ec85815_4185_1_665 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_274 ec85815_4185_1_277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_274 ec85815_4185_1_277 Bool.false Bool.false (ec85815_4185_1_666 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4185_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4185_1_102) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_170 ec85815_4185_1_182) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_602 P C f m ν (ec85815_4185_1_582 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_170 ec85815_4185_1_182) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_682 P C f m ν OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_4185_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 65712999578664959446)) ec85815_4185_1_263) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_263 Bool.true (nat_lit 65712999578664959446) (ec85815_4185_1_683 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_281 ec85815_4185_1_285) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_656 P C f m ν (ec85815_4185_1_650 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_369 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_344 ec85815_4185_1_369) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_344 ec85815_4185_1_369 Bool.false Bool.false (ec85815_4185_1_718 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_274 ec85815_4185_1_277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_667 P C f m ν (ec85815_4185_1_662 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_71

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_71

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_76

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_70

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_70

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_76

omit hf hc in
theorem ec85815_4452_1_128 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec85815_4452_1_85

omit hf hc in
theorem ec85815_4452_1_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec85815_4452_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4452_1_76 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec85815_4452_1_76

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_131 :
    Nat :=
  ec85815_4452_1_110 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_133 :
    Nat :=
  ec85815_4452_1_115 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_134 :
    Nat :=
  ec85815_4452_1_114 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_139 :
    Nat :=
  ec85815_4452_1_98 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_141 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_142 :
    Nat :=
  ec85815_4452_1_109 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_144 :
    Nat :=
  ec85815_4452_1_116 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_149 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_85) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec85815_4452_1_85 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_151 :
    Nat :=
  ec85815_4452_1_102 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_152 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_85), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 s ec85815_4452_1_85 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_155 :
    Nat :=
  ec85815_4452_1_118 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_157 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec85815_4452_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_159 :
    Nat :=
  ec85815_4452_1_113 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_4452_1_119 P C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_4452_1_119 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_165 :
    Nat :=
  ec85815_4452_1_124 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_167 :
    Nat :=
  ec85815_4452_1_120 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_173 :
    Nat :=
  ec85815_4452_1_112 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_140

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_195 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_162

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_201 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_162

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_218 :
    Nat :=
  ec85815_4452_1_201 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_220 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_142

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_222 :
    Nat :=
  ec85815_4452_1_183 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_225 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_173

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_229 :
    Nat :=
  ec85815_4452_1_115 ec85815_4452_1_37

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_232 :
    Nat :=
  ec85815_4452_1_110 ec85815_4452_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_234 :
    Nat :=
  ec85815_4452_1_198 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_235 :
    Nat :=
  ec85815_4452_1_99 ec85815_4452_1_43

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_238 :
    Nat :=
  ec85815_4452_1_195 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_239 :
    Nat :=
  ec85815_4452_1_109 ec85815_4452_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_240 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_4452_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_245 :
    Nat :=
  ec85815_4452_1_124 ec85815_4452_1_37

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_247 :
    Nat :=
  ec85815_4452_1_98 ec85815_4452_1_27

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_248 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_4452_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_251 :
    Nat :=
  ec85815_4452_1_112 ec85815_4452_1_23

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_252 :
    Nat :=
  ec85815_4452_1_203 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_256 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_257 :
    Nat :=
  ec85815_4452_1_185 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_258 :
    Nat :=
  ec85815_4452_1_116 ec85815_4452_1_7

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_259 :
    Nat :=
  ec85815_4452_1_120 ec85815_4452_1_7

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_264 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_139

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_266 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_134

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_268 :
    Nat :=
  ec85815_4452_1_118 ec85815_4452_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_269 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_131

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_270 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_142

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_271 :
    Nat :=
  ec85815_4452_1_114 ec85815_4452_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_274 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_4452_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_133

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_285 :
    Nat :=
  ec85815_4452_1_183 ec85815_4452_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_294 :
    Nat :=
  ec85815_4452_1_201 ec85815_4452_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_295 :
    Nat :=
  ec85815_4452_1_203 ec85815_4452_1_16

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_298 :
    Nat :=
  ec85815_4452_1_185 ec85815_4452_1_16

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_300 :
    Nat :=
  Nat.add ec85815_4452_1_268 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_302 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_303 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_4452_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_306 :
    Nat :=
  ec85815_4452_1_195 ec85815_4452_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_309 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_4452_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_314 :
    Nat :=
  Nat.add ec85815_4452_1_259 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_318 :
    Nat :=
  ec85815_4452_1_198 ec85815_4452_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_330 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_4452_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_333 :
    Nat :=
  ec85815_4452_1_8 ec85815_4452_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_334 :
    Nat :=
  ec85815_4452_1_30 ec85815_4452_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_336 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec85815_4452_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_337 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec85815_4452_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_340 :
    Nat :=
  ec85815_4452_1_183 ec85815_4452_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_344 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_294

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_350 :
    Nat :=
  ec85815_4452_1_195 ec85815_4452_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_351 :
    Nat :=
  ec85815_4452_1_201 ec85815_4452_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_353 :
    Nat :=
  Nat.mul (nat_lit 20493) ec85815_4452_1_285

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_358 :
    Nat :=
  ec85815_4452_1_203 ec85815_4452_1_67

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_360 :
    Nat :=
  ec85815_4452_1_185 ec85815_4452_1_67

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_363 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4452_1_295

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_370 :
    Nat :=
  ec85815_4452_1_198 ec85815_4452_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_383 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4452_1_340

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_385 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_4452_1_360

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_389 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_358

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_399 :
    Nat :=
  Nat.mul (nat_lit 12800) ec85815_4452_1_370

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_410 :
    Nat :=
  Nat.add ec85815_4452_1_155 ec85815_4452_1_271

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_417 :
    Nat :=
  Nat.add ec85815_4452_1_248 ec85815_4452_1_251

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_419 :
    Nat :=
  Nat.add ec85815_4452_1_256 ec85815_4452_1_258

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_421 :
    Nat :=
  Nat.add ec85815_4452_1_249 ec85815_4452_1_235

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_422 :
    Nat :=
  Nat.add ec85815_4452_1_274 ec85815_4452_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_425 :
    Nat :=
  Nat.add ec85815_4452_1_240 ec85815_4452_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_429 :
    Nat :=
  Nat.add ec85815_4452_1_269 ec85815_4452_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_436 :
    Nat :=
  Nat.add ec85815_4452_1_232 ec85815_4452_1_270

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_497 :
    Nat :=
  Nat.add ec85815_4452_1_309 ec85815_4452_1_344

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_508 :
    Nat :=
  Nat.add ec85815_4452_1_306 ec85815_4452_1_351

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_510 :
    Nat :=
  Nat.add ec85815_4452_1_383 ec85815_4452_1_234

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_521 :
    Nat :=
  Nat.add ec85815_4452_1_303 ec85815_4452_1_389

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_525 :
    Nat :=
  Nat.add ec85815_4452_1_266 ec85815_4452_1_410

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_538 :
    Nat :=
  ec85815_4452_1_5 ec85815_4452_1_508

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_540 :
    Nat :=
  ec85815_4452_1_31 ec85815_4452_1_510

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_546 :
    Nat :=
  Nat.add ec85815_4452_1_385 ec85815_4452_1_363

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_559 :
    Nat :=
  Nat.add ec85815_4452_1_353 ec85815_4452_1_399

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_568 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec85815_4452_1_521

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_591 :
    Nat :=
  Nat.add ec85815_4452_1_333 ec85815_4452_1_422

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_592 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec85815_4452_1_559

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_597 :
    Nat :=
  ec85815_4452_1_5 ec85815_4452_1_546

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


