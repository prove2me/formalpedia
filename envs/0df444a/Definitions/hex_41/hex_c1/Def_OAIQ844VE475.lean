-- Prove2me | Definitions.hex_41.hex_c1.Def_OAIQ844VE475
-- name    : OAIQ844VE475
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:29:14.503503+00:00
-- url     : https://prove2.me/theorems/41c10e7d-989f-5809-9fd3-90ab7f100fb2
-- title:
--   Definitions bundle OAIQ844VE475 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 196 declarations of OpenAI's Lean: 94 definitions and 102 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_244`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_248`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_250`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_260`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_261`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_270` and 54 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE464`, `OAIQ844VE465` and `OAIQ844VE466` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE480`, `OAIQ844VE481` and `OAIQ844VE482`.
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
import Definitions.hex_22.hex_c9.Def_OAIQ844VE464
import Definitions.hex_7b.hex_b0.Def_OAIQ844VE465
import Definitions.hex_db.hex_24.Def_OAIQ844VE466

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
@[reducible] noncomputable def ec85815_4058_1_173 :
    Nat :=
  ec85815_4058_1_168 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_177 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_4058_1_173

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_182 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_39

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_184 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_59

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_188 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_4058_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_189 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_82

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_190 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_88

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_193 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_196 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_198 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_4058_1_196

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_200 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_202 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_106

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_205 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_206 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_4058_1_202

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_207 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_123

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_210 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_126

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_211 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_132

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_213 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_136

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_218 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_143

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_219 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_4058_1_218

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_220 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_144

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_223 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_4058_1_220

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_225 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_231 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_236 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_240 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_242 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4058_1_240

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_244 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_246 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_248 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4058_1_246

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_250 :
    Nat :=
  Nat.add ec85815_4058_1_182 ec85815_4058_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_251 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_250

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_256 :
    Nat :=
  Nat.add ec85815_4058_1_177 ec85815_4058_1_187

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_257 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 50135039446)) ec85815_4058_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_260 :
    Nat :=
  Nat.add ec85815_4058_1_190 ec85815_4058_1_193

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_261 :
    Nat :=
  Nat.add ec85815_4058_1_206 ec85815_4058_1_181

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_262 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_260

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_265 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_261

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_266 :
    Nat :=
  Nat.add ec85815_4058_1_198 ec85815_4058_1_194

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_270 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_266

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_271 :
    Nat :=
  Nat.add ec85815_4058_1_200 ec85815_4058_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_273 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_271

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_275 :
    Nat :=
  Nat.add ec85815_4058_1_205 ec85815_4058_1_208

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_277 :
    Nat :=
  ec85815_4058_1_1 ec85815_4058_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_278 :
    Nat :=
  Nat.add ec85815_4058_1_184 ec85815_4058_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_279 :
    Nat :=
  Nat.add ec85815_4058_1_213 ec85815_4058_1_204

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_280 :
    Nat :=
  Nat.add ec85815_4058_1_189 ec85815_4058_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1509949414399)) ec85815_4058_1_278

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_282 :
    Nat :=
  Nat.add ec85815_4058_1_231 ec85815_4058_1_195

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_283 :
    Nat :=
  Nat.add ec85815_4058_1_210 ec85815_4058_1_212

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_284 :
    Nat :=
  ec85815_4058_1_15 ec85815_4058_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_285 :
    Nat :=
  ec85815_4058_1_1 ec85815_4058_1_279

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_286 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_283

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_287 :
    Nat :=
  ec85815_4058_1_2 ec85815_4058_1_282

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_288 :
    Nat :=
  Nat.add ec85815_4058_1_188 ec85815_4058_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_289 :
    Nat :=
  Nat.add ec85815_4058_1_207 ec85815_4058_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_290 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5898239949)) ec85815_4058_1_288

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_291 :
    Nat :=
  ec85815_4058_1_1 ec85815_4058_1_289

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_292 :
    Nat :=
  Nat.add ec85815_4058_1_223 ec85815_4058_1_217

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_294 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec85815_4058_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_295 :
    Nat :=
  Nat.add ec85815_4058_1_183 ec85815_4058_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_296 :
    Nat :=
  Nat.add ec85815_4058_1_236 ec85815_4058_1_226

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_297 :
    Nat :=
  ec85815_4058_1_2 ec85815_4058_1_296

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_298 :
    Nat :=
  Nat.add ec85815_4058_1_242 ec85815_4058_1_244

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_300 :
    Nat :=
  Nat.add ec85815_4058_1_248 ec85815_4058_1_241

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_301 :
    Nat :=
  ec85815_4058_1_1 ec85815_4058_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_303 :
    Nat :=
  Nat.add ec85815_4058_1_219 ec85815_4058_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_304 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_303

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_305 :
    Nat :=
  Nat.add ec85815_4058_1_211 ec85815_4058_1_276

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_307 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_305

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_311 :
    Nat :=
  Nat.add ec85815_4058_1_268 ec85815_4058_1_270

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_312 :
    Nat :=
  Nat.add ec85815_4058_1_298 ec85815_4058_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_313 :
    Nat :=
  ec85815_4058_1_1 ec85815_4058_1_312

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_314 :
    Nat :=
  Nat.add ec85815_4058_1_225 ec85815_4058_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_315 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_314

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_316 :
    Nat :=
  Nat.add ec85815_4058_1_284 ec85815_4058_1_262

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_319 :
    Nat :=
  Nat.add ec85815_4058_1_287 ec85815_4058_1_295

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_322 :
    Nat :=
  Nat.add ec85815_4058_1_294 ec85815_4058_1_297

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_323 :
    Nat :=
  Nat.add ec85815_4058_1_301 ec85815_4058_1_290

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_325 :
    Nat :=
  Nat.add ec85815_4058_1_286 ec85815_4058_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_326 :
    Nat :=
  Nat.add ec85815_4058_1_251 ec85815_4058_1_316

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_327 :
    Nat :=
  Nat.add ec85815_4058_1_265 ec85815_4058_1_311

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_331 :
    Nat :=
  Nat.add ec85815_4058_1_273 ec85815_4058_1_322

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_332 :
    Nat :=
  Nat.add ec85815_4058_1_281 ec85815_4058_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_334 :
    Nat :=
  Nat.add ec85815_4058_1_291 ec85815_4058_1_325

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_335 :
    Nat :=
  Nat.add ec85815_4058_1_313 ec85815_4058_1_315

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_339 :
    Nat :=
  Nat.add ec85815_4058_1_285 ec85815_4058_1_335

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_341 :
    Nat :=
  Nat.add ec85815_4058_1_326 ec85815_4058_1_327

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_343 :
    Nat :=
  Nat.add ec85815_4058_1_319 ec85815_4058_1_331

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_362 :
    Nat :=
  Nat.add ec85815_4058_1_339 ec85815_4058_1_332

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_364 :
    Nat :=
  Nat.add ec85815_4058_1_343 ec85815_4058_1_341

omit hf hc in
theorem ec85815_4058_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real ec85815_4058_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4058_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_248 ec85815_4058_1_241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4058_1_18) ec85815_4058_1_19 ec85815_4058_1_248 ec85815_4058_1_241 (ec85815_4058_1_357 P f m ec85815_4058_1_18 ec85815_4058_1_246 (nat_lit 6) (ec85815_4058_1_348 P f m ec85815_4058_1_161 ec85815_4058_1_18 (ec85815_4058_1_345 P f m) (ec85815_4058_1_347 P f m))) (ec85815_4058_1_351 P f m ec85815_4058_1_160 ec85815_4058_1_19 (ec85815_4058_1_344 P f m) (ec85815_4058_1_366 P f m))

omit hf hc in
theorem ec85815_4058_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_248 ec85815_4058_1_241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_372 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4058_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 251658239999)) ec85815_4058_1_300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_300 Bool.false (nat_lit 251658239999) (ec85815_4058_1_373 P f m)

omit hf hc in
theorem ec85815_4058_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_301 ec85815_4058_1_290) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_301 ec85815_4058_1_290 Bool.false Bool.false (ec85815_4058_1_377 P f m)

omit hf hc in
theorem ec85815_4058_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_55 ec85815_4058_1_18) ec85815_4058_1_299 → @Eq.{1} Real ec85815_4058_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_55 ec85815_4058_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_225 ec85815_4058_1_299) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_360 P f m ec85815_4058_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_55 ec85815_4058_1_18) ec85815_4058_1_225 ec85815_4058_1_299 (ec85815_4058_1_381 P f m)

omit hf hc in
theorem ec85815_4058_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_48 ec85815_4058_1_19)) (Nat.add ec85815_4058_1_242 ec85815_4058_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_4058_1_349 P f m) ec85815_4058_1_48 ec85815_4058_1_19 ec85815_4058_1_242 ec85815_4058_1_244 (ec85815_4058_1_357 P f m ec85815_4058_1_21 ec85815_4058_1_240 (nat_lit 6) (ec85815_4058_1_348 P f m ec85815_4058_1_158 ec85815_4058_1_21 (ec85815_4058_1_342 P f m) (ec85815_4058_1_368 P f m))) (ec85815_4058_1_348 P f m ec85815_4058_1_160 ec85815_4058_1_19 (ec85815_4058_1_344 P f m) (ec85815_4058_1_366 P f m))

omit hf hc in
theorem ec85815_4058_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4058_1_44 P))) (Nat.mul (nat_lit 300) ec85815_4058_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_357 P f m (ec85815_4058_1_44 P) ec85815_4058_1_220 (nat_lit 300) (ec85815_4058_1_386 P f m)

omit hf hc in
theorem ec85815_4058_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) ec85815_4058_1_23 ec85815_4058_1_214 → @Eq.{1} Real ec85815_4058_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_48 ec85815_4058_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_298 ec85815_4058_1_214) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_48 ec85815_4058_1_19) ec85815_4058_1_23 ec85815_4058_1_298 ec85815_4058_1_214 (ec85815_4058_1_388 P f m)

omit hf hc in
theorem ec85815_4058_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_120 P) ec85815_4058_1_217 → @Eq.{1} Real (ec85815_4058_1_120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4058_1_44 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_223 ec85815_4058_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4058_1_44 P)) (ec85815_4058_1_120 P) ec85815_4058_1_223 ec85815_4058_1_217 (ec85815_4058_1_389 P f m)

omit hf hc in
theorem ec85815_4058_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4058_1_120 P))) (Nat.mul (nat_lit 65536) ec85815_4058_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_357 P f m (ec85815_4058_1_120 P) ec85815_4058_1_218 (nat_lit 65536) (ec85815_4058_1_392 P f m)

omit hf hc in
theorem ec85815_4058_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_112 P) ec85815_4058_1_71) ec85815_4058_1_259 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4058_1_120 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_112 P) ec85815_4058_1_71) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_219 ec85815_4058_1_259) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_355 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4058_1_120 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_112 P) ec85815_4058_1_71) ec85815_4058_1_219 ec85815_4058_1_259 (ec85815_4058_1_395 P f m)

omit hf hc in
theorem ec85815_4058_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) ec85815_4058_1_131 ec85815_4058_1_204 → @Eq.{1} Real ec85815_4058_1_131 ec85815_4058_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_213 ec85815_4058_1_204) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m ec85815_4058_1_23 ec85815_4058_1_131 ec85815_4058_1_213 ec85815_4058_1_204 (ec85815_4058_1_396 P f m)

omit hf hc in
theorem ec85815_4058_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_124 f) ec85815_4058_1_20) ec85815_4058_1_276 → @Eq.{1} Real (ec85815_4058_1_175 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_124 f) ec85815_4058_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_211 ec85815_4058_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_360 P f m (ec85815_4058_1_175 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_124 f) ec85815_4058_1_20) ec85815_4058_1_211 ec85815_4058_1_276 (ec85815_4058_1_403 P f m)

omit hf hc in
theorem ec85815_4058_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_153 P) (ec85815_4058_1_148 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_236 ec85815_4058_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m (ec85815_4058_1_148 P) (ec85815_4058_1_153 P) ec85815_4058_1_236 ec85815_4058_1_226 (ec85815_4058_1_348 P f m ec85815_4058_1_155 (ec85815_4058_1_148 P) (ec85815_4058_1_340 P f m) (ec85815_4058_1_369 P f m)) (ec85815_4058_1_374 P f m)

omit hf hc in
theorem ec85815_4058_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_236 ec85815_4058_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_408 P f m (ec85815_4058_1_149 P).2

omit hf hc in
theorem ec85815_4058_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_175 f) ec85815_4058_1_212 → @LE.le.{0} Real Real.instLE (ec85815_4058_1_53 m) (ec85815_4058_1_175 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_210 ec85815_4058_1_212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_358 P f m (ec85815_4058_1_53 m) (ec85815_4058_1_175 f) ec85815_4058_1_210 ec85815_4058_1_212 (ec85815_4058_1_407 P f m)

omit hf hc in
theorem ec85815_4058_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 127999)) ec85815_4058_1_296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_296 Bool.false (nat_lit 127999) (ec85815_4058_1_409 P f m)

omit hf hc in
theorem ec85815_4058_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_44 P) ec85815_4058_1_221 → @LE.le.{0} Real Real.instLE (ec85815_4058_1_68 P) (ec85815_4058_1_44 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_207 ec85815_4058_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_358 P f m (ec85815_4058_1_68 P) (ec85815_4058_1_44 P) ec85815_4058_1_207 ec85815_4058_1_221 (ec85815_4058_1_411 P f m)

omit hf hc in
theorem ec85815_4058_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (ec85815_4058_1_68 P) ec85815_4058_1_208 → @LE.le.{0} Real Real.instLE ec85815_4058_1_131 (ec85815_4058_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_205 ec85815_4058_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_358 P f m ec85815_4058_1_131 (ec85815_4058_1_68 P) ec85815_4058_1_205 ec85815_4058_1_208 (ec85815_4058_1_418 P f m)

omit hf hc in
theorem ec85815_4058_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real ec85815_4058_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_55 ec85815_4058_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_225 ec85815_4058_1_299) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_384 P f m (ec85815_4058_1_382 P f m)

omit hf hc in
theorem ec85815_4058_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_225 ec85815_4058_1_299) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_428 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4058_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4058_1_201 → @LE.le.{0} Real Real.instLE (ec85815_4058_1_112 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_200 ec85815_4058_1_201) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_358 P f m (ec85815_4058_1_112 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4058_1_200 ec85815_4058_1_201 (ec85815_4058_1_426 P f m)

omit hf hc in
theorem ec85815_4058_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4058_1_314) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_314 Bool.false (nat_lit 12799) (ec85815_4058_1_429 P f m)

omit hf hc in
theorem ec85815_4058_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4058_1_44 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_223 ec85815_4058_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_394 P f m (ec85815_4058_1_390 P f m)

omit hf hc in
theorem ec85815_4058_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_223 ec85815_4058_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_455 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_4058_1_5 P) ec85815_4058_1_38 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_4058_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4058_1_116)) (Nat.mul (nat_lit 594) ec85815_4058_1_184) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_357 P f m ec85815_4058_1_116 ec85815_4058_1_184 (nat_lit 594) (ec85815_4058_1_451 P f m)

omit hf hc in
theorem ec85815_4058_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) ec85815_4058_1_21 ec85815_4058_1_238 → @Eq.{1} Real ec85815_4058_1_21 ec85815_4058_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_184 ec85815_4058_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_354 P f m ec85815_4058_1_116 ec85815_4058_1_21 ec85815_4058_1_184 ec85815_4058_1_238 (ec85815_4058_1_451 P f m)

omit hf hc in
theorem ec85815_4058_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real ec85815_4058_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4058_1_48 ec85815_4058_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_298 ec85815_4058_1_214) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_393 P f m (ec85815_4058_1_397 P f m)

omit hf hc in
theorem ec85815_4058_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_298 ec85815_4058_1_214) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_463 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4058_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4058_1_349 P f m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4058_1_18) ec85815_4058_1_247 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4058_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4058_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_188 ec85815_4058_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_358 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4058_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4058_1_18) ec85815_4058_1_188 ec85815_4058_1_247 (ec85815_4058_1_457 P f m)

omit hf hc in
theorem ec85815_4058_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 251658239999)) ec85815_4058_1_312) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_312 Bool.false (nat_lit 251658239999) (ec85815_4058_1_464 P f m)

omit hf hc in
theorem ec85815_4058_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_313 ec85815_4058_1_315) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_313 ec85815_4058_1_315 Bool.false Bool.false (ec85815_4058_1_471 P f m)

omit hf hc in
theorem ec85815_4058_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LE.le.{0} Real Real.instLE (ec85815_4058_1_68 P) (ec85815_4058_1_44 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_207 ec85815_4058_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_415 P f m (ec85815_4058_1_385 P f m)

omit hf hc in
theorem ec85815_4058_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4058_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4058_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_188 ec85815_4058_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_470 P f m (ec85815_4058_1_352 P f m ec85815_4058_1_18 ec85815_4058_1_245 (nat_lit 256) (ec85815_4058_1_367 P f m))

omit hf hc in
theorem ec85815_4058_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_188 ec85815_4058_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_484 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hf hc in
theorem ec85815_4058_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_207 ec85815_4058_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_479 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4058_1_26 P) (ec85815_4058_1_5 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_127 (ec85815_4058_1_26 P) ec85815_4058_1_363 (ec85815_4058_1_133 P)))

omit hf hc in
theorem ec85815_4058_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 5898239949)) ec85815_4058_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_288 Bool.false (nat_lit 5898239949) (ec85815_4058_1_485 P f m)

omit hf hc in
theorem ec85815_4058_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 251658239999)) ec85815_4058_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_289 Bool.false (nat_lit 251658239999) (ec85815_4058_1_486 P f m)

omit hf hc in
theorem ec85815_4058_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real ec85815_4058_1_21 ec85815_4058_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_184 ec85815_4058_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_462 P f m (ec85815_4058_1_370 P f m)

omit hf hc in
theorem ec85815_4058_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_184 ec85815_4058_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_492 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_4058_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LE.le.{0} Real Real.instLE (ec85815_4058_1_53 m) (ec85815_4058_1_175 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_210 ec85815_4058_1_212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_410 P f m (ec85815_4058_1_401 P f m)

omit hf hc in
theorem ec85815_4058_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 1509949414399)) ec85815_4058_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_278 Bool.false (nat_lit 1509949414399) (ec85815_4058_1_493 P f m)

omit hf hc in
theorem ec85815_4058_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_325 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_291 ec85815_4058_1_325) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_291 ec85815_4058_1_325 Bool.false Bool.false (ec85815_4058_1_491 P f m)

omit hf hc in
theorem ec85815_4058_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real ec85815_4058_1_131 ec85815_4058_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_213 ec85815_4058_1_204) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_400 P f m (ec85815_4058_1_417 P f m)

omit hf hc in
theorem ec85815_4058_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_213 ec85815_4058_1_204) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_498 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_4058_1_127 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_4058_1_125)

omit hf hc in
theorem ec85815_4058_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_281 ec85815_4058_1_323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_281 ec85815_4058_1_323 Bool.false Bool.false (ec85815_4058_1_496 P f m)

omit hf hc in
theorem ec85815_4058_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 251658239999)) ec85815_4058_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_279 Bool.false (nat_lit 251658239999) (ec85815_4058_1_500 P f m)

omit hf hc in
theorem ec85815_4058_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_285 ec85815_4058_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_285 ec85815_4058_1_335 Bool.false Bool.false (ec85815_4058_1_504 P f m)

omit hf hc in
theorem ec85815_4058_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LE.le.{0} Real Real.instLE ec85815_4058_1_131 (ec85815_4058_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_205 ec85815_4058_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_419 P f m (ec85815_4058_1_412 P f m)

omit hf hc in
theorem ec85815_4058_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_205 ec85815_4058_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_509 P f m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_4058_1_127 (ec85815_4058_1_26 P) (ec85815_4058_1_133 P) ec85815_4058_1_363)

omit hf hc in
theorem ec85815_4058_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 251658239999)) ec85815_4058_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_275 Bool.false (nat_lit 251658239999) (ec85815_4058_1_510 P f m)

omit hf hc in
theorem ec85815_4058_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LE.le.{0} Real Real.instLE (ec85815_4058_1_112 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_200 ec85815_4058_1_201) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_433 P f m (ec85815_4058_1_421 P f m)

omit hf hc in
theorem ec85815_4058_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_200 ec85815_4058_1_201) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_513 P f m (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.1

omit hf hc in
theorem ec85815_4058_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4058_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_271 Bool.false (nat_lit 12799) (ec85815_4058_1_514 P f m)

omit hf hc in
theorem ec85815_4058_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_301 ec85815_4058_1_290) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_383 P f m (ec85815_4058_1_490 P f m)

omit hf hc in
theorem ec85815_4058_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_322 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_273 ec85815_4058_1_322) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_273 ec85815_4058_1_322 Bool.false Bool.false (ec85815_4058_1_515 P f m)

omit hf hc in
theorem ec85815_4058_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @Eq.{1} Real (ec85815_4058_1_175 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_124 f) ec85815_4058_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_211 ec85815_4058_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_404 P f m (ec85815_4058_1_505 P f m)

omit hf hc in
theorem ec85815_4058_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_313 ec85815_4058_1_315) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_476 P f m (ec85815_4058_1_437 P f m)

omit hf hc in
theorem ec85815_4058_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4058_1_120 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4058_1_112 P) ec85815_4058_1_71) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_219 ec85815_4058_1_259) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_399 P f m (ec85815_4058_1_534 P f m)

omit hf hc in
theorem ec85815_4058_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_219 ec85815_4058_1_259) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_544 P f m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_4058_1_112 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_4058_1_5 P) ec85815_4058_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hf hc in
theorem ec85815_4058_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4058_1_303) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_356 P f m ec85815_4058_1_303 Bool.true (nat_lit 12799) (ec85815_4058_1_545 P f m)

omit hf hc in
theorem ec85815_4058_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_281 ec85815_4058_1_323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_503 P f m (ec85815_4058_1_516 P f m)

omit hf hc in
theorem ec85815_4058_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_285 ec85815_4058_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_508 P f m (ec85815_4058_1_536 P f m)

omit hf hc in
theorem ec85815_4058_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) ec85815_4058_1_332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_339 ec85815_4058_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_359 P f m ec85815_4058_1_339 ec85815_4058_1_332 Bool.false Bool.false (ec85815_4058_1_549 P f m)

omit hf hc in
theorem ec85815_4058_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4058_1_349 P f m) (Nat.add ec85815_4058_1_339 ec85815_4058_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (m : Nat) ↦ ec85815_4058_1_550 P f m (ec85815_4058_1_547 P f m)

omit hf hc in
theorem ec85815_4185_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_75 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_160 (ec85815_4185_1_75 m ν) (ec85815_4185_1_391 P C f m ν) (ec85815_4185_1_416 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_115 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_159 (ec85815_4185_1_115 P C) (ec85815_4185_1_390 P C f m ν) (ec85815_4185_1_423 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_80 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_151 (ec85815_4185_1_80 m ν) (ec85815_4185_1_379 P C f) (ec85815_4185_1_449 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_114 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_149 (ec85815_4185_1_114 P C) (ec85815_4185_1_377 P C f) (ec85815_4185_1_454 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_6 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_141 (ec85815_4185_1_6 f) (ec85815_4185_1_372 P C f) (ec85815_4185_1_467 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4185_1_6 f))) (Nat.mul (nat_lit 10) ec85815_4185_1_227) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν (ec85815_4185_1_6 f) ec85815_4185_1_227 (nat_lit 10) (ec85815_4185_1_473 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_97 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_139 (ec85815_4185_1_97 f) (ec85815_4185_1_370 P C f) (ec85815_4185_1_472 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_111 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_138 (ec85815_4185_1_111 f) (ec85815_4185_1_368 P C f) (ec85815_4185_1_479 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_97 f)) ec85815_4185_1_224 → @Eq.{1} Real (ec85815_4185_1_111 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_97 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_222 ec85815_4185_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_403 P C f m ν (ec85815_4185_1_111 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_97 f)) ec85815_4185_1_222 ec85815_4185_1_224 (ec85815_4185_1_486 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_31 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_137) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_137 (ec85815_4185_1_31 P) (ec85815_4185_1_365 P C f) (ec85815_4185_1_487 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_31 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_137) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_137 (ec85815_4185_1_31 P) (ec85815_4185_1_365 P C f) (ec85815_4185_1_487 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_135 (ec85815_4185_1_86 P) (ec85815_4185_1_363 P C f) (ec85815_4185_1_495 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_104 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_129 (ec85815_4185_1_104 P) (ec85815_4185_1_359 P C f) (ec85815_4185_1_500 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_90 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_122 (ec85815_4185_1_90 f) (ec85815_4185_1_353 P C f) (ec85815_4185_1_512 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_132 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_112 (ec85815_4185_1_132 P) (ec85815_4185_1_340 P) (ec85815_4185_1_524 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_112 (ec85815_4185_1_132 P) (ec85815_4185_1_340 P) (ec85815_4185_1_524 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_110 (ec85815_4185_1_136 P) (ec85815_4185_1_330 P) (ec85815_4185_1_529 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_120 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_99 (ec85815_4185_1_120 P) (ec85815_4185_1_312 P) (ec85815_4185_1_533 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_99 (ec85815_4185_1_120 P) (ec85815_4185_1_312 P) (ec85815_4185_1_533 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_89 (ec85815_4185_1_125 P) (ec85815_4185_1_282 P) (ec85815_4185_1_536 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_27 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_81 (ec85815_4185_1_27 P) (ec85815_4185_1_271 P) (ec85815_4185_1_541 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4185_1_27 P))) (Nat.mul (nat_lit 300) ec85815_4185_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν (ec85815_4185_1_27 P) ec85815_4185_1_195 (nat_lit 300) (ec85815_4185_1_543 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_78 (ec85815_4185_1_105 P) (ec85815_4185_1_242 P) (ec85815_4185_1_545 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_71 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4185_1_220 P) (ec85815_4185_1_550 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_71 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4185_1_220 P) (ec85815_4185_1_550 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec85815_4185_1_191) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4185_1_191 (nat_lit 10000) (ec85815_4185_1_553 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_95 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_62 (ec85815_4185_1_95 P) ec85815_4185_1_174 (ec85815_4185_1_552 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) ec85815_4185_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_49 ec85815_4185_1_102 ec85815_4185_1_126 (ec85815_4185_1_565 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4185_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν (nat_lit 1) ec85815_4185_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66856423085444118768572)) (ec85815_4185_1_589 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4185_1_38)) (Nat.mul (nat_lit 69) ec85815_4185_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν ec85815_4185_1_38 ec85815_4185_1_168 (nat_lit 69) (ec85815_4185_1_592 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_111 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_97 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_222 ec85815_4185_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_491 P C f m ν (ec85815_4185_1_480 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_222 ec85815_4185_1_224) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_610 P C f m ν (ec85815_4185_1_94 f).1

omit hf hc in
theorem ec85815_4185_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_302 Bool.false (nat_lit 12799) (ec85815_4185_1_611 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν

omit hf hc in
theorem ec85815_4185_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_127 :
    Nat :=
  ec85815_4452_1_99 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_221 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_127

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
theorem ec27420_2864_1_709 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532 ec27420_2864_1_50 ec27420_2864_1_476 :=
  ec27420_2864_1_573 ec27420_2864_1_50 ec27420_2864_1_33 ec27420_2864_1_476 ec27420_2864_1_577

omit hy in
theorem ec27420_2864_1_737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532 ec27420_2864_1_14 ec27420_2864_1_179 :=
  ec27420_2864_1_573 ec27420_2864_1_14 ec27420_2864_1_324 ec27420_2864_1_179 ec27420_2864_1_709

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


