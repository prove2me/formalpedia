-- Prove2me | Definitions.hex_74.hex_0b.Def_OAIQ844VE474
-- name    : OAIQ844VE474
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:29:20.908082+00:00
-- url     : https://prove2.me/theorems/740babd0-bcf6-594f-825a-111366cdac12
-- title:
--   Definitions bundle OAIQ844VE474 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 189 declarations of OpenAI's Lean: 101 definitions and 88 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_253`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_261`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_268`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_269` and 61 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE461`, `OAIQ844VE463`, `OAIQ844VE465` and `OAIQ844VE466` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE480` and `OAIQ844VE481`.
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
import Definitions.hex_80.hex_c8.Def_OAIQ844VE461
import Definitions.hex_8d.hex_ef.Def_OAIQ844VE463
import Definitions.hex_7b.hex_b0.Def_OAIQ844VE465
import Definitions.hex_db.hex_24.Def_OAIQ844VE466

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_4058_1_180 :
    Nat :=
  ec85815_4058_1_168 ec85815_4058_1_7

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_263 :
    Nat :=
  Nat.add ec85815_4058_1_180 ec85815_4058_1_209

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_267 :
    Nat :=
  ec85815_4058_1_12 ec85815_4058_1_263

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_169 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_12

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_177 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4185_1_169

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_178 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_181 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_49

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_182 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4185_1_181

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_184 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_59

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_187 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4185_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_188 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_190 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_71

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_194 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_196 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_199 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_202 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_203 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_110

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_206 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_112

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_208 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_4185_1_206

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_214 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_218 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_135

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_221 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_137

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_225 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_139

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_226 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_141

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_228 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_142

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_231 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_4185_1_226

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_234 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_144

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_235 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_149

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_239 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_245 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_247 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_253 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_257 :
    Nat :=
  ec85815_4185_1_165 ec85815_4185_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_261 :
    Nat :=
  Nat.add ec85815_4185_1_180 ec85815_4185_1_169

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_263 :
    Nat :=
  Nat.add ec85815_4185_1_170 ec85815_4185_1_182

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1979120928486850534399)) ec85815_4185_1_261

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_266 :
    Nat :=
  Nat.add ec85815_4185_1_177 ec85815_4185_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_267 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65712999578664959446)) ec85815_4185_1_263

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_268 :
    Nat :=
  Nat.add ec85815_4185_1_186 ec85815_4185_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_269 :
    Nat :=
  ec85815_4185_1_7 ec85815_4185_1_268

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_270 :
    Nat :=
  Nat.add ec85815_4185_1_185 ec85815_4185_1_187

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_272 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7730941126901759949)) ec85815_4185_1_270

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_273 :
    Nat :=
  Nat.add ec85815_4185_1_189 ec85815_4185_1_190

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_274 :
    Nat :=
  ec85815_4185_1_10 ec85815_4185_1_273

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_275 :
    Nat :=
  Nat.add ec85815_4185_1_198 ec85815_4185_1_194

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_276 :
    Nat :=
  Nat.add ec85815_4185_1_193 ec85815_4185_1_202

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_277 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1099511626937139199)) ec85815_4185_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_279 :
    Nat :=
  ec85815_4185_1_3 ec85815_4185_1_276

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_280 :
    Nat :=
  Nat.add ec85815_4185_1_201 ec85815_4185_1_199

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_281 :
    Nat :=
  ec85815_4185_1_3 ec85815_4185_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_283 :
    Nat :=
  Nat.add ec85815_4185_1_205 ec85815_4185_1_203

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_284 :
    Nat :=
  Nat.add ec85815_4185_1_190 ec85815_4185_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_285 :
    Nat :=
  ec85815_4185_1_13 ec85815_4185_1_283

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_286 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_284

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_288 :
    Nat :=
  Nat.add ec85815_4185_1_219 ec85815_4185_1_208

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_290 :
    Nat :=
  Nat.add ec85815_4185_1_200 ec85815_4185_1_234

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_291 :
    Nat :=
  Nat.add ec85815_4185_1_204 ec85815_4185_1_226

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_293 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_288

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_294 :
    Nat :=
  Nat.add ec85815_4185_1_217 ec85815_4185_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_295 :
    Nat :=
  ec85815_4185_1_3 ec85815_4185_1_290

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_296 :
    Nat :=
  ec85815_4185_1_13 ec85815_4185_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_297 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_294

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_298 :
    Nat :=
  Nat.add ec85815_4185_1_211 ec85815_4185_1_231

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_299 :
    Nat :=
  Nat.add ec85815_4185_1_248 ec85815_4185_1_196

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_300 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_298

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_301 :
    Nat :=
  ec85815_4185_1_7 ec85815_4185_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_304 :
    Nat :=
  Nat.add ec85815_4185_1_215 ec85815_4185_1_235

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_307 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_304

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_308 :
    Nat :=
  Nat.add ec85815_4185_1_229 ec85815_4185_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_309 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_308

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_310 :
    Nat :=
  Nat.add ec85815_4185_1_236 ec85815_4185_1_228

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_313 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec85815_4185_1_310

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_318 :
    Nat :=
  Nat.add ec85815_4185_1_237 ec85815_4185_1_253

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_320 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_321 :
    Nat :=
  Nat.add ec85815_4185_1_255 ec85815_4185_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_322 :
    Nat :=
  Nat.add ec85815_4185_1_246 ec85815_4185_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_324 :
    Nat :=
  ec85815_4185_1_7 ec85815_4185_1_322

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_325 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_321

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_326 :
    Nat :=
  Nat.add ec85815_4185_1_256 ec85815_4185_1_245

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_327 :
    Nat :=
  ec85815_4185_1_7 ec85815_4185_1_326

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_331 :
    Nat :=
  Nat.add ec85815_4185_1_262 ec85815_4185_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_332 :
    Nat :=
  ec85815_4185_1_7 ec85815_4185_1_331

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_333 :
    Nat :=
  Nat.add ec85815_4185_1_260 ec85815_4185_1_266

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_335 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_333

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_339 :
    Nat :=
  Nat.add ec85815_4185_1_264 ec85815_4185_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_341 :
    Nat :=
  Nat.add ec85815_4185_1_274 ec85815_4185_1_277

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_344 :
    Nat :=
  Nat.add ec85815_4185_1_281 ec85815_4185_1_285

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_347 :
    Nat :=
  Nat.add ec85815_4185_1_279 ec85815_4185_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_350 :
    Nat :=
  Nat.add ec85815_4185_1_272 ec85815_4185_1_324

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_351 :
    Nat :=
  Nat.add ec85815_4185_1_305 ec85815_4185_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_352 :
    Nat :=
  Nat.add ec85815_4185_1_313 ec85815_4185_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_355 :
    Nat :=
  Nat.add ec85815_4185_1_309 ec85815_4185_1_327

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_356 :
    Nat :=
  Nat.add ec85815_4185_1_320 ec85815_4185_1_325

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_361 :
    Nat :=
  Nat.add ec85815_4185_1_332 ec85815_4185_1_335

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_367 :
    Nat :=
  Nat.add ec85815_4185_1_286 ec85815_4185_1_355

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_369 :
    Nat :=
  Nat.add ec85815_4185_1_297 ec85815_4185_1_356

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_371 :
    Nat :=
  Nat.add ec85815_4185_1_347 ec85815_4185_1_351

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_374 :
    Nat :=
  Nat.add ec85815_4185_1_361 ec85815_4185_1_339

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_380 :
    Nat :=
  Nat.add ec85815_4185_1_344 ec85815_4185_1_369

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_383 :
    Nat :=
  Nat.add ec85815_4185_1_352 ec85815_4185_1_367

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_411 :
    Nat :=
  Nat.add ec85815_4185_1_371 ec85815_4185_1_383

omit hf hc in
theorem ec85815_4185_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_117 ec85815_4185_1_245 → @Eq.{1} Real ec85815_4185_1_117 ec85815_4185_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_256 ec85815_4185_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν ec85815_4185_1_17 ec85815_4185_1_117 ec85815_4185_1_256 ec85815_4185_1_245 (ec85815_4185_1_396 P C f m ν ec85815_4185_1_161 ec85815_4185_1_17 (ec85815_4185_1_393 P C f m ν) (ec85815_4185_1_415 P C f m ν))

omit hf hc in
theorem ec85815_4185_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_27 P) ec85815_4185_1_196 → @LE.le.{0} Real Real.instLE (ec85815_4185_1_46 P) (ec85815_4185_1_27 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_248 ec85815_4185_1_196) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (ec85815_4185_1_46 P) (ec85815_4185_1_27 P) ec85815_4185_1_248 ec85815_4185_1_196 (ec85815_4185_1_436 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) ec85815_4185_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_155 ec85815_4185_1_117 (ec85815_4185_1_385 P C f m ν) (ec85815_4185_1_434 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_46 P) ec85815_4185_1_247 → @LE.le.{0} Real Real.instLE ec85815_4185_1_117 (ec85815_4185_1_46 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_246 ec85815_4185_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν ec85815_4185_1_117 (ec85815_4185_1_46 P) ec85815_4185_1_246 ec85815_4185_1_247 (ec85815_4185_1_440 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real ec85815_4185_1_117 ec85815_4185_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_256 ec85815_4185_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_421 P C f m ν (ec85815_4185_1_438 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_256 ec85815_4185_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_455 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_4185_1_113 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_4185_1_107)

omit hf hc in
theorem ec85815_4185_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_114 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_149 (ec85815_4185_1_114 P C) (ec85815_4185_1_377 P C f) (ec85815_4185_1_454 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 329853488081141759999)) ec85815_4185_1_326) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_326 Bool.false (nat_lit 329853488081141759999) (ec85815_4185_1_456 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_23 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_144 (ec85815_4185_1_23 P) (ec85815_4185_1_375 P C f) (ec85815_4185_1_459 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_23 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_144 (ec85815_4185_1_23 P) (ec85815_4185_1_375 P C f) (ec85815_4185_1_459 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_23 P))) (Nat.mul (nat_lit 2) ec85815_4185_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν (ec85815_4185_1_23 P) ec85815_4185_1_232 (nat_lit 2) (ec85815_4185_1_463 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_142 (ec85815_4185_1_100 P) (ec85815_4185_1_373 P C f) (ec85815_4185_1_465 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_100 P) ec85815_4185_1_228 → @Eq.{1} Real (ec85815_4185_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_23 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_236 ec85815_4185_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_23 P)) (ec85815_4185_1_100 P) ec85815_4185_1_236 ec85815_4185_1_228 (ec85815_4185_1_466 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_6 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_141 (ec85815_4185_1_6 f) (ec85815_4185_1_372 P C f) (ec85815_4185_1_467 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_97 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_139 (ec85815_4185_1_97 f) (ec85815_4185_1_370 P C f) (ec85815_4185_1_472 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE ec85815_4185_1_117 (ec85815_4185_1_46 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_246 ec85815_4185_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_441 P C f m ν (ec85815_4185_1_435 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_246 ec85815_4185_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_484 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_4185_1_113 (ec85815_4185_1_29 P) (ec85815_4185_1_119 P) ec85815_4185_1_386)

omit hf hc in
theorem ec85815_4185_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 329853488081141759999)) ec85815_4185_1_322) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_322 Bool.false (nat_lit 329853488081141759999) (ec85815_4185_1_489 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_104 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_129 (ec85815_4185_1_104 P) (ec85815_4185_1_359 P C f) (ec85815_4185_1_500 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_52 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_124 (ec85815_4185_1_52 P C) (ec85815_4185_1_357 P C f) (ec85815_4185_1_506 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_52 P C))) (Nat.mul (nat_lit 2) ec85815_4185_1_212) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν (ec85815_4185_1_52 P C) ec85815_4185_1_212 (nat_lit 2) (ec85815_4185_1_513 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_114 P C) ec85815_4185_1_235 → @Eq.{1} Real (ec85815_4185_1_114 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_52 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_215 ec85815_4185_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_52 P C)) (ec85815_4185_1_114 P C) ec85815_4185_1_215 ec85815_4185_1_235 (ec85815_4185_1_516 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_136 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_110 (ec85815_4185_1_136 P) (ec85815_4185_1_330 P) (ec85815_4185_1_529 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_6 f) ec85815_4185_1_226 → @LE.le.{0} Real Real.instLE (ec85815_4185_1_136 P) (ec85815_4185_1_6 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_204 ec85815_4185_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (ec85815_4185_1_136 P) (ec85815_4185_1_6 f) ec85815_4185_1_204 ec85815_4185_1_226 (ec85815_4185_1_534 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_125 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_89 (ec85815_4185_1_125 P) (ec85815_4185_1_282 P) (ec85815_4185_1_536 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_23 P) ec85815_4185_1_234 → @LE.le.{0} Real Real.instLE (ec85815_4185_1_125 P) (ec85815_4185_1_23 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_200 ec85815_4185_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (ec85815_4185_1_125 P) (ec85815_4185_1_23 P) ec85815_4185_1_200 ec85815_4185_1_234 (ec85815_4185_1_539 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4185_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_59 ec85815_4185_1_20 ec85815_4185_1_158 (ec85815_4185_1_562 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) ec85815_4185_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_59 ec85815_4185_1_20 ec85815_4185_1_158 (ec85815_4185_1_562 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4185_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_49 ec85815_4185_1_102 ec85815_4185_1_126 (ec85815_4185_1_565 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4185_1_20)) (Nat.mul (nat_lit 6) ec85815_4185_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν ec85815_4185_1_20 ec85815_4185_1_183 (nat_lit 6) (ec85815_4185_1_566 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4185_1_20) (Nat.mul (nat_lit 256) ec85815_4185_1_184) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_407 P C f m ν ec85815_4185_1_20 ec85815_4185_1_184 (nat_lit 256) (ec85815_4185_1_567 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_23 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_236 ec85815_4185_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_470 P C f m ν (ec85815_4185_1_468 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_236 ec85815_4185_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_577 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_4185_1_30 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_4185_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4185_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_28 ec85815_4185_1_24 ec85815_4185_1_92 (ec85815_4185_1_574 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) ec85815_4185_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_28 ec85815_4185_1_24 ec85815_4185_1_92 (ec85815_4185_1_574 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4185_1_102)) (Nat.mul (nat_lit 594) ec85815_4185_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν ec85815_4185_1_102 ec85815_4185_1_180 (nat_lit 594) (ec85815_4185_1_573 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_19 ec85815_4185_1_169 → @Eq.{1} Real ec85815_4185_1_19 ec85815_4185_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_180 ec85815_4185_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν ec85815_4185_1_102 ec85815_4185_1_19 ec85815_4185_1_180 ec85815_4185_1_169 (ec85815_4185_1_573 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_24 ec85815_4185_1_178 → @Eq.{1} Real ec85815_4185_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4185_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_186 ec85815_4185_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4185_1_20) ec85815_4185_1_24 ec85815_4185_1_186 ec85815_4185_1_178 (ec85815_4185_1_575 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 838860799)) ec85815_4185_1_310) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_310 Bool.false (nat_lit 838860799) (ec85815_4185_1_578 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4185_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_12 ec85815_4185_1_19 ec85815_4185_1_61 (ec85815_4185_1_581 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) ec85815_4185_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_12 ec85815_4185_1_19 ec85815_4185_1_61 (ec85815_4185_1_581 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4185_1_20) ec85815_4185_1_187 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4185_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4185_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_185 ec85815_4185_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4185_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4185_1_20) ec85815_4185_1_185 ec85815_4185_1_187 (ec85815_4185_1_583 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4185_1_19)) (Nat.mul (nat_lit 6) ec85815_4185_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν ec85815_4185_1_19 ec85815_4185_1_171 (nat_lit 6) (ec85815_4185_1_587 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4185_1_19) (Nat.mul (nat_lit 2) ec85815_4185_1_169) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_407 P C f m ν ec85815_4185_1_19 ec85815_4185_1_169 (nat_lit 2) (ec85815_4185_1_588 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_313 ec85815_4185_1_307) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_313 ec85815_4185_1_307 Bool.false Bool.false (ec85815_4185_1_586 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4185_1_24) ec85815_4185_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_40 ec85815_4185_1_24)) (Nat.add ec85815_4185_1_176 ec85815_4185_1_175) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_40 ec85815_4185_1_24 ec85815_4185_1_176 ec85815_4185_1_175 (ec85815_4185_1_593 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_20 ec85815_4185_1_184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_42 ec85815_4185_1_20) (Nat.add ec85815_4185_1_177 ec85815_4185_1_184) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_406 P C f m ν ec85815_4185_1_42 ec85815_4185_1_20 ec85815_4185_1_177 ec85815_4185_1_184 (ec85815_4185_1_594 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_4185_1_46 P) (ec85815_4185_1_27 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_248 ec85815_4185_1_196) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_437 P C f m ν (ec85815_4185_1_544 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_248 ec85815_4185_1_196) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_609 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4185_1_29 P) (ec85815_4185_1_5 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4185_1_113 (ec85815_4185_1_29 P) ec85815_4185_1_386 (ec85815_4185_1_119 P)))

omit hf hc in
theorem ec85815_4185_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_114 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4185_1_52 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_215 ec85815_4185_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_520 P C f m ν (ec85815_4185_1_460 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_215 ec85815_4185_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_613 P C f m ν (ec85815_4185_1_79 P C).2.1

omit hf hc in
theorem ec85815_4185_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 329853488081141759999)) ec85815_4185_1_299) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_299 Bool.false (nat_lit 329853488081141759999) (ec85815_4185_1_612 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_304) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_304 Bool.false (nat_lit 12799) (ec85815_4185_1_614 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_4185_1_125 P) (ec85815_4185_1_23 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_200 ec85815_4185_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_546 P C f m ν (ec85815_4185_1_464 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_200 ec85815_4185_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_625 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4185_1_121 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_4185_1_4 P).2 (ec85815_4185_1_123 P).1)

omit hf hc in
theorem ec85815_4185_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_4185_1_136 P) (ec85815_4185_1_6 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_204 ec85815_4185_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_535 P C f m ν (ec85815_4185_1_474 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_204 ec85815_4185_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_629 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4185_1_131 P) f (ec85815_4185_1_162 P f hf) (ec85815_4185_1_134 P))

omit hf hc in
theorem ec85815_4185_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 1677721599)) ec85815_4185_1_290) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_290 Bool.false (nat_lit 1677721599) (ec85815_4185_1_626 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 63999)) ec85815_4185_1_291) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_291 Bool.false (nat_lit 63999) (ec85815_4185_1_630 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real ec85815_4185_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4185_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_186 ec85815_4185_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_585 P C f m ν (ec85815_4185_1_580 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_186 ec85815_4185_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_668 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4185_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4185_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4185_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_185 ec85815_4185_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_590 P C f m ν (ec85815_4185_1_576 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_185 ec85815_4185_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_670 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hf hc in
theorem ec85815_4185_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real ec85815_4185_1_19 ec85815_4185_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_180 ec85815_4185_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_584 P C f m ν (ec85815_4185_1_588 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_180 ec85815_4185_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_673 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_4185_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_42 ec85815_4185_1_20) (Nat.add ec85815_4185_1_177 ec85815_4185_1_184) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_599 P C f m ν (ec85815_4185_1_567 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 329853488081141759999)) ec85815_4185_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_268 Bool.false (nat_lit 329853488081141759999) (ec85815_4185_1_669 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 7730941126901759949)) ec85815_4185_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_270 Bool.false (nat_lit 7730941126901759949) (ec85815_4185_1_671 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 1979120928486850534399)) ec85815_4185_1_261) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_261 Bool.false (nat_lit 1979120928486850534399) (ec85815_4185_1_674 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_272 ec85815_4185_1_324) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_272 ec85815_4185_1_324 Bool.false Bool.false (ec85815_4185_1_677 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_40 ec85815_4185_1_24)) (Nat.add ec85815_4185_1_176 ec85815_4185_1_175) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_598 P C f m ν (ec85815_4185_1_579 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_264 ec85815_4185_1_269) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_264 ec85815_4185_1_269 Bool.false Bool.false (ec85815_4185_1_678 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_17 ec85815_4185_1_257 → @Eq.{1} Real ec85815_4185_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_40 ec85815_4185_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_262 ec85815_4185_1_257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_40 ec85815_4185_1_24) ec85815_4185_1_17 ec85815_4185_1_262 ec85815_4185_1_257 (ec85815_4185_1_680 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real ec85815_4185_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_42 ec85815_4185_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_260 ec85815_4185_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_403 P C f m ν ec85815_4185_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_42 ec85815_4185_1_20) ec85815_4185_1_260 ec85815_4185_1_266 (ec85815_4185_1_396 P C f m ν ec85815_4185_1_163 ec85815_4185_1_18 (ec85815_4185_1_394 P C f m ν) (ec85815_4185_1_400 P C f m ν)) (ec85815_4185_1_675 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_260 ec85815_4185_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_685 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4185_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_333 Bool.false (nat_lit 12799) (ec85815_4185_1_686 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real ec85815_4185_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4185_1_40 ec85815_4185_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_262 ec85815_4185_1_257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_684 P C f m ν (ec85815_4185_1_399 P C f m ν ec85815_4185_1_161 ec85815_4185_1_17 (ec85815_4185_1_393 P C f m ν) (ec85815_4185_1_415 P C f m ν))

omit hf hc in
theorem ec85815_4185_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_262 ec85815_4185_1_257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_690 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4185_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 329853488081141759999)) ec85815_4185_1_331) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_331 Bool.false (nat_lit 329853488081141759999) (ec85815_4185_1_691 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_313 ec85815_4185_1_307) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_595 P C f m ν (ec85815_4185_1_618 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_332 ec85815_4185_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_332 ec85815_4185_1_335 Bool.false Bool.false (ec85815_4185_1_694 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_352 ec85815_4185_1_367) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_352 ec85815_4185_1_367 Bool.false Bool.false (ec85815_4185_1_696 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_272 ec85815_4185_1_324) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_679 P C f m ν (ec85815_4185_1_493 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_264 ec85815_4185_1_269) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_681 P C f m ν (ec85815_4185_1_676 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_332 ec85815_4185_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_697 P C f m ν (ec85815_4185_1_688 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_361 ec85815_4185_1_339) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_361 ec85815_4185_1_339 Bool.false Bool.false (ec85815_4185_1_723 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_361 ec85815_4185_1_339) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_724 P C f m ν (ec85815_4185_1_721 P C f m ν)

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
theorem ec27420_2864_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec27420_2864_1_366 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 388) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27420_2864_1_366 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 388) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec27420_2864_1_286 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 388) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec27420_2864_1_261 Bool.false (nat_lit 388) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 388))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


